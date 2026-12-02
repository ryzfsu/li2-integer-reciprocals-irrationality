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
def q11EdgeS000G009082F00U : Rat := ((3633023215192352125389 : Rat) / 1250066367045031805000)
def q11EdgeS000G009082F00LogArgument : Rat := ((13199292726402639809773280151411665578401321 : Rat) / 1562665922017164178753632733461558025000000)
def q11EdgeS000G009082F00AtanArgument : Rat := ((173001105485350101209 : Rat) / 993224525000000000)
theorem q11EdgeS000G009082F00U_exact : q11EdgeS000G009082X + frequencyEdge 0 = q11EdgeS000G009082F00U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007990031669836222889 : Int) * 2 + (1 : Int) * 1250066367045031805000) * (1250066367045031805000 : Int) = (3633023215192352125389 : Int) * 1250066367045031805000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G009082X + frequencyEdge 0) = N3.frac (3633023215192352125389) (1250066367045031805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082F00U = N3.frac (3633023215192352125389) (1250066367045031805000) := rfl
  have hInt9 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3633023215192352125389 : Int) * 1250066367045031805000 = (3633023215192352125389 : Int) * 1250066367045031805000 := rfl
  have hBridge12 : (q11EdgeS000G009082X + frequencyEdge 0) = q11EdgeS000G009082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G009082F00LogArgument_exact : q11EdgeS000G009082F00U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082F00LogArgument := by
  have hBridge1 : q11EdgeS000G009082F00U = N3.frac (3633023215192352125389) (1250066367045031805000) := rfl
  have hInt2 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3633023215192352125389 : Int) * (3633023215192352125389 : Int) * (1562665922017164178753632733461558025000000 : Int) = (13198857682126575699022655151411665578401321 : Int) * 1250066367045031805000 * 1250066367045031805000 := rfl
  have hBridge6 : (q11EdgeS000G009082F00U * q11EdgeS000G009082F00U) = N3.frac (13198857682126575699022655151411665578401321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F00U ^ 2) = (q11EdgeS000G009082F00U * q11EdgeS000G009082F00U) := pow_two q11EdgeS000G009082F00U
  have hBridge8 : (q11EdgeS000G009082F00U ^ 2) = N3.frac (13198857682126575699022655151411665578401321) (1562665922017164178753632733461558025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13198857682126575699022655151411665578401321 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 1562665922017164178753632733461558025000000) * (1562665922017164178753632733461558025000000 : Int) = (13199292726402639809773280151411665578401321 : Int) * 1562665922017164178753632733461558025000000 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082F00U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (13199292726402639809773280151411665578401321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082F00LogArgument = N3.frac (13199292726402639809773280151411665578401321) (1562665922017164178753632733461558025000000) := rfl
  have hInt23 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13199292726402639809773280151411665578401321 : Int) * 1562665922017164178753632733461558025000000 = (13199292726402639809773280151411665578401321 : Int) * 1562665922017164178753632733461558025000000 := rfl
  have hBridge26 : ((q11EdgeS000G009082F00U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082F00AtanArgument_exact : q11EdgeS000G009082F00U / q11EdgeS000G009082Y = q11EdgeS000G009082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G009082F00U = N3.frac (3633023215192352125389) (1250066367045031805000) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (993224525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3633023215192352125389 : Int) * 250013273409006361 * (993224525000000000 : Int) = (173001105485350101209 : Int) * 1250066367045031805000 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082F00U / q11EdgeS000G009082Y) = N3.frac (173001105485350101209) (993224525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082F00AtanArgument = N3.frac (173001105485350101209) (993224525000000000) := rfl
  have hInt10 : (993224525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (993224525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (173001105485350101209 : Int) * 993224525000000000 = (173001105485350101209 : Int) * 993224525000000000 := rfl
  have hBridge13 : (q11EdgeS000G009082F00U / q11EdgeS000G009082Y) = q11EdgeS000G009082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082F00LogK : Int := 3
def q11EdgeS000G009082F00LogDown : Rat := ((1160898790539 : Rat) / 1099511627776)
def q11EdgeS000G009082F00LogUp : Rat := ((290224697635 : Rat) / 274877906944)
def q11EdgeS000G009082F00LogY : Rat := ((61387162763 : Rat) / 2260410418315)
theorem q11EdgeS000G009082F00LogK_exact : logRed q11EdgeS000G009082F00LogArgument = q11EdgeS000G009082F00LogK := by
  have hBridge1 : q11EdgeS000G009082F00LogArgument = N3.frac (13199292726402639809773280151411665578401321) (1562665922017164178753632733461558025000000) := rfl
  have hInt2 : (1562665922017164178753632733461558025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-388405017260798251297210324889929722066919 : Int) * 13199292726402639809773280151411665578401321 + (3280721392203262775924936348653136320828312 : Int) * 1562665922017164178753632733461558025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082F00LogArgument.num = (13199292726402639809773280151411665578401321 : Int) ∧ q11EdgeS000G009082F00LogArgument.den = (1562665922017164178753632733461558025000000 : Nat) := N3.canonical hInt2 (-388405017260798251297210324889929722066919) (3280721392203262775924936348653136320828312) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13199292726402639809773280151411665578401321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13199292726402639809773280151411665578401321 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13199292726402639809773280151411665578401321 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562665922017164178753632733461558025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562665922017164178753632733461558025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562665922017164178753632733461558025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12501327376137313430029061867692464200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13199292726402639809773280151411665578401321 : Int) * 1 * (12501327376137313430029061867692464200000000 : Int) = (13199292726402639809773280151411665578401321 : Int) * 1562665922017164178753632733461558025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G009082F00LogArgument / pow2z (3 : Int)) = N3.frac (13199292726402639809773280151411665578401321) (12501327376137313430029061867692464200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12501327376137313430029061867692464200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501327376137313430029061867692464199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13199292726402639809773280151411665578401321 : Int) * 3 ≤ (4 : Int) * 12501327376137313430029061867692464200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10407431325341334290796407016534860064796037 rfl
  have hBridge42 : (q11EdgeS000G009082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12501327376137313430029061867692464200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501327376137313430029061867692464199999999 rfl
  have hInt45 : (2 : Int) * 12501327376137313430029061867692464200000000 ≤ (13199292726402639809773280151411665578401321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14595223426933292569261716718850068335203963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G009082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G009082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13199292726402639809773280151411665578401321 : Int) - (Nat.log2 1562665922017164178753632733461558025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G009082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G009082F00LogDown_exact : rdn (q11EdgeS000G009082F00LogArgument / pow2z q11EdgeS000G009082F00LogK) = q11EdgeS000G009082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G009082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G009082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F00LogArgument = N3.frac (13199292726402639809773280151411665578401321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12501327376137313430029061867692464200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13199292726402639809773280151411665578401321 : Int) * 1 * (12501327376137313430029061867692464200000000 : Int) = (13199292726402639809773280151411665578401321 : Int) * 1562665922017164178753632733461558025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F00LogArgument / pow2z q11EdgeS000G009082F00LogK) = N3.frac (13199292726402639809773280151411665578401321) (12501327376137313430029061867692464200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12501327376137313430029061867692464200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160898790539 : Int) * 12501327376137313430029061867692464200000000 ≤ (13199292726402639809773280151411665578401321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8986019517738726964526035798828796698692096 rfl
  have hInt18 : (13199292726402639809773280151411665578401321 : Int) * 1099511627776 < ((1160898790539 : Int)+1) * 12501327376137313430029061867692464200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3515307858398586465503026068863667501307903 rfl
  have hBridge19 : (rdn (q11EdgeS000G009082F00LogArgument / pow2z q11EdgeS000G009082F00LogK)) = N3.frac (1160898790539) 1099511627776 := root129_rdn_cert (1160898790539 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082F00LogDown = N3.frac (1160898790539) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160898790539 : Int) * 1099511627776 = (1160898790539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G009082F00LogArgument / pow2z q11EdgeS000G009082F00LogK)) = q11EdgeS000G009082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082F00LogUp_exact : rup (q11EdgeS000G009082F00LogArgument / pow2z q11EdgeS000G009082F00LogK) = q11EdgeS000G009082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G009082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G009082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F00LogArgument = N3.frac (13199292726402639809773280151411665578401321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12501327376137313430029061867692464200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13199292726402639809773280151411665578401321 : Int) * 1 * (12501327376137313430029061867692464200000000 : Int) = (13199292726402639809773280151411665578401321 : Int) * 1562665922017164178753632733461558025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F00LogArgument / pow2z q11EdgeS000G009082F00LogK) = N3.frac (13199292726402639809773280151411665578401321) (12501327376137313430029061867692464200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12501327376137313430029061867692464200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160898790540 : Int)-1) * 12501327376137313430029061867692464200000000 < (13199292726402639809773280151411665578401321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8986019517738726964526035798828796698692095 rfl
  have hInt18 : (13199292726402639809773280151411665578401321 : Int) * 1099511627776 ≤ (1160898790540 : Int) * 12501327376137313430029061867692464200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3515307858398586465503026068863667501307904 rfl
  have hBridge19 : (rup (q11EdgeS000G009082F00LogArgument / pow2z q11EdgeS000G009082F00LogK)) = N3.frac (1160898790540) 1099511627776 := root129_rup_cert (1160898790540 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082F00LogUp = N3.frac (290224697635) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160898790540 : Int) * 274877906944 = (290224697635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G009082F00LogArgument / pow2z q11EdgeS000G009082F00LogK)) = q11EdgeS000G009082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082F00LogY_exact : logCoordinate q11EdgeS000G009082F00LogDown = q11EdgeS000G009082F00LogY := by
  have hBridge1 : q11EdgeS000G009082F00LogDown = N3.frac (1160898790539) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160898790539 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (61387162763 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082F00LogDown - (1 : Rat)) = N3.frac (61387162763) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160898790539 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2260410418315 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082F00LogDown + (1 : Rat)) = N3.frac (2260410418315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61387162763 : Int) * 1099511627776 * (2260410418315 : Int) = (61387162763 : Int) * 1099511627776 * (2260410418315 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082F00LogDown - (1 : Rat)) / (q11EdgeS000G009082F00LogDown + (1 : Rat))) = N3.frac (61387162763) (2260410418315) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082F00LogDown = ((q11EdgeS000G009082F00LogDown - (1 : Rat)) / (q11EdgeS000G009082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082F00LogDown = N3.frac (61387162763) (2260410418315) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082F00LogY = N3.frac (61387162763) (2260410418315) := rfl
  have hInt23 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61387162763 : Int) * 2260410418315 = (61387162763 : Int) * 2260410418315 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082F00LogDown = q11EdgeS000G009082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082F00LogH0 : Rat := ((344837906976459526555596926945481050856192867521296932416228392200503961691179759534697536531581134036893325359314886819930116 : Rat) / 344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875)
def q11EdgeS000G009082F00LogH1 : Rat := ((22501143253149292617535282477862538104566821616506997395342747113228487093469886310425440465797193889 : Rat) / 67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875)
def q11EdgeS000G009082F00LogH2 : Rat := ((2642517383844368328728260486421315655850827930156454230092510002406951284256 : Rat) / 13205626094656169597015099455858915226098210305825148831059003931862967046875)
def q11EdgeS000G009082F00LogH3 : Rat := ((369432893441891439988853650166630517641965537197449 : Rat) / 2584546771558195736184382339490290645593648791461875)
def q11EdgeS000G009082F00LogH4 : Rat := ((56237923305265745645978996 : Rat) / 505836070663472335456483275)
def q11EdgeS000G009082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082F00LogP1 : Rat := ((3768383752091053794169 : Rat) / 5109455259226993287439225)
def q11EdgeS000G009082F00LogP2 : Rat := ((14200716103023848781017114677608570618400561 : Rat) / 26106533046042381173579619590811016622158068600625)
def q11EdgeS000G009082F00LogP3 : Rat := ((53513747830692858895987038310425769648646505882323017725288128809 : Rat) / 133390162572284541383990903594534497233315255614395442737969736685484515625)
def q11EdgeS000G009082F00LogP4 : Rat := ((201660337838680846146253891006183366912463667114859750407633871913848035234793845114721 : Rat) / 681551067684102889133170998083107592620090488197094121329612549302638955896571294860003545750390625)
def q11EdgeS000G009082F00LogP5 : Rat := ((759933540552477636624769226625964090067674870043093072981070233479913488195476660100933170773415872125861849 : Rat) / 3482354687210311974989902767656098165243023257231064201267425255594119624227659908931547131246770416876967981884949697265625)
def q11EdgeS000G009082F00LogP6 : Rat := ((2863721206886984661383725187635096171394816409297310920942932892243880471554090861169660983826055589754434626125863297260575758481 : Rat) / 17792935471060499698122097981087474972076811245965503480937673109295830282080929944216723111753060798095230024799798936798913025627271161640869140625)
theorem q11EdgeS000G009082F00LogH6_exact : hsum (q11EdgeS000G009082F00LogY ^ 2) 6 0 = q11EdgeS000G009082F00LogH6 := by
  have hBridge1 : q11EdgeS000G009082F00LogY = N3.frac (61387162763) (2260410418315) := rfl
  have hInt2 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61387162763 : Int) * (61387162763 : Int) * (5109455259226993287439225 : Int) = (3768383752091053794169 : Int) * 2260410418315 * 2260410418315 := rfl
  have hBridge6 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) = N3.frac (3768383752091053794169) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F00LogY ^ 2) = (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) := pow_two q11EdgeS000G009082F00LogY
  have hBridge8 : (q11EdgeS000G009082F00LogY ^ 2) = N3.frac (3768383752091053794169) (5109455259226993287439225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082F00LogH5_exact : hsum (q11EdgeS000G009082F00LogY ^ 2) 5 1 = q11EdgeS000G009082F00LogH5 := by
  have hBridge1 : q11EdgeS000G009082F00LogY = N3.frac (61387162763) (2260410418315) := rfl
  have hInt2 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61387162763 : Int) * (61387162763 : Int) * (5109455259226993287439225 : Int) = (3768383752091053794169 : Int) * 2260410418315 * 2260410418315 := rfl
  have hBridge6 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) = N3.frac (3768383752091053794169) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F00LogY ^ 2) = (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) := pow_two q11EdgeS000G009082F00LogY
  have hBridge8 : (q11EdgeS000G009082F00LogY ^ 2) = N3.frac (3768383752091053794169) (5109455259226993287439225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3768383752091053794169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5109455259226993287439225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH6)) = q11EdgeS000G009082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F00LogY ^ 2) 5 0 q11EdgeS000G009082F00LogH6 q11EdgeS000G009082F00LogH5 q11EdgeS000G009082F00LogH6_exact hBridge32
theorem q11EdgeS000G009082F00LogH4_exact : hsum (q11EdgeS000G009082F00LogY ^ 2) 4 2 = q11EdgeS000G009082F00LogH4 := by
  have hBridge1 : q11EdgeS000G009082F00LogY = N3.frac (61387162763) (2260410418315) := rfl
  have hInt2 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61387162763 : Int) * (61387162763 : Int) * (5109455259226993287439225 : Int) = (3768383752091053794169 : Int) * 2260410418315 * 2260410418315 := rfl
  have hBridge6 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) = N3.frac (3768383752091053794169) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F00LogY ^ 2) = (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) := pow_two q11EdgeS000G009082F00LogY
  have hBridge8 : (q11EdgeS000G009082F00LogY ^ 2) = N3.frac (3768383752091053794169) (5109455259226993287439225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F00LogH4 = N3.frac (56237923305265745645978996) (505836070663472335456483275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56204007851496926161831475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3768383752091053794169 : Int) * (1 : Int) * (56204007851496926161831475 : Int) = (3768383752091053794169 : Int) * 5109455259226993287439225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH5) = N3.frac (3768383752091053794169) (56204007851496926161831475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56204007851496926161831475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505836070663472335456483275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56204007851496926161831475 + (3768383752091053794169 : Int) * 9) * (505836070663472335456483275 : Int) = (56237923305265745645978996 : Int) * 9 * 56204007851496926161831475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH5)) = N3.frac (56237923305265745645978996) (505836070663472335456483275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505836070663472335456483275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505836070663472335456483275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56237923305265745645978996 : Int) * 505836070663472335456483275 = (56237923305265745645978996 : Int) * 505836070663472335456483275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH5)) = q11EdgeS000G009082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F00LogY ^ 2) 4 1 q11EdgeS000G009082F00LogH5 q11EdgeS000G009082F00LogH4 q11EdgeS000G009082F00LogH5_exact hBridge32
theorem q11EdgeS000G009082F00LogH3_exact : hsum (q11EdgeS000G009082F00LogY ^ 2) 3 3 = q11EdgeS000G009082F00LogH3 := by
  have hBridge1 : q11EdgeS000G009082F00LogY = N3.frac (61387162763) (2260410418315) := rfl
  have hInt2 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61387162763 : Int) * (61387162763 : Int) * (5109455259226993287439225 : Int) = (3768383752091053794169 : Int) * 2260410418315 * 2260410418315 := rfl
  have hBridge6 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) = N3.frac (3768383752091053794169) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F00LogY ^ 2) = (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) := pow_two q11EdgeS000G009082F00LogY
  have hBridge8 : (q11EdgeS000G009082F00LogY ^ 2) = N3.frac (3768383752091053794169) (5109455259226993287439225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F00LogH3 = N3.frac (369432893441891439988853650166630517641965537197449) (2584546771558195736184382339490290645593648791461875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F00LogH4 = N3.frac (56237923305265745645978996) (505836070663472335456483275) := rfl
  have hInt19 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505836070663472335456483275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2584546771558195736184382339490290645593648791461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3768383752091053794169 : Int) * (56237923305265745645978996 : Int) * (2584546771558195736184382339490290645593648791461875 : Int) = (211926076434906248227601668017568271444281274324 : Int) * 5109455259226993287439225 * 505836070663472335456483275 := rfl
  have hBridge23 : ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH4) = N3.frac (211926076434906248227601668017568271444281274324) (2584546771558195736184382339490290645593648791461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2584546771558195736184382339490290645593648791461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2584546771558195736184382339490290645593648791461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2584546771558195736184382339490290645593648791461875 + (211926076434906248227601668017568271444281274324 : Int) * 7) * (2584546771558195736184382339490290645593648791461875 : Int) = (369432893441891439988853650166630517641965537197449 : Int) * 7 * 2584546771558195736184382339490290645593648791461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH4)) = N3.frac (369432893441891439988853650166630517641965537197449) (2584546771558195736184382339490290645593648791461875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2584546771558195736184382339490290645593648791461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2584546771558195736184382339490290645593648791461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (369432893441891439988853650166630517641965537197449 : Int) * 2584546771558195736184382339490290645593648791461875 = (369432893441891439988853650166630517641965537197449 : Int) * 2584546771558195736184382339490290645593648791461875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH4)) = q11EdgeS000G009082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F00LogY ^ 2) 3 2 q11EdgeS000G009082F00LogH4 q11EdgeS000G009082F00LogH3 q11EdgeS000G009082F00LogH4_exact hBridge32
theorem q11EdgeS000G009082F00LogH2_exact : hsum (q11EdgeS000G009082F00LogY ^ 2) 2 4 = q11EdgeS000G009082F00LogH2 := by
  have hBridge1 : q11EdgeS000G009082F00LogY = N3.frac (61387162763) (2260410418315) := rfl
  have hInt2 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61387162763 : Int) * (61387162763 : Int) * (5109455259226993287439225 : Int) = (3768383752091053794169 : Int) * 2260410418315 * 2260410418315 := rfl
  have hBridge6 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) = N3.frac (3768383752091053794169) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F00LogY ^ 2) = (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) := pow_two q11EdgeS000G009082F00LogY
  have hBridge8 : (q11EdgeS000G009082F00LogY ^ 2) = N3.frac (3768383752091053794169) (5109455259226993287439225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F00LogH2 = N3.frac (2642517383844368328728260486421315655850827930156454230092510002406951284256) (13205626094656169597015099455858915226098210305825148831059003931862967046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F00LogH3 = N3.frac (369432893441891439988853650166630517641965537197449) (2584546771558195736184382339490290645593648791461875) := rfl
  have hInt19 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2584546771558195736184382339490290645593648791461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13205626094656169597015099455858915226098210305825148831059003931862967046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3768383752091053794169 : Int) * (369432893441891439988853650166630517641965537197449 : Int) * (13205626094656169597015099455858915226098210305825148831059003931862967046875 : Int) = (1392164913134409325240595249532610631185868991424463880709216034357874881 : Int) * 5109455259226993287439225 * 2584546771558195736184382339490290645593648791461875 := rfl
  have hBridge23 : ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH3) = N3.frac (1392164913134409325240595249532610631185868991424463880709216034357874881) (13205626094656169597015099455858915226098210305825148831059003931862967046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13205626094656169597015099455858915226098210305825148831059003931862967046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13205626094656169597015099455858915226098210305825148831059003931862967046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13205626094656169597015099455858915226098210305825148831059003931862967046875 + (1392164913134409325240595249532610631185868991424463880709216034357874881 : Int) * 5) * (13205626094656169597015099455858915226098210305825148831059003931862967046875 : Int) = (2642517383844368328728260486421315655850827930156454230092510002406951284256 : Int) * 5 * 13205626094656169597015099455858915226098210305825148831059003931862967046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH3)) = N3.frac (2642517383844368328728260486421315655850827930156454230092510002406951284256) (13205626094656169597015099455858915226098210305825148831059003931862967046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13205626094656169597015099455858915226098210305825148831059003931862967046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13205626094656169597015099455858915226098210305825148831059003931862967046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2642517383844368328728260486421315655850827930156454230092510002406951284256 : Int) * 13205626094656169597015099455858915226098210305825148831059003931862967046875 = (2642517383844368328728260486421315655850827930156454230092510002406951284256 : Int) * 13205626094656169597015099455858915226098210305825148831059003931862967046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH3)) = q11EdgeS000G009082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F00LogY ^ 2) 2 3 q11EdgeS000G009082F00LogH3 q11EdgeS000G009082F00LogH2 q11EdgeS000G009082F00LogH3_exact hBridge32
theorem q11EdgeS000G009082F00LogH1_exact : hsum (q11EdgeS000G009082F00LogY ^ 2) 1 5 = q11EdgeS000G009082F00LogH1 := by
  have hBridge1 : q11EdgeS000G009082F00LogY = N3.frac (61387162763) (2260410418315) := rfl
  have hInt2 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61387162763 : Int) * (61387162763 : Int) * (5109455259226993287439225 : Int) = (3768383752091053794169 : Int) * 2260410418315 * 2260410418315 := rfl
  have hBridge6 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) = N3.frac (3768383752091053794169) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F00LogY ^ 2) = (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) := pow_two q11EdgeS000G009082F00LogY
  have hBridge8 : (q11EdgeS000G009082F00LogY ^ 2) = N3.frac (3768383752091053794169) (5109455259226993287439225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F00LogH1 = N3.frac (22501143253149292617535282477862538104566821616506997395342747113228487093469886310425440465797193889) (67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F00LogH2 = N3.frac (2642517383844368328728260486421315655850827930156454230092510002406951284256) (13205626094656169597015099455858915226098210305825148831059003931862967046875) := rfl
  have hInt19 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13205626094656169597015099455858915226098210305825148831059003931862967046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3768383752091053794169 : Int) * (2642517383844368328728260486421315655850827930156454230092510002406951284256 : Int) * (67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875 : Int) = (9958019573897276140639541119987548103835506002891391465532986241401548883033580045323456034303264 : Int) * 5109455259226993287439225 * 13205626094656169597015099455858915226098210305825148831059003931862967046875 := rfl
  have hBridge23 : ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH2) = N3.frac (9958019573897276140639541119987548103835506002891391465532986241401548883033580045323456034303264) (67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875 + (9958019573897276140639541119987548103835506002891391465532986241401548883033580045323456034303264 : Int) * 3) * (67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875 : Int) = (22501143253149292617535282477862538104566821616506997395342747113228487093469886310425440465797193889 : Int) * 3 * 67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH2)) = N3.frac (22501143253149292617535282477862538104566821616506997395342747113228487093469886310425440465797193889) (67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22501143253149292617535282477862538104566821616506997395342747113228487093469886310425440465797193889 : Int) * 67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875 = (22501143253149292617535282477862538104566821616506997395342747113228487093469886310425440465797193889 : Int) * 67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH2)) = q11EdgeS000G009082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F00LogY ^ 2) 1 4 q11EdgeS000G009082F00LogH2 q11EdgeS000G009082F00LogH1 q11EdgeS000G009082F00LogH2_exact hBridge32
theorem q11EdgeS000G009082F00LogH0_exact : hsum (q11EdgeS000G009082F00LogY ^ 2) 0 6 = q11EdgeS000G009082F00LogH0 := by
  have hBridge1 : q11EdgeS000G009082F00LogY = N3.frac (61387162763) (2260410418315) := rfl
  have hInt2 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61387162763 : Int) * (61387162763 : Int) * (5109455259226993287439225 : Int) = (3768383752091053794169 : Int) * 2260410418315 * 2260410418315 := rfl
  have hBridge6 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) = N3.frac (3768383752091053794169) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F00LogY ^ 2) = (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) := pow_two q11EdgeS000G009082F00LogY
  have hBridge8 : (q11EdgeS000G009082F00LogY ^ 2) = N3.frac (3768383752091053794169) (5109455259226993287439225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F00LogH0 = N3.frac (344837906976459526555596926945481050856192867521296932416228392200503961691179759534697536531581134036893325359314886819930116) (344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F00LogH1 = N3.frac (22501143253149292617535282477862538104566821616506997395342747113228487093469886310425440465797193889) (67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875) := rfl
  have hInt19 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3768383752091053794169 : Int) * (22501143253149292617535282477862538104566821616506997395342747113228487093469886310425440465797193889 : Int) * (344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875 : Int) = (84792942638641031596552947527332497133565055421576490753291896686118892641428550474370538150862766073495152704866790633241 : Int) * 5109455259226993287439225 * 67473555700726186024183928810227651669388958331512318011631642380961256633760558191140351029288671875 := rfl
  have hBridge23 : ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH1) = N3.frac (84792942638641031596552947527332497133565055421576490753291896686118892641428550474370538150862766073495152704866790633241) (344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875 + (84792942638641031596552947527332497133565055421576490753291896686118892641428550474370538150862766073495152704866790633241 : Int) * 1) * (344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875 : Int) = (344837906976459526555596926945481050856192867521296932416228392200503961691179759534697536531581134036893325359314886819930116 : Int) * 1 * 344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH1)) = N3.frac (344837906976459526555596926945481050856192867521296932416228392200503961691179759534697536531581134036893325359314886819930116) (344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (344837906976459526555596926945481050856192867521296932416228392200503961691179759534697536531581134036893325359314886819930116 : Int) * 344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875 = (344837906976459526555596926945481050856192867521296932416228392200503961691179759534697536531581134036893325359314886819930116 : Int) * 344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082F00LogY ^ 2) * q11EdgeS000G009082F00LogH1)) = q11EdgeS000G009082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F00LogY ^ 2) 0 5 q11EdgeS000G009082F00LogH1 q11EdgeS000G009082F00LogH0 q11EdgeS000G009082F00LogH1_exact hBridge32
theorem q11EdgeS000G009082F00LogP0_exact : (q11EdgeS000G009082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082F00LogP0 := by
  have hBridge1 : q11EdgeS000G009082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082F00LogP1_exact : (q11EdgeS000G009082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082F00LogP1 := by
  have hBridge1 : q11EdgeS000G009082F00LogP1 = N3.frac (3768383752091053794169) (5109455259226993287439225) := rfl
  have hBridge2 : q11EdgeS000G009082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082F00LogY = N3.frac (61387162763) (2260410418315) := rfl
  have hInt4 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61387162763 : Int) * (61387162763 : Int) * (5109455259226993287439225 : Int) = (3768383752091053794169 : Int) * 2260410418315 * 2260410418315 := rfl
  have hBridge8 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) = N3.frac (3768383752091053794169) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F00LogY ^ 2) = (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) := pow_two q11EdgeS000G009082F00LogY
  have hBridge10 : (q11EdgeS000G009082F00LogY ^ 2) = N3.frac (3768383752091053794169) (5109455259226993287439225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3768383752091053794169 : Int) * (5109455259226993287439225 : Int) = (3768383752091053794169 : Int) * 1 * 5109455259226993287439225 := rfl
  have hBridge15 : (q11EdgeS000G009082F00LogP0 * (q11EdgeS000G009082F00LogY ^ 2)) = N3.frac (3768383752091053794169) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3768383752091053794169 : Int) * 5109455259226993287439225 = (3768383752091053794169 : Int) * 5109455259226993287439225 := rfl
  have hBridge19 : (q11EdgeS000G009082F00LogP0 * (q11EdgeS000G009082F00LogY ^ 2)) = q11EdgeS000G009082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F00LogY ^ 2) 0 q11EdgeS000G009082F00LogP0 q11EdgeS000G009082F00LogP1 q11EdgeS000G009082F00LogP0_exact hBridge19
theorem q11EdgeS000G009082F00LogP2_exact : (q11EdgeS000G009082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082F00LogP2 := by
  have hBridge1 : q11EdgeS000G009082F00LogP2 = N3.frac (14200716103023848781017114677608570618400561) (26106533046042381173579619590811016622158068600625) := rfl
  have hBridge2 : q11EdgeS000G009082F00LogP1 = N3.frac (3768383752091053794169) (5109455259226993287439225) := rfl
  have hBridge3 : q11EdgeS000G009082F00LogY = N3.frac (61387162763) (2260410418315) := rfl
  have hInt4 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61387162763 : Int) * (61387162763 : Int) * (5109455259226993287439225 : Int) = (3768383752091053794169 : Int) * 2260410418315 * 2260410418315 := rfl
  have hBridge8 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) = N3.frac (3768383752091053794169) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F00LogY ^ 2) = (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) := pow_two q11EdgeS000G009082F00LogY
  have hBridge10 : (q11EdgeS000G009082F00LogY ^ 2) = N3.frac (3768383752091053794169) (5109455259226993287439225) := hBridge9.trans hBridge8
  have hInt11 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26106533046042381173579619590811016622158068600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3768383752091053794169 : Int) * (3768383752091053794169 : Int) * (26106533046042381173579619590811016622158068600625 : Int) = (14200716103023848781017114677608570618400561 : Int) * 5109455259226993287439225 * 5109455259226993287439225 := rfl
  have hBridge15 : (q11EdgeS000G009082F00LogP1 * (q11EdgeS000G009082F00LogY ^ 2)) = N3.frac (14200716103023848781017114677608570618400561) (26106533046042381173579619590811016622158068600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26106533046042381173579619590811016622158068600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26106533046042381173579619590811016622158068600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14200716103023848781017114677608570618400561 : Int) * 26106533046042381173579619590811016622158068600625 = (14200716103023848781017114677608570618400561 : Int) * 26106533046042381173579619590811016622158068600625 := rfl
  have hBridge19 : (q11EdgeS000G009082F00LogP1 * (q11EdgeS000G009082F00LogY ^ 2)) = q11EdgeS000G009082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F00LogY ^ 2) 1 q11EdgeS000G009082F00LogP1 q11EdgeS000G009082F00LogP2 q11EdgeS000G009082F00LogP1_exact hBridge19
theorem q11EdgeS000G009082F00LogP3_exact : (q11EdgeS000G009082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082F00LogP3 := by
  have hBridge1 : q11EdgeS000G009082F00LogP3 = N3.frac (53513747830692858895987038310425769648646505882323017725288128809) (133390162572284541383990903594534497233315255614395442737969736685484515625) := rfl
  have hBridge2 : q11EdgeS000G009082F00LogP2 = N3.frac (14200716103023848781017114677608570618400561) (26106533046042381173579619590811016622158068600625) := rfl
  have hBridge3 : q11EdgeS000G009082F00LogY = N3.frac (61387162763) (2260410418315) := rfl
  have hInt4 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61387162763 : Int) * (61387162763 : Int) * (5109455259226993287439225 : Int) = (3768383752091053794169 : Int) * 2260410418315 * 2260410418315 := rfl
  have hBridge8 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) = N3.frac (3768383752091053794169) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F00LogY ^ 2) = (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) := pow_two q11EdgeS000G009082F00LogY
  have hBridge10 : (q11EdgeS000G009082F00LogY ^ 2) = N3.frac (3768383752091053794169) (5109455259226993287439225) := hBridge9.trans hBridge8
  have hInt11 : (26106533046042381173579619590811016622158068600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133390162572284541383990903594534497233315255614395442737969736685484515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14200716103023848781017114677608570618400561 : Int) * (3768383752091053794169 : Int) * (133390162572284541383990903594534497233315255614395442737969736685484515625 : Int) = (53513747830692858895987038310425769648646505882323017725288128809 : Int) * 26106533046042381173579619590811016622158068600625 * 5109455259226993287439225 := rfl
  have hBridge15 : (q11EdgeS000G009082F00LogP2 * (q11EdgeS000G009082F00LogY ^ 2)) = N3.frac (53513747830692858895987038310425769648646505882323017725288128809) (133390162572284541383990903594534497233315255614395442737969736685484515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133390162572284541383990903594534497233315255614395442737969736685484515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133390162572284541383990903594534497233315255614395442737969736685484515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53513747830692858895987038310425769648646505882323017725288128809 : Int) * 133390162572284541383990903594534497233315255614395442737969736685484515625 = (53513747830692858895987038310425769648646505882323017725288128809 : Int) * 133390162572284541383990903594534497233315255614395442737969736685484515625 := rfl
  have hBridge19 : (q11EdgeS000G009082F00LogP2 * (q11EdgeS000G009082F00LogY ^ 2)) = q11EdgeS000G009082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F00LogY ^ 2) 2 q11EdgeS000G009082F00LogP2 q11EdgeS000G009082F00LogP3 q11EdgeS000G009082F00LogP2_exact hBridge19
theorem q11EdgeS000G009082F00LogP4_exact : (q11EdgeS000G009082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082F00LogP4 := by
  have hBridge1 : q11EdgeS000G009082F00LogP4 = N3.frac (201660337838680846146253891006183366912463667114859750407633871913848035234793845114721) (681551067684102889133170998083107592620090488197094121329612549302638955896571294860003545750390625) := rfl
  have hBridge2 : q11EdgeS000G009082F00LogP3 = N3.frac (53513747830692858895987038310425769648646505882323017725288128809) (133390162572284541383990903594534497233315255614395442737969736685484515625) := rfl
  have hBridge3 : q11EdgeS000G009082F00LogY = N3.frac (61387162763) (2260410418315) := rfl
  have hInt4 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61387162763 : Int) * (61387162763 : Int) * (5109455259226993287439225 : Int) = (3768383752091053794169 : Int) * 2260410418315 * 2260410418315 := rfl
  have hBridge8 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) = N3.frac (3768383752091053794169) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F00LogY ^ 2) = (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) := pow_two q11EdgeS000G009082F00LogY
  have hBridge10 : (q11EdgeS000G009082F00LogY ^ 2) = N3.frac (3768383752091053794169) (5109455259226993287439225) := hBridge9.trans hBridge8
  have hInt11 : (133390162572284541383990903594534497233315255614395442737969736685484515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (681551067684102889133170998083107592620090488197094121329612549302638955896571294860003545750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53513747830692858895987038310425769648646505882323017725288128809 : Int) * (3768383752091053794169 : Int) * (681551067684102889133170998083107592620090488197094121329612549302638955896571294860003545750390625 : Int) = (201660337838680846146253891006183366912463667114859750407633871913848035234793845114721 : Int) * 133390162572284541383990903594534497233315255614395442737969736685484515625 * 5109455259226993287439225 := rfl
  have hBridge15 : (q11EdgeS000G009082F00LogP3 * (q11EdgeS000G009082F00LogY ^ 2)) = N3.frac (201660337838680846146253891006183366912463667114859750407633871913848035234793845114721) (681551067684102889133170998083107592620090488197094121329612549302638955896571294860003545750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681551067684102889133170998083107592620090488197094121329612549302638955896571294860003545750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (681551067684102889133170998083107592620090488197094121329612549302638955896571294860003545750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201660337838680846146253891006183366912463667114859750407633871913848035234793845114721 : Int) * 681551067684102889133170998083107592620090488197094121329612549302638955896571294860003545750390625 = (201660337838680846146253891006183366912463667114859750407633871913848035234793845114721 : Int) * 681551067684102889133170998083107592620090488197094121329612549302638955896571294860003545750390625 := rfl
  have hBridge19 : (q11EdgeS000G009082F00LogP3 * (q11EdgeS000G009082F00LogY ^ 2)) = q11EdgeS000G009082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F00LogY ^ 2) 3 q11EdgeS000G009082F00LogP3 q11EdgeS000G009082F00LogP4 q11EdgeS000G009082F00LogP3_exact hBridge19
theorem q11EdgeS000G009082F00LogP5_exact : (q11EdgeS000G009082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082F00LogP5 := by
  have hBridge1 : q11EdgeS000G009082F00LogP5 = N3.frac (759933540552477636624769226625964090067674870043093072981070233479913488195476660100933170773415872125861849) (3482354687210311974989902767656098165243023257231064201267425255594119624227659908931547131246770416876967981884949697265625) := rfl
  have hBridge2 : q11EdgeS000G009082F00LogP4 = N3.frac (201660337838680846146253891006183366912463667114859750407633871913848035234793845114721) (681551067684102889133170998083107592620090488197094121329612549302638955896571294860003545750390625) := rfl
  have hBridge3 : q11EdgeS000G009082F00LogY = N3.frac (61387162763) (2260410418315) := rfl
  have hInt4 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61387162763 : Int) * (61387162763 : Int) * (5109455259226993287439225 : Int) = (3768383752091053794169 : Int) * 2260410418315 * 2260410418315 := rfl
  have hBridge8 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) = N3.frac (3768383752091053794169) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F00LogY ^ 2) = (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) := pow_two q11EdgeS000G009082F00LogY
  have hBridge10 : (q11EdgeS000G009082F00LogY ^ 2) = N3.frac (3768383752091053794169) (5109455259226993287439225) := hBridge9.trans hBridge8
  have hInt11 : (681551067684102889133170998083107592620090488197094121329612549302638955896571294860003545750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3482354687210311974989902767656098165243023257231064201267425255594119624227659908931547131246770416876967981884949697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (201660337838680846146253891006183366912463667114859750407633871913848035234793845114721 : Int) * (3768383752091053794169 : Int) * (3482354687210311974989902767656098165243023257231064201267425255594119624227659908931547131246770416876967981884949697265625 : Int) = (759933540552477636624769226625964090067674870043093072981070233479913488195476660100933170773415872125861849 : Int) * 681551067684102889133170998083107592620090488197094121329612549302638955896571294860003545750390625 * 5109455259226993287439225 := rfl
  have hBridge15 : (q11EdgeS000G009082F00LogP4 * (q11EdgeS000G009082F00LogY ^ 2)) = N3.frac (759933540552477636624769226625964090067674870043093072981070233479913488195476660100933170773415872125861849) (3482354687210311974989902767656098165243023257231064201267425255594119624227659908931547131246770416876967981884949697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3482354687210311974989902767656098165243023257231064201267425255594119624227659908931547131246770416876967981884949697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3482354687210311974989902767656098165243023257231064201267425255594119624227659908931547131246770416876967981884949697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (759933540552477636624769226625964090067674870043093072981070233479913488195476660100933170773415872125861849 : Int) * 3482354687210311974989902767656098165243023257231064201267425255594119624227659908931547131246770416876967981884949697265625 = (759933540552477636624769226625964090067674870043093072981070233479913488195476660100933170773415872125861849 : Int) * 3482354687210311974989902767656098165243023257231064201267425255594119624227659908931547131246770416876967981884949697265625 := rfl
  have hBridge19 : (q11EdgeS000G009082F00LogP4 * (q11EdgeS000G009082F00LogY ^ 2)) = q11EdgeS000G009082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F00LogY ^ 2) 4 q11EdgeS000G009082F00LogP4 q11EdgeS000G009082F00LogP5 q11EdgeS000G009082F00LogP4_exact hBridge19
theorem q11EdgeS000G009082F00LogP6_exact : (q11EdgeS000G009082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082F00LogP6 := by
  have hBridge1 : q11EdgeS000G009082F00LogP6 = N3.frac (2863721206886984661383725187635096171394816409297310920942932892243880471554090861169660983826055589754434626125863297260575758481) (17792935471060499698122097981087474972076811245965503480937673109295830282080929944216723111753060798095230024799798936798913025627271161640869140625) := rfl
  have hBridge2 : q11EdgeS000G009082F00LogP5 = N3.frac (759933540552477636624769226625964090067674870043093072981070233479913488195476660100933170773415872125861849) (3482354687210311974989902767656098165243023257231064201267425255594119624227659908931547131246770416876967981884949697265625) := rfl
  have hBridge3 : q11EdgeS000G009082F00LogY = N3.frac (61387162763) (2260410418315) := rfl
  have hInt4 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61387162763 : Int) * (61387162763 : Int) * (5109455259226993287439225 : Int) = (3768383752091053794169 : Int) * 2260410418315 * 2260410418315 := rfl
  have hBridge8 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) = N3.frac (3768383752091053794169) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F00LogY ^ 2) = (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) := pow_two q11EdgeS000G009082F00LogY
  have hBridge10 : (q11EdgeS000G009082F00LogY ^ 2) = N3.frac (3768383752091053794169) (5109455259226993287439225) := hBridge9.trans hBridge8
  have hInt11 : (3482354687210311974989902767656098165243023257231064201267425255594119624227659908931547131246770416876967981884949697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17792935471060499698122097981087474972076811245965503480937673109295830282080929944216723111753060798095230024799798936798913025627271161640869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (759933540552477636624769226625964090067674870043093072981070233479913488195476660100933170773415872125861849 : Int) * (3768383752091053794169 : Int) * (17792935471060499698122097981087474972076811245965503480937673109295830282080929944216723111753060798095230024799798936798913025627271161640869140625 : Int) = (2863721206886984661383725187635096171394816409297310920942932892243880471554090861169660983826055589754434626125863297260575758481 : Int) * 3482354687210311974989902767656098165243023257231064201267425255594119624227659908931547131246770416876967981884949697265625 * 5109455259226993287439225 := rfl
  have hBridge15 : (q11EdgeS000G009082F00LogP5 * (q11EdgeS000G009082F00LogY ^ 2)) = N3.frac (2863721206886984661383725187635096171394816409297310920942932892243880471554090861169660983826055589754434626125863297260575758481) (17792935471060499698122097981087474972076811245965503480937673109295830282080929944216723111753060798095230024799798936798913025627271161640869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17792935471060499698122097981087474972076811245965503480937673109295830282080929944216723111753060798095230024799798936798913025627271161640869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17792935471060499698122097981087474972076811245965503480937673109295830282080929944216723111753060798095230024799798936798913025627271161640869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2863721206886984661383725187635096171394816409297310920942932892243880471554090861169660983826055589754434626125863297260575758481 : Int) * 17792935471060499698122097981087474972076811245965503480937673109295830282080929944216723111753060798095230024799798936798913025627271161640869140625 = (2863721206886984661383725187635096171394816409297310920942932892243880471554090861169660983826055589754434626125863297260575758481 : Int) * 17792935471060499698122097981087474972076811245965503480937673109295830282080929944216723111753060798095230024799798936798913025627271161640869140625 := rfl
  have hBridge19 : (q11EdgeS000G009082F00LogP5 * (q11EdgeS000G009082F00LogY ^ 2)) = q11EdgeS000G009082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F00LogY ^ 2) 5 q11EdgeS000G009082F00LogP5 q11EdgeS000G009082F00LogP6 q11EdgeS000G009082F00LogP5_exact hBridge19
def q11EdgeS000G009082F00LogPositive : QI := ⟨((1173052440867 : Rat) / 549755813888), ((293263110217 : Rat) / 137438953472)⟩
theorem q11EdgeS000G009082F00LogPositive_exact : logPos q11EdgeS000G009082F00LogArgument q11EdgeS000G009082F00LogK = q11EdgeS000G009082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082F00LogArgument q11EdgeS000G009082F00LogK q11EdgeS000G009082F00LogDown q11EdgeS000G009082F00LogUp q11EdgeS000G009082F00LogY q11EdgeS000G009082F00LogH0 q11EdgeS000G009082F00LogP6 q11EdgeS000G009082F00LogPositive
    q11EdgeS000G009082F00LogDown_exact q11EdgeS000G009082F00LogUp_exact q11EdgeS000G009082F00LogY_exact q11EdgeS000G009082F00LogH0_exact q11EdgeS000G009082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F00LogDown = N3.frac (1160898790539) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G009082F00LogUp = N3.frac (290224697635) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G009082F00LogY = N3.frac (61387162763) (2260410418315) := rfl
  have hBridge7 : q11EdgeS000G009082F00LogH0 = N3.frac (344837906976459526555596926945481050856192867521296932416228392200503961691179759534697536531581134036893325359314886819930116) (344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875) := rfl
  have hBridge8 : q11EdgeS000G009082F00LogP6 = N3.frac (2863721206886984661383725187635096171394816409297310920942932892243880471554090861169660983826055589754434626125863297260575758481) (17792935471060499698122097981087474972076811245965503480937673109295830282080929944216723111753060798095230024799798936798913025627271161640869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160898790539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160898790538 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2260410418315 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2260410418314 rfl
  have hInt15 : (0 : Int) * 2260410418315 ≤ (61387162763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61387162763 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G009082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (779283530708587964905089413360931013470010933256781424300152685442869473631804939010609812308523402025057779050320628252493477774072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61387162763 : Int) * (344837906976459526555596926945481050856192867521296932416228392200503961691179759534697536531581134036893325359314886819930116 : Int) * (779283530708587964905089413360931013470010933256781424300152685442869473631804939010609812308523402025057779050320628252493477774072265625 : Int) = (21168620722416174166150349323024865696241392065049551159087623174594136426962768640047678821039309564862889810700578415383973503177470508 : Int) * 2260410418315 * 344753114033820885524000373997953718359059302465875355925475100303817842798538330984223165993430271270819830206610020029296875 := rfl
  have hBridge21 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogH0) = N3.frac (21168620722416174166150349323024865696241392065049551159087623174594136426962768640047678821039309564862889810700578415383973503177470508) (779283530708587964905089413360931013470010933256781424300152685442869473631804939010609812308523402025057779050320628252493477774072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (779283530708587964905089413360931013470010933256781424300152685442869473631804939010609812308523402025057779050320628252493477774072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (779283530708587964905089413360931013470010933256781424300152685442869473631804939010609812308523402025057779050320628252493477774072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (21168620722416174166150349323024865696241392065049551159087623174594136426962768640047678821039309564862889810700578415383973503177470508 : Int) * (779283530708587964905089413360931013470010933256781424300152685442869473631804939010609812308523402025057779050320628252493477774072265625 : Int) = (42337241444832348332300698646049731392482784130099102318175246349188272853925537280095357642078619129725779621401156830767947006354941016 : Int) * 1 * 779283530708587964905089413360931013470010933256781424300152685442869473631804939010609812308523402025057779050320628252493477774072265625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogH0)) = N3.frac (42337241444832348332300698646049731392482784130099102318175246349188272853925537280095357642078619129725779621401156830767947006354941016) (779283530708587964905089413360931013470010933256781424300152685442869473631804939010609812308523402025057779050320628252493477774072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17792935471060499698122097981087474972076811245965503480937673109295830282080929944216723111753060798095230024799798936798913025627271161640869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40219336711191665699305102717375356260239237852804180079405914301426114443003799303891132704056264651604066655563861338857523239295442321756572995960330810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61387162763 : Int) * (2863721206886984661383725187635096171394816409297310920942932892243880471554090861169660983826055589754434626125863297260575758481 : Int) * (40219336711191665699305102717375356260239237852804180079405914301426114443003799303891132704056264651604066655563861338857523239295442321756572995960330810546875 : Int) = (175795719835026123954647178892618363724571739652037251962141246890761430798008167253112815371660784968541433595031422352822816108965324643003 : Int) * 2260410418315 * 17792935471060499698122097981087474972076811245965503480937673109295830282080929944216723111753060798095230024799798936798913025627271161640869140625 := rfl
  have hBridge31 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogP6) = N3.frac (175795719835026123954647178892618363724571739652037251962141246890761430798008167253112815371660784968541433595031422352822816108965324643003) (40219336711191665699305102717375356260239237852804180079405914301426114443003799303891132704056264651604066655563861338857523239295442321756572995960330810546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2260410418315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (61387162763 : Int) * (61387162763 : Int) * (5109455259226993287439225 : Int) = (3768383752091053794169 : Int) * 2260410418315 * 2260410418315 := rfl
  have hBridge36 : (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) = N3.frac (3768383752091053794169) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G009082F00LogY ^ 2) = (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogY) := pow_two q11EdgeS000G009082F00LogY
  have hBridge38 : (q11EdgeS000G009082F00LogY ^ 2) = N3.frac (3768383752091053794169) (5109455259226993287439225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5109455259226993287439225 - (3768383752091053794169 : Int) * 1) * (5109455259226993287439225 : Int) = (5105686875474902233645056 : Int) * 1 * 5109455259226993287439225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G009082F00LogY ^ 2)) = N3.frac (5105686875474902233645056) (5109455259226993287439225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40219336711191665699305102717375356260239237852804180079405914301426114443003799303891132704056264651604066655563861338857523239295442321756572995960330810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5109455259226993287439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40189673686995762743183733863570369969837035938550100094505721817349612170214036942252125262519660218637802982392076051032360524649905510039993869926400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5105686875474902233645056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (175795719835026123954647178892618363724571739652037251962141246890761430798008167253112815371660784968541433595031422352822816108965324643003 : Int) * 5109455259226993287439225 * (40189673686995762743183733863570369969837035938550100094505721817349612170214036942252125262519660218637802982392076051032360524649905510039993869926400000000000 : Int) = (175795719835026123954647178892618363724571739652037251962141246890761430798008167253112815371660784968541433595031422352822816108965324643003 : Int) * 40219336711191665699305102717375356260239237852804180079405914301426114443003799303891132704056264651604066655563861338857523239295442321756572995960330810546875 * (5105686875474902233645056 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogP6) / ((1 : Rat) - (q11EdgeS000G009082F00LogY ^ 2))) = N3.frac (175795719835026123954647178892618363724571739652037251962141246890761430798008167253112815371660784968541433595031422352822816108965324643003) (40189673686995762743183733863570369969837035938550100094505721817349612170214036942252125262519660218637802982392076051032360524649905510039993869926400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40189673686995762743183733863570369969837035938550100094505721817349612170214036942252125262519660218637802982392076051032360524649905510039993869926400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20094836843497881371591866931785184984918517969275050047252860908674806085107018471126062631259830109318901491196038025516180262324952755019996934963200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (175795719835026123954647178892618363724571739652037251962141246890761430798008167253112815371660784968541433595031422352822816108965324643003 : Int) * (20094836843497881371591866931785184984918517969275050047252860908674806085107018471126062631259830109318901491196038025516180262324952755019996934963200000000000 : Int) = (175795719835026123954647178892618363724571739652037251962141246890761430798008167253112815371660784968541433595031422352822816108965324643003 : Int) * 1 * 40189673686995762743183733863570369969837035938550100094505721817349612170214036942252125262519660218637802982392076051032360524649905510039993869926400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogP6) / ((1 : Rat) - (q11EdgeS000G009082F00LogY ^ 2)))) = N3.frac (175795719835026123954647178892618363724571739652037251962141246890761430798008167253112815371660784968541433595031422352822816108965324643003) (20094836843497881371591866931785184984918517969275050047252860908674806085107018471126062631259830109318901491196038025516180262324952755019996934963200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G009082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G009082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G009082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G009082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((290224697635 : Int) * 1099511627776 - (1160898790539 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G009082F00LogUp - q11EdgeS000G009082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160898790539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160898790539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160898790539 : Int) = (1 : Int) * 1099511627776 * (1160898790539 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G009082F00LogUp - q11EdgeS000G009082F00LogDown) / q11EdgeS000G009082F00LogDown) = N3.frac (1) (1160898790539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (779283530708587964905089413360931013470010933256781424300152685442869473631804939010609812308523402025057779050320628252493477774072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20094836843497881371591866931785184984918517969275050047252860908674806085107018471126062631259830109318901491196038025516180262324952755019996934963200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (663129615835430085262531608748911104502311092986076651559344409986268600808531609547160066831574393607523749209469254842033948656723440915659898853785600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((42337241444832348332300698646049731392482784130099102318175246349188272853925537280095357642078619129725779621401156830767947006354941016 : Int) * 20094836843497881371591866931785184984918517969275050047252860908674806085107018471126062631259830109318901491196038025516180262324952755019996934963200000000000 - (175795719835026123954647178892618363724571739652037251962141246890761430798008167253112815371660784968541433595031422352822816108965324643003 : Int) * 779283530708587964905089413360931013470010933256781424300152685442869473631804939010609812308523402025057779050320628252493477774072265625) * (663129615835430085262531608748911104502311092986076651559344409986268600808531609547160066831574393607523749209469254842033948656723440915659898853785600000000000 : Int) = (36026782998115434658228197209035402454194056118155562044712437630976827207868316876449968994614993244259073320662245879685165969400531344950487152272974546783717 : Int) * 779283530708587964905089413360931013470010933256781424300152685442869473631804939010609812308523402025057779050320628252493477774072265625 * 20094836843497881371591866931785184984918517969275050047252860908674806085107018471126062631259830109318901491196038025516180262324952755019996934963200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogP6) / ((1 : Rat) - (q11EdgeS000G009082F00LogY ^ 2))))) = N3.frac (36026782998115434658228197209035402454194056118155562044712437630976827207868316876449968994614993244259073320662245879685165969400531344950487152272974546783717) (663129615835430085262531608748911104502311092986076651559344409986268600808531609547160066831574393607523749209469254842033948656723440915659898853785600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G009082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (663129615835430085262531608748911104502311092986076651559344409986268600808531609547160066831574393607523749209469254842033948656723440915659898853785600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6475875154642871926391910241688585004905381767442154800384222753772154304770816499483985027652093687573474113373723191816737779850814852691991199744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((36026782998115434658228197209035402454194056118155562044712437630976827207868316876449968994614993244259073320662245879685165969400531344950487152272974546783717 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 663129615835430085262531608748911104502311092986076651559344409986268600808531609547160066831574393607523749209469254842033948656723440915659898853785600000000000) * (6475875154642871926391910241688585004905381767442154800384222753772154304770816499483985027652093687573474113373723191816737779850814852691991199744000000000000000000000 : Int) = (13818027868012690541860517149759232841177111395442650519358978772598083875870097279051658851926715776747572089109686265447980566826482706946593879529115596033920129895869 : Int) * 663129615835430085262531608748911104502311092986076651559344409986268600808531609547160066831574393607523749209469254842033948656723440915659898853785600000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogP6) / ((1 : Rat) - (q11EdgeS000G009082F00LogY ^ 2))))) + ((q11EdgeS000G009082F00LogK : Rat) * L2.lo)) = N3.frac (13818027868012690541860517149759232841177111395442650519358978772598083875870097279051658851926715776747572089109686265447980566826482706946593879529115596033920129895869) (6475875154642871926391910241688585004905381767442154800384222753772154304770816499483985027652093687573474113373723191816737779850814852691991199744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (779283530708587964905089413360931013470010933256781424300152685442869473631804939010609812308523402025057779050320628252493477774072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20094836843497881371591866931785184984918517969275050047252860908674806085107018471126062631259830109318901491196038025516180262324952755019996934963200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (132625923167086017052506321749782220900462218597215330311868881997253720161706321909432013366314878721504749841893850968406789731344688183131979770757120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((42337241444832348332300698646049731392482784130099102318175246349188272853925537280095357642078619129725779621401156830767947006354941016 : Int) * 20094836843497881371591866931785184984918517969275050047252860908674806085107018471126062631259830109318901491196038025516180262324952755019996934963200000000000 + (175795719835026123954647178892618363724571739652037251962141246890761430798008167253112815371660784968541433595031422352822816108965324643003 : Int) * 779283530708587964905089413360931013470010933256781424300152685442869473631804939010609812308523402025057779050320628252493477774072265625) * (132625923167086017052506321749782220900462218597215330311868881997253720161706321909432013366314878721504749841893850968406789731344688183131979770757120000000000 : Int) = (7205356599623086933966142943629425327040153985013674810106834489602257167473927834248044685456706456592903827038371537521780117334521044047358603092937194644383 : Int) * 779283530708587964905089413360931013470010933256781424300152685442869473631804939010609812308523402025057779050320628252493477774072265625 * 20094836843497881371591866931785184984918517969275050047252860908674806085107018471126062631259830109318901491196038025516180262324952755019996934963200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogP6) / ((1 : Rat) - (q11EdgeS000G009082F00LogY ^ 2))))) = N3.frac (7205356599623086933966142943629425327040153985013674810106834489602257167473927834248044685456706456592903827038371537521780117334521044047358603092937194644383) (132625923167086017052506321749782220900462218597215330311868881997253720161706321909432013366314878721504749841893850968406789731344688183131979770757120000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (132625923167086017052506321749782220900462218597215330311868881997253720161706321909432013366314878721504749841893850968406789731344688183131979770757120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160898790539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (132625923167086017052506321749782220900462218597215330311868881997253720161706321909432013366314878721504749841893850968406789731344688183131979770757120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7205356599623086933966142943629425327040153985013674810106834489602257167473927834248044685456706456592903827038371537521780117334521044047358603092937194644383 : Int) * 1160898790539 + (1 : Int) * 132625923167086017052506321749782220900462218597215330311868881997253720161706321909432013366314878721504749841893850968406789731344688183131979770757120000000000) * (132625923167086017052506321749782220900462218597215330311868881997253720161706321909432013366314878721504749841893850968406789731344688183131979770757120000000000 : Int) = (7205356599737331107745933348428795730004327609230108557224925241178643914244144782835405506653569389615002814515646275306322702052469054457784399619017194644383 : Int) * 132625923167086017052506321749782220900462218597215330311868881997253720161706321909432013366314878721504749841893850968406789731344688183131979770757120000000000 * 1160898790539 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogP6) / ((1 : Rat) - (q11EdgeS000G009082F00LogY ^ 2))))) + ((q11EdgeS000G009082F00LogUp - q11EdgeS000G009082F00LogDown) / q11EdgeS000G009082F00LogDown)) = N3.frac (7205356599737331107745933348428795730004327609230108557224925241178643914244144782835405506653569389615002814515646275306322702052469054457784399619017194644383) (132625923167086017052506321749782220900462218597215330311868881997253720161706321909432013366314878721504749841893850968406789731344688183131979770757120000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G009082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (132625923167086017052506321749782220900462218597215330311868881997253720161706321909432013366314878721504749841893850968406789731344688183131979770757120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6475875154642871926391910241688585004905381767442154800384222753772154304770816499483985027652093687573474113373723191816737779850814852691991199744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7205356599737331107745933348428795730004327609230108557224925241178643914244144782835405506653569389615002814515646275306322702052469054457784399619017194644383 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 132625923167086017052506321749782220900462218597215330311868881997253720161706321909432013366314878721504749841893850968406789731344688183131979770757120000000000) * (6475875154642871926391910241688585004905381767442154800384222753772154304770816499483985027652093687573474113373723191816737779850814852691991199744000000000000000000000 : Int) = (13818027868018268870791091938632424896368665855933292258176548321952328234444613297290778620882560000697351590598072092378342078432832528156208495659899597490806630838851 : Int) * 132625923167086017052506321749782220900462218597215330311868881997253720161706321909432013366314878721504749841893850968406789731344688183131979770757120000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogP6) / ((1 : Rat) - (q11EdgeS000G009082F00LogY ^ 2))))) + ((q11EdgeS000G009082F00LogUp - q11EdgeS000G009082F00LogDown) / q11EdgeS000G009082F00LogDown)) + ((q11EdgeS000G009082F00LogK : Rat) * L2.hi)) = N3.frac (13818027868018268870791091938632424896368665855933292258176548321952328234444613297290778620882560000697351590598072092378342078432832528156208495659899597490806630838851) (6475875154642871926391910241688585004905381767442154800384222753772154304770816499483985027652093687573474113373723191816737779850814852691991199744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6475875154642871926391910241688585004905381767442154800384222753772154304770816499483985027652093687573474113373723191816737779850814852691991199744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2346104881734 : Int) * 6475875154642871926391910241688585004905381767442154800384222753772154304770816499483985027652093687573474113373723191816737779850814852691991199744000000000000000000000 ≤ (13818027868012690541860517149759232841177111395442650519358978772598083875870097279051658851926715776747572089109686265447980566826482706946593879529115596033920129895869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5200258032615347965796988296296528951831020954735248842217869399774352117067364548240636971369768560726711650918953284815439521089573975490842304827971732180285568057344 rfl
  have hInt114 : (13818027868012690541860517149759232841177111395442650519358978772598083875870097279051658851926715776747572089109686265447980566826482706946593879529115596033920129895869 : Int) * 1099511627776 < ((2346104881734 : Int)+1) * 6475875154642871926391910241688585004905381767442154800384222753772154304770816499483985027652093687573474113373723191816737779850814852691991199744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1275617122027523960594921945392056053074360812706905958166353353997802187703451951243348056282325126846762462454769907001298258761240877201148894916028267819714431942655 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogP6) / ((1 : Rat) - (q11EdgeS000G009082F00LogY ^ 2))))) + ((q11EdgeS000G009082F00LogK : Rat) * L2.lo))) = N3.frac (2346104881734) 1099511627776 := root129_rdn_cert (2346104881734 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6475875154642871926391910241688585004905381767442154800384222753772154304770816499483985027652093687573474113373723191816737779850814852691991199744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2346104881736 : Int)-1) * 6475875154642871926391910241688585004905381767442154800384222753772154304770816499483985027652093687573474113373723191816737779850814852691991199744000000000000000000000 < (13818027868018268870791091938632424896368665855933292258176548321952328234444613297290778620882560000697351590598072092378342078432832528156208495659899597490806630838851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4857820400698715448676007507344820288744617049446034760409630996733328017777230414817966487027218630926152864474833115436310197108695006398555450004003868879383351525375 rfl
  have hInt118 : (13818027868018268870791091938632424896368665855933292258176548321952328234444613297290778620882560000697351590598072092378342078432832528156208495659899597490806630838851 : Int) * 1099511627776 ≤ (2346104881736 : Int) * 6475875154642871926391910241688585004905381767442154800384222753772154304770816499483985027652093687573474113373723191816737779850814852691991199744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1618054753944156477715902734343764716160764717996120039974591757038826286993586084666018540624875056647321248898890076380427582742119846293435749739996131120616648474624 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogP6) / ((1 : Rat) - (q11EdgeS000G009082F00LogY ^ 2))))) + ((q11EdgeS000G009082F00LogUp - q11EdgeS000G009082F00LogDown) / q11EdgeS000G009082F00LogDown)) + ((q11EdgeS000G009082F00LogK : Rat) * L2.hi))) = N3.frac (2346104881736) 1099511627776 := root129_rup_cert (2346104881736 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G009082F00LogPositive.lo = N3.frac (1173052440867) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G009082F00LogPositive.hi = N3.frac (293263110217) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2346104881734 : Int) * 549755813888 = (1173052440867 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogP6) / ((1 : Rat) - (q11EdgeS000G009082F00LogY ^ 2))))) + ((q11EdgeS000G009082F00LogK : Rat) * L2.lo))) = q11EdgeS000G009082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2346104881736 : Int) * 137438953472 = (293263110217 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082F00LogY * q11EdgeS000G009082F00LogP6) / ((1 : Rat) - (q11EdgeS000G009082F00LogY ^ 2))))) + ((q11EdgeS000G009082F00LogUp - q11EdgeS000G009082F00LogDown) / q11EdgeS000G009082F00LogDown)) + ((q11EdgeS000G009082F00LogK : Rat) * L2.hi))) = q11EdgeS000G009082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G009082F00LogValue : QI := ⟨((1173052440867 : Rat) / 549755813888), ((293263110217 : Rat) / 137438953472)⟩
theorem q11EdgeS000G009082F00LogValue_exact : logI q11EdgeS000G009082F00LogArgument = q11EdgeS000G009082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082F00LogArgument q11EdgeS000G009082F00LogK q11EdgeS000G009082F00LogPositive q11EdgeS000G009082F00LogValue q11EdgeS000G009082F00LogK_exact q11EdgeS000G009082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F00LogArgument = N3.frac (13199292726402639809773280151411665578401321) (1562665922017164178753632733461558025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562665922017164178753632733461558025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562665922017164178753632733461558024999999 rfl
  have hInt7 : (0 : Int) * 1562665922017164178753632733461558025000000 < (13199292726402639809773280151411665578401321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13199292726402639809773280151411665578401320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082F00LogPositive.lo = N3.frac (1173052440867) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G009082F00LogPositive.hi = N3.frac (293263110217) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G009082F00LogValue.lo = N3.frac (1173052440867) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G009082F00LogValue.hi = N3.frac (293263110217) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1173052440867 : Int) * 549755813888 = (1173052440867 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G009082F00LogPositive.lo = q11EdgeS000G009082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (293263110217 : Int) * 137438953472 = (293263110217 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G009082F00LogPositive.hi = q11EdgeS000G009082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082F00AtanMagnitude : Rat := ((173001105485350101209 : Rat) / 993224525000000000)
def q11EdgeS000G009082F00AtanReduced : Rat := ((993224525000000000 : Rat) / 173001105485350101209)
def q11EdgeS000G009082F00AtanRatio : Rat := ((993224525000000000 : Rat) / 173001105485350101209)
def q11EdgeS000G009082F00AtanDown : Rat := ((1578114069 : Rat) / 274877906944)
def q11EdgeS000G009082F00AtanUp : Rat := ((6312456277 : Rat) / 1099511627776)
def q11EdgeS000G009082F00AtanIndex : Nat := 0
theorem q11EdgeS000G009082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082F00AtanArgument = q11EdgeS000G009082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082F00AtanArgument = N3.frac (173001105485350101209) (993224525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (993224525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993224524999999999 rfl
  have hInt5 : (0 : Int) * 993224525000000000 ≤ (173001105485350101209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173001105485350101209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082F00AtanMagnitude = N3.frac (173001105485350101209) (993224525000000000) := rfl
  have hInt8 : (993224525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (993224525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (173001105485350101209 : Int) * 993224525000000000 = (173001105485350101209 : Int) * 993224525000000000 := rfl
  have hBridge11 : q11EdgeS000G009082F00AtanArgument = q11EdgeS000G009082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082F00AtanMagnitude = q11EdgeS000G009082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G009082F00AtanMagnitude = N3.frac (173001105485350101209) (993224525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (993224525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993224524999999999 rfl
  have hInt5 : (1 : Int) * 993224525000000000 < (173001105485350101209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172007880960350101208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (993224525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (173001105485350101209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (173001105485350101209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 993224525000000000 * (173001105485350101209 : Int) = (993224525000000000 : Int) * 1 * (173001105485350101209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082F00AtanMagnitude) = N3.frac (993224525000000000) (173001105485350101209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082F00AtanReduced = N3.frac (993224525000000000) (173001105485350101209) := rfl
  have hInt14 : (173001105485350101209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (173001105485350101209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (993224525000000000 : Int) * 173001105485350101209 = (993224525000000000 : Int) * 173001105485350101209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082F00AtanMagnitude) = q11EdgeS000G009082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082F00AtanIndex_exact : atIdx q11EdgeS000G009082F00AtanReduced = q11EdgeS000G009082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G009082F00AtanReduced = N3.frac (993224525000000000) (173001105485350101209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (173001105485350101209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173001105485350101208 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (993224525000000000 : Int) * 8 < (1 : Int) * 173001105485350101209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165055309285350101208 rfl
  have hBridge13 : q11EdgeS000G009082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082F00AtanIndex]
theorem q11EdgeS000G009082F00AtanRatio_exact : (q11EdgeS000G009082F00AtanReduced - (q11EdgeS000G009082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082F00AtanReduced * ((q11EdgeS000G009082F00AtanIndex : Rat) / 4)) = q11EdgeS000G009082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G009082F00AtanReduced = N3.frac (993224525000000000) (173001105485350101209) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (173001105485350101209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (173001105485350101209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((993224525000000000 : Int) * 1 - (0 : Int) * 173001105485350101209) * (173001105485350101209 : Int) = (993224525000000000 : Int) * 173001105485350101209 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082F00AtanReduced - ((q11EdgeS000G009082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (993224525000000000) (173001105485350101209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (173001105485350101209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (993224525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 173001105485350101209 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082F00AtanReduced * ((q11EdgeS000G009082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082F00AtanReduced * ((q11EdgeS000G009082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (173001105485350101209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (173001105485350101209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (993224525000000000 : Int) * 1 * (173001105485350101209 : Int) = (993224525000000000 : Int) * 173001105485350101209 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082F00AtanReduced - ((q11EdgeS000G009082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082F00AtanReduced * ((q11EdgeS000G009082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (993224525000000000) (173001105485350101209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082F00AtanRatio = N3.frac (993224525000000000) (173001105485350101209) := rfl
  have hInt35 : (173001105485350101209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (173001105485350101209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (993224525000000000 : Int) * 173001105485350101209 = (993224525000000000 : Int) * 173001105485350101209 := rfl
  have hBridge38 : ((q11EdgeS000G009082F00AtanReduced - ((q11EdgeS000G009082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082F00AtanReduced * ((q11EdgeS000G009082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082F00AtanDown_exact : rdn q11EdgeS000G009082F00AtanRatio = q11EdgeS000G009082F00AtanDown := by
  have hBridge1 : q11EdgeS000G009082F00AtanRatio = N3.frac (993224525000000000) (173001105485350101209) := rfl
  have hInt2 : 0 < (173001105485350101209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6312456276 : Int) * 173001105485350101209 ≤ (993224525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153858133966012762316 rfl
  have hInt4 : (993224525000000000 : Int) * 1099511627776 < ((6312456276 : Int)+1) * 173001105485350101209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19142971519337338892 rfl
  have hBridge5 : (rdn q11EdgeS000G009082F00AtanRatio) = N3.frac (6312456276) 1099511627776 := root129_rdn_cert (6312456276 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082F00AtanDown = N3.frac (1578114069) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6312456276 : Int) * 274877906944 = (1578114069 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082F00AtanRatio) = q11EdgeS000G009082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082F00AtanUp_exact : rup q11EdgeS000G009082F00AtanRatio = q11EdgeS000G009082F00AtanUp := by
  have hBridge1 : q11EdgeS000G009082F00AtanRatio = N3.frac (993224525000000000) (173001105485350101209) := rfl
  have hInt2 : 0 < (173001105485350101209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6312456277 : Int)-1) * 173001105485350101209 < (993224525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153858133966012762315 rfl
  have hInt4 : (993224525000000000 : Int) * 1099511627776 ≤ (6312456277 : Int) * 173001105485350101209 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19142971519337338893 rfl
  have hBridge5 : (rup q11EdgeS000G009082F00AtanRatio) = N3.frac (6312456277) 1099511627776 := root129_rup_cert (6312456277 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082F00AtanUp = N3.frac (6312456277) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6312456277 : Int) * 1099511627776 = (6312456277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082F00AtanRatio) = q11EdgeS000G009082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082F00AtanH0 : Rat := ((135442908213145481453319497650361435958266210158123966258994411887303319755842716915837347432803589126304620865715331 : Rat) / (55 * 2 ^ 380))
def q11EdgeS000G009082F00AtanH1 : Rat := ((1792556208907398840124986933970793485524596938784762024534578758443932792724480363624300420527 : Rat) / (165 * 2 ^ 304))
def q11EdgeS000G009082F00AtanH2 : Rat := ((4744838904038840649429429985511227952213313043319320126787940402866291 : Rat) / (55 * 2 ^ 228))
def q11EdgeS000G009082F00AtanH3 : Rat := ((62797288601092816813485598453049676261467526615 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G009082F00AtanH4 : Rat := ((831114086988924575979647 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G009082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082F00AtanP1 : Rat := ((2490444014775736761 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G009082F00AtanP2 : Rat := ((6202311390732290142346164830366771121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G009082F00AtanP3 : Rat := ((15446509280824608010477286290780093409083353165432879081 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G009082F00AtanP4 : Rat := ((38468666587607515081852927752979851152291943942340033789634269915199596641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G009082F00AtanP5 : Rat := ((95804060459510501335674920439638381018300072002765368624176831332170566988409636740795819801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G009082F00AtanP6 : Rat := ((238594648962600748973079458210446290862454412477475983318076595368181795612132097936151835166114667028767404561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G009082F00AtanH6_exact : hsum (-q11EdgeS000G009082F00AtanDown ^ 2) 6 0 = q11EdgeS000G009082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G009082F00AtanDown = N3.frac (1578114069) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1578114069 : Int) * (1578114069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2490444014775736761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F00AtanDown ^ 2) = (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) := pow_two q11EdgeS000G009082F00AtanDown
  have hBridge8 : (q11EdgeS000G009082F00AtanDown ^ 2) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F00AtanDown ^ 2)) = N3.frac (-2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082F00AtanH5_exact : hsum (-q11EdgeS000G009082F00AtanDown ^ 2) 5 1 = q11EdgeS000G009082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G009082F00AtanDown = N3.frac (1578114069) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1578114069 : Int) * (1578114069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2490444014775736761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F00AtanDown ^ 2) = (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) := pow_two q11EdgeS000G009082F00AtanDown
  have hBridge8 : (q11EdgeS000G009082F00AtanDown ^ 2) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F00AtanDown ^ 2)) = N3.frac (-2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2490444014775736761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH6)) = q11EdgeS000G009082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F00AtanDown ^ 2) 5 0 q11EdgeS000G009082F00AtanH6 q11EdgeS000G009082F00AtanH5 q11EdgeS000G009082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d9e6520d1ea73494 : q11EdgeS000G009082F00AtanH4 = N3.frac (831114086988924575979647) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F00AtanH4_exact : hsum (-q11EdgeS000G009082F00AtanDown ^ 2) 4 2 = q11EdgeS000G009082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G009082F00AtanDown = N3.frac (1578114069) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1578114069 : Int) * (1578114069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2490444014775736761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F00AtanDown ^ 2) = (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) := pow_two q11EdgeS000G009082F00AtanDown
  have hBridge8 : (q11EdgeS000G009082F00AtanDown ^ 2) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F00AtanDown ^ 2)) = N3.frac (-2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F00AtanH4 = N3.frac (831114086988924575979647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d9e6520d1ea73494
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2490444014775736761 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-2490444014775736761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH5) = N3.frac (-2490444014775736761) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-2490444014775736761 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831114086988924575979647 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH5)) = N3.frac (831114086988924575979647) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831114086988924575979647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831114086988924575979647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH5)) = q11EdgeS000G009082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F00AtanDown ^ 2) 4 1 q11EdgeS000G009082F00AtanH5 q11EdgeS000G009082F00AtanH4 q11EdgeS000G009082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_60f3c2dde7f27dc4 : q11EdgeS000G009082F00AtanH3 = N3.frac (62797288601092816813485598453049676261467526615) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F00AtanH3_exact : hsum (-q11EdgeS000G009082F00AtanDown ^ 2) 3 3 = q11EdgeS000G009082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G009082F00AtanDown = N3.frac (1578114069) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1578114069 : Int) * (1578114069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2490444014775736761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F00AtanDown ^ 2) = (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) := pow_two q11EdgeS000G009082F00AtanDown
  have hBridge8 : (q11EdgeS000G009082F00AtanDown ^ 2) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F00AtanDown ^ 2)) = N3.frac (-2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F00AtanH3 = N3.frac (62797288601092816813485598453049676261467526615) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_60f3c2dde7f27dc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F00AtanH4 = N3.frac (831114086988924575979647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d9e6520d1ea73494
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2490444014775736761 : Int) * (831114086988924575979647 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-229982567059707582712028961158534196189263 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH4) = N3.frac (-229982567059707582712028961158534196189263) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-229982567059707582712028961158534196189263 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62797288601092816813485598453049676261467526615 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH4)) = N3.frac (62797288601092816813485598453049676261467526615) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62797288601092816813485598453049676261467526615 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62797288601092816813485598453049676261467526615 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH4)) = q11EdgeS000G009082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F00AtanDown ^ 2) 3 2 q11EdgeS000G009082F00AtanH4 q11EdgeS000G009082F00AtanH3 q11EdgeS000G009082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_576ad755654013ac : q11EdgeS000G009082F00AtanH2 = N3.frac (4744838904038840649429429985511227952213313043319320126787940402866291) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F00AtanH2_exact : hsum (-q11EdgeS000G009082F00AtanDown ^ 2) 2 4 = q11EdgeS000G009082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G009082F00AtanDown = N3.frac (1578114069) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1578114069 : Int) * (1578114069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2490444014775736761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F00AtanDown ^ 2) = (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) := pow_two q11EdgeS000G009082F00AtanDown
  have hBridge8 : (q11EdgeS000G009082F00AtanDown ^ 2) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F00AtanDown ^ 2)) = N3.frac (-2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F00AtanH2 = N3.frac (4744838904038840649429429985511227952213313043319320126787940402866291) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_576ad755654013ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F00AtanH3 = N3.frac (62797288601092816813485598453049676261467526615) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_60f3c2dde7f27dc4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2490444014775736761 : Int) * (62797288601092816813485598453049676261467526615 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-22341875934390886392933960845409269364875009564125977259000199145 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH3) = N3.frac (-22341875934390886392933960845409269364875009564125977259000199145) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-22341875934390886392933960845409269364875009564125977259000199145 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4744838904038840649429429985511227952213313043319320126787940402866291 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH3)) = N3.frac (4744838904038840649429429985511227952213313043319320126787940402866291) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4744838904038840649429429985511227952213313043319320126787940402866291 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4744838904038840649429429985511227952213313043319320126787940402866291 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH3)) = q11EdgeS000G009082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F00AtanDown ^ 2) 2 3 q11EdgeS000G009082F00AtanH3 q11EdgeS000G009082F00AtanH2 q11EdgeS000G009082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a553eb7a4ef12e0e : q11EdgeS000G009082F00AtanH1 = N3.frac (1792556208907398840124986933970793485524596938784762024534578758443932792724480363624300420527) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F00AtanH1_exact : hsum (-q11EdgeS000G009082F00AtanDown ^ 2) 1 5 = q11EdgeS000G009082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G009082F00AtanDown = N3.frac (1578114069) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1578114069 : Int) * (1578114069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2490444014775736761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F00AtanDown ^ 2) = (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) := pow_two q11EdgeS000G009082F00AtanDown
  have hBridge8 : (q11EdgeS000G009082F00AtanDown ^ 2) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F00AtanDown ^ 2)) = N3.frac (-2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F00AtanH1 = N3.frac (1792556208907398840124986933970793485524596938784762024534578758443932792724480363624300420527) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a553eb7a4ef12e0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F00AtanH2 = N3.frac (4744838904038840649429429985511227952213313043319320126787940402866291) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_576ad755654013ac
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2490444014775736761 : Int) * (4744838904038840649429429985511227952213313043319320126787940402866291 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-11816755649638597081757276486432066898415880420625341741612329307583689085312605696423451 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH2) = N3.frac (-11816755649638597081757276486432066898415880420625341741612329307583689085312605696423451) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-11816755649638597081757276486432066898415880420625341741612329307583689085312605696423451 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1792556208907398840124986933970793485524596938784762024534578758443932792724480363624300420527 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH2)) = N3.frac (1792556208907398840124986933970793485524596938784762024534578758443932792724480363624300420527) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1792556208907398840124986933970793485524596938784762024534578758443932792724480363624300420527 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1792556208907398840124986933970793485524596938784762024534578758443932792724480363624300420527 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH2)) = q11EdgeS000G009082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F00AtanDown ^ 2) 1 4 q11EdgeS000G009082F00AtanH2 q11EdgeS000G009082F00AtanH1 q11EdgeS000G009082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_28f296ac61daa9ee : q11EdgeS000G009082F00AtanH0 = N3.frac (135442908213145481453319497650361435958266210158123966258994411887303319755842716915837347432803589126304620865715331) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F00AtanH0_exact : hsum (-q11EdgeS000G009082F00AtanDown ^ 2) 0 6 = q11EdgeS000G009082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G009082F00AtanDown = N3.frac (1578114069) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1578114069 : Int) * (1578114069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2490444014775736761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F00AtanDown ^ 2) = (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) := pow_two q11EdgeS000G009082F00AtanDown
  have hBridge8 : (q11EdgeS000G009082F00AtanDown ^ 2) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F00AtanDown ^ 2)) = N3.frac (-2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F00AtanH0 = N3.frac (135442908213145481453319497650361435958266210158123966258994411887303319755842716915837347432803589126304620865715331) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_28f296ac61daa9ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F00AtanH1 = N3.frac (1792556208907398840124986933970793485524596938784762024534578758443932792724480363624300420527) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a553eb7a4ef12e0e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2490444014775736761 : Int) * (1792556208907398840124986933970793485524596938784762024534578758443932792724480363624300420527 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-1488086960540838889702693882236496695393584101006662077846689791348833678944560899192818363308388968162850964349 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH1) = N3.frac (-1488086960540838889702693882236496695393584101006662077846689791348833678944560899192818363308388968162850964349) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-1488086960540838889702693882236496695393584101006662077846689791348833678944560899192818363308388968162850964349 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135442908213145481453319497650361435958266210158123966258994411887303319755842716915837347432803589126304620865715331 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH1)) = N3.frac (135442908213145481453319497650361435958266210158123966258994411887303319755842716915837347432803589126304620865715331) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135442908213145481453319497650361435958266210158123966258994411887303319755842716915837347432803589126304620865715331 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135442908213145481453319497650361435958266210158123966258994411887303319755842716915837347432803589126304620865715331 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082F00AtanDown ^ 2)) * q11EdgeS000G009082F00AtanH1)) = q11EdgeS000G009082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F00AtanDown ^ 2) 0 5 q11EdgeS000G009082F00AtanH1 q11EdgeS000G009082F00AtanH0 q11EdgeS000G009082F00AtanH1_exact hBridge33
theorem q11EdgeS000G009082F00AtanP0_exact : (q11EdgeS000G009082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G009082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c7918bb01150b4e7 : q11EdgeS000G009082F00AtanP1 = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F00AtanP1_exact : (q11EdgeS000G009082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G009082F00AtanP1 = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c7918bb01150b4e7
  have hBridge2 : q11EdgeS000G009082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082F00AtanDown = N3.frac (1578114069) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1578114069 : Int) * (1578114069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2490444014775736761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F00AtanDown ^ 2) = (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) := pow_two q11EdgeS000G009082F00AtanDown
  have hBridge10 : (q11EdgeS000G009082F00AtanDown ^ 2) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2490444014775736761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2490444014775736761 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F00AtanP0 * (q11EdgeS000G009082F00AtanDown ^ 2)) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2490444014775736761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (2490444014775736761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F00AtanP0 * (q11EdgeS000G009082F00AtanDown ^ 2)) = q11EdgeS000G009082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F00AtanDown ^ 2) 0 q11EdgeS000G009082F00AtanP0 q11EdgeS000G009082F00AtanP1 q11EdgeS000G009082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4fbc05e686a66263 : q11EdgeS000G009082F00AtanP2 = N3.frac (6202311390732290142346164830366771121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F00AtanP2_exact : (q11EdgeS000G009082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G009082F00AtanP2 = N3.frac (6202311390732290142346164830366771121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4fbc05e686a66263
  have hBridge2 : q11EdgeS000G009082F00AtanP1 = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c7918bb01150b4e7
  have hBridge3 : q11EdgeS000G009082F00AtanDown = N3.frac (1578114069) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1578114069 : Int) * (1578114069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2490444014775736761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F00AtanDown ^ 2) = (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) := pow_two q11EdgeS000G009082F00AtanDown
  have hBridge10 : (q11EdgeS000G009082F00AtanDown ^ 2) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2490444014775736761 : Int) * (2490444014775736761 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (6202311390732290142346164830366771121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F00AtanP1 * (q11EdgeS000G009082F00AtanDown ^ 2)) = N3.frac (6202311390732290142346164830366771121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6202311390732290142346164830366771121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (6202311390732290142346164830366771121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F00AtanP1 * (q11EdgeS000G009082F00AtanDown ^ 2)) = q11EdgeS000G009082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F00AtanDown ^ 2) 1 q11EdgeS000G009082F00AtanP1 q11EdgeS000G009082F00AtanP2 q11EdgeS000G009082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c6a5388cac280284 : q11EdgeS000G009082F00AtanP3 = N3.frac (15446509280824608010477286290780093409083353165432879081) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F00AtanP3_exact : (q11EdgeS000G009082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G009082F00AtanP3 = N3.frac (15446509280824608010477286290780093409083353165432879081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c6a5388cac280284
  have hBridge2 : q11EdgeS000G009082F00AtanP2 = N3.frac (6202311390732290142346164830366771121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4fbc05e686a66263
  have hBridge3 : q11EdgeS000G009082F00AtanDown = N3.frac (1578114069) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1578114069 : Int) * (1578114069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2490444014775736761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F00AtanDown ^ 2) = (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) := pow_two q11EdgeS000G009082F00AtanDown
  have hBridge10 : (q11EdgeS000G009082F00AtanDown ^ 2) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6202311390732290142346164830366771121 : Int) * (2490444014775736761 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (15446509280824608010477286290780093409083353165432879081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F00AtanP2 * (q11EdgeS000G009082F00AtanDown ^ 2)) = N3.frac (15446509280824608010477286290780093409083353165432879081) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15446509280824608010477286290780093409083353165432879081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (15446509280824608010477286290780093409083353165432879081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F00AtanP2 * (q11EdgeS000G009082F00AtanDown ^ 2)) = q11EdgeS000G009082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F00AtanDown ^ 2) 2 q11EdgeS000G009082F00AtanP2 q11EdgeS000G009082F00AtanP3 q11EdgeS000G009082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_081ec99d4a598a4d : q11EdgeS000G009082F00AtanP4 = N3.frac (38468666587607515081852927752979851152291943942340033789634269915199596641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F00AtanP4_exact : (q11EdgeS000G009082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G009082F00AtanP4 = N3.frac (38468666587607515081852927752979851152291943942340033789634269915199596641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_081ec99d4a598a4d
  have hBridge2 : q11EdgeS000G009082F00AtanP3 = N3.frac (15446509280824608010477286290780093409083353165432879081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c6a5388cac280284
  have hBridge3 : q11EdgeS000G009082F00AtanDown = N3.frac (1578114069) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1578114069 : Int) * (1578114069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2490444014775736761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F00AtanDown ^ 2) = (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) := pow_two q11EdgeS000G009082F00AtanDown
  have hBridge10 : (q11EdgeS000G009082F00AtanDown ^ 2) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15446509280824608010477286290780093409083353165432879081 : Int) * (2490444014775736761 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (38468666587607515081852927752979851152291943942340033789634269915199596641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F00AtanP3 * (q11EdgeS000G009082F00AtanDown ^ 2)) = N3.frac (38468666587607515081852927752979851152291943942340033789634269915199596641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38468666587607515081852927752979851152291943942340033789634269915199596641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (38468666587607515081852927752979851152291943942340033789634269915199596641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F00AtanP3 * (q11EdgeS000G009082F00AtanDown ^ 2)) = q11EdgeS000G009082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F00AtanDown ^ 2) 3 q11EdgeS000G009082F00AtanP3 q11EdgeS000G009082F00AtanP4 q11EdgeS000G009082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eb4781ca0046659f : q11EdgeS000G009082F00AtanP5 = N3.frac (95804060459510501335674920439638381018300072002765368624176831332170566988409636740795819801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F00AtanP5_exact : (q11EdgeS000G009082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G009082F00AtanP5 = N3.frac (95804060459510501335674920439638381018300072002765368624176831332170566988409636740795819801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_eb4781ca0046659f
  have hBridge2 : q11EdgeS000G009082F00AtanP4 = N3.frac (38468666587607515081852927752979851152291943942340033789634269915199596641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_081ec99d4a598a4d
  have hBridge3 : q11EdgeS000G009082F00AtanDown = N3.frac (1578114069) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1578114069 : Int) * (1578114069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2490444014775736761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F00AtanDown ^ 2) = (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) := pow_two q11EdgeS000G009082F00AtanDown
  have hBridge10 : (q11EdgeS000G009082F00AtanDown ^ 2) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38468666587607515081852927752979851152291943942340033789634269915199596641 : Int) * (2490444014775736761 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (95804060459510501335674920439638381018300072002765368624176831332170566988409636740795819801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F00AtanP4 * (q11EdgeS000G009082F00AtanDown ^ 2)) = N3.frac (95804060459510501335674920439638381018300072002765368624176831332170566988409636740795819801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95804060459510501335674920439638381018300072002765368624176831332170566988409636740795819801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (95804060459510501335674920439638381018300072002765368624176831332170566988409636740795819801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F00AtanP4 * (q11EdgeS000G009082F00AtanDown ^ 2)) = q11EdgeS000G009082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F00AtanDown ^ 2) 4 q11EdgeS000G009082F00AtanP4 q11EdgeS000G009082F00AtanP5 q11EdgeS000G009082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_65eedcea0e4293ca : q11EdgeS000G009082F00AtanP6 = N3.frac (238594648962600748973079458210446290862454412477475983318076595368181795612132097936151835166114667028767404561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F00AtanP6_exact : (q11EdgeS000G009082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G009082F00AtanP6 = N3.frac (238594648962600748973079458210446290862454412477475983318076595368181795612132097936151835166114667028767404561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_65eedcea0e4293ca
  have hBridge2 : q11EdgeS000G009082F00AtanP5 = N3.frac (95804060459510501335674920439638381018300072002765368624176831332170566988409636740795819801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_eb4781ca0046659f
  have hBridge3 : q11EdgeS000G009082F00AtanDown = N3.frac (1578114069) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1578114069 : Int) * (1578114069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2490444014775736761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F00AtanDown ^ 2) = (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanDown) := pow_two q11EdgeS000G009082F00AtanDown
  have hBridge10 : (q11EdgeS000G009082F00AtanDown ^ 2) = N3.frac (2490444014775736761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95804060459510501335674920439638381018300072002765368624176831332170566988409636740795819801 : Int) * (2490444014775736761 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (238594648962600748973079458210446290862454412477475983318076595368181795612132097936151835166114667028767404561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F00AtanP5 * (q11EdgeS000G009082F00AtanDown ^ 2)) = N3.frac (238594648962600748973079458210446290862454412477475983318076595368181795612132097936151835166114667028767404561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238594648962600748973079458210446290862454412477475983318076595368181795612132097936151835166114667028767404561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (238594648962600748973079458210446290862454412477475983318076595368181795612132097936151835166114667028767404561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F00AtanP5 * (q11EdgeS000G009082F00AtanDown ^ 2)) = q11EdgeS000G009082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F00AtanDown ^ 2) 5 q11EdgeS000G009082F00AtanP5 q11EdgeS000G009082F00AtanP6 q11EdgeS000G009082F00AtanP5_exact hBridge19
def q11EdgeS000G009082F00AtanSeries : QI := ⟨((209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357 : Rat) / (715 * 2 ^ 494)), ((209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS000G009082F00AtanShifted : QI := ⟨((209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357 : Rat) / (715 * 2 ^ 494)), ((209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS000G009082F00AtanPositive : QI := ⟨((1091650591316547430357275608483405949016923502879194039614447000763041897399460941446191829355948423161570147576341656367208541909817700984314012826168255282937767001 : Rat) / (13637542724609375 * 2 ^ 494)), ((1091650591317181817186778029382623628234719498979801544259539993120502823712513138368990736068359638793463595079735321180147091849259663775515643941250382222283856807 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS000G009082F00AtanValue : QI := ⟨((860398219627 : Rat) / 549755813888), ((215099554907 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_368e3267613a4f49 : q11EdgeS000G009082F00AtanSeries.lo = N3.frac (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d22e6b06a144202b : q11EdgeS000G009082F00AtanSeries.hi = N3.frac (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F00AtanSeries_exact : atser q11EdgeS000G009082F00AtanRatio = q11EdgeS000G009082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082F00AtanRatio q11EdgeS000G009082F00AtanDown q11EdgeS000G009082F00AtanUp q11EdgeS000G009082F00AtanH0 q11EdgeS000G009082F00AtanP6 q11EdgeS000G009082F00AtanSeries
    q11EdgeS000G009082F00AtanDown_exact q11EdgeS000G009082F00AtanUp_exact q11EdgeS000G009082F00AtanH0_exact q11EdgeS000G009082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F00AtanDown = N3.frac (1578114069) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G009082F00AtanUp = N3.frac (6312456277) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082F00AtanH0 = N3.frac (135442908213145481453319497650361435958266210158123966258994411887303319755842716915837347432803589126304620865715331) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_28f296ac61daa9ee
  have hBridge7 : q11EdgeS000G009082F00AtanP6 = N3.frac (238594648962600748973079458210446290862454412477475983318076595368181795612132097936151835166114667028767404561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_65eedcea0e4293ca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (1578114069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1578114069 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (1578114069 : Int) * (135442908213145481453319497650361435958266210158123966258994411887303319755842716915837347432803589126304620865715331 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (213744358997440535025262065994047825020782403097846145799400379191734211377101036516067206899348376113916740167896323600091839 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanH0) = N3.frac (213744358997440535025262065994047825020782403097846145799400379191734211377101036516067206899348376113916740167896323600091839) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1578114069 : Int) * (238594648962600748973079458210446290862454412477475983318076595368181795612132097936151835166114667028767404561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (376529572315996496784353995256802854378905452201833994883865977170147926605188130839527074795814508105348268866328868709 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanP6) = N3.frac (376529572315996496784353995256802854378905452201833994883865977170147926605188130839527074795814508105348268866328868709) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (376529572315996496784353995256802854378905452201833994883865977170147926605188130839527074795814508105348268866328868709 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (376529572315996496784353995256802854378905452201833994883865977170147926605188130839527074795814508105348268866328868709 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanP6) / (13 : Rat)) = N3.frac (376529572315996496784353995256802854378905452201833994883865977170147926605188130839527074795814508105348268866328868709) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((213744358997440535025262065994047825020782403097846145799400379191734211377101036516067206899348376113916740167896323600091839 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (376529572315996496784353995256802854378905452201833994883865977170147926605188130839527074795814508105348268866328868709 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanH0) - ((q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanP6) / (13 : Rat))) = N3.frac (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((213744358997440535025262065994047825020782403097846145799400379191734211377101036516067206899348376113916740167896323600091839 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (376529572315996496784353995256802854378905452201833994883865977170147926605188130839527074795814508105348268866328868709 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (209950872941049773550802370188724819482151316768995647990140341203710364479423968172220463458228915135743417452367375278865722943027681729103258183347 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanH0) + ((q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanP6) / (13 : Rat))) = N3.frac (209950872941049773550802370188724819482151316768995647990140341203710364479423968172220463458228915135743417452367375278865722943027681729103258183347) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6312456277 : Int) * 274877906944 - (1578114069 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G009082F00AtanUp - q11EdgeS000G009082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((209950872941049773550802370188724819482151316768995647990140341203710364479423968172220463458228915135743417452367375278865722943027681729103258183347 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanH0) + ((q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G009082F00AtanUp - q11EdgeS000G009082F00AtanDown)) = N3.frac (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082F00AtanSeries.lo = N3.frac (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_368e3267613a4f49
  have hBridge52 : q11EdgeS000G009082F00AtanSeries.hi = N3.frac (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d22e6b06a144202b
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanH0) - ((q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanP6) / (13 : Rat))) = q11EdgeS000G009082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanH0) + ((q11EdgeS000G009082F00AtanDown * q11EdgeS000G009082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G009082F00AtanUp - q11EdgeS000G009082F00AtanDown)) = q11EdgeS000G009082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1a7821b048631614 : q11EdgeS000G009082F00AtanShifted.lo = N3.frac (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e60b5a026e973abb : q11EdgeS000G009082F00AtanShifted.hi = N3.frac (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F00AtanShifted_exact : atanS q11EdgeS000G009082F00AtanReduced = q11EdgeS000G009082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082F00AtanReduced q11EdgeS000G009082F00AtanRatio q11EdgeS000G009082F00AtanIndex q11EdgeS000G009082F00AtanSeries q11EdgeS000G009082F00AtanShifted
    q11EdgeS000G009082F00AtanIndex_exact q11EdgeS000G009082F00AtanRatio_exact q11EdgeS000G009082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F00AtanSeries.lo = N3.frac (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_368e3267613a4f49
  have hBridge5 : q11EdgeS000G009082F00AtanSeries.hi = N3.frac (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d22e6b06a144202b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082F00AtanSeries.lo) = N3.frac (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082F00AtanSeries.hi) = N3.frac (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082F00AtanShifted.lo = N3.frac (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a7821b048631614
  have hBridge17 : q11EdgeS000G009082F00AtanShifted.hi = N3.frac (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e60b5a026e973abb
  have hInt18 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082F00AtanSeries.lo) = q11EdgeS000G009082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082F00AtanSeries.hi) = q11EdgeS000G009082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_70f0344e9c6fe745 : q11EdgeS000G009082F00AtanPositive.lo = N3.frac (1091650591316547430357275608483405949016923502879194039614447000763041897399460941446191829355948423161570147576341656367208541909817700984314012826168255282937767001) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_731b5e199a2b5acc : q11EdgeS000G009082F00AtanPositive.hi = N3.frac (1091650591317181817186778029382623628234719498979801544259539993120502823712513138368990736068359638793463595079735321180147091849259663775515643941250382222283856807) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F00AtanPositive_exact : atanP q11EdgeS000G009082F00AtanMagnitude = q11EdgeS000G009082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082F00AtanMagnitude q11EdgeS000G009082F00AtanReduced q11EdgeS000G009082F00AtanShifted q11EdgeS000G009082F00AtanPositive
    q11EdgeS000G009082F00AtanReduced_exact q11EdgeS000G009082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F00AtanMagnitude = N3.frac (173001105485350101209) (993224525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (993224525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993224524999999999 rfl
  have hInt7 : (1 : Int) * 993224525000000000 < (173001105485350101209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172007880960350101208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082F00AtanShifted.lo = N3.frac (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a7821b048631614
  have hBridge24 : q11EdgeS000G009082F00AtanShifted.hi = N3.frac (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e60b5a026e973abb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (209950872974309913574569341500261876931106404261018276655192015642191355993930021996289552429635417616405238212427868267568463245266225099628664841907 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1091650591316547430357275608483405949016923502879194039614447000763041897399460941446191829355948423161570147576341656367208541909817700984314012826168255282937767001 : Int) * 100000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082F00AtanShifted.hi) = N3.frac (1091650591316547430357275608483405949016923502879194039614447000763041897399460941446191829355948423161570147576341656367208541909817700984314012826168255282937767001) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (209950872941049773550802370147306566527391702122716708511892027222030764737222228734995205969512643209172723060019397051326127051439372153807082625357 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1091650591317181817186778029382623628234719498979801544259539993120502823712513138368990736068359638793463595079735321180147091849259663775515643941250382222283856807 : Int) * 200000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082F00AtanShifted.lo) = N3.frac (1091650591317181817186778029382623628234719498979801544259539993120502823712513138368990736068359638793463595079735321180147091849259663775515643941250382222283856807) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082F00AtanPositive.lo = N3.frac (1091650591316547430357275608483405949016923502879194039614447000763041897399460941446191829355948423161570147576341656367208541909817700984314012826168255282937767001) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_70f0344e9c6fe745
  have hBridge46 : q11EdgeS000G009082F00AtanPositive.hi = N3.frac (1091650591317181817186778029382623628234719498979801544259539993120502823712513138368990736068359638793463595079735321180147091849259663775515643941250382222283856807) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_731b5e199a2b5acc
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1091650591316547430357275608483405949016923502879194039614447000763041897399460941446191829355948423161570147576341656367208541909817700984314012826168255282937767001 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1091650591316547430357275608483405949016923502879194039614447000763041897399460941446191829355948423161570147576341656367208541909817700984314012826168255282937767001 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082F00AtanShifted.hi) = q11EdgeS000G009082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1091650591317181817186778029382623628234719498979801544259539993120502823712513138368990736068359638793463595079735321180147091849259663775515643941250382222283856807 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1091650591317181817186778029382623628234719498979801544259539993120502823712513138368990736068359638793463595079735321180147091849259663775515643941250382222283856807 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082F00AtanShifted.lo) = q11EdgeS000G009082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082F00AtanValue_exact : atanI q11EdgeS000G009082F00AtanArgument = q11EdgeS000G009082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082F00AtanArgument q11EdgeS000G009082F00AtanMagnitude q11EdgeS000G009082F00AtanPositive q11EdgeS000G009082F00AtanValue
    q11EdgeS000G009082F00AtanMagnitude_exact q11EdgeS000G009082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F00AtanArgument = N3.frac (173001105485350101209) (993224525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (993224525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993224524999999999 rfl
  have hInt7 : (0 : Int) * 993224525000000000 ≤ (173001105485350101209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173001105485350101209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082F00AtanPositive.lo = N3.frac (1091650591316547430357275608483405949016923502879194039614447000763041897399460941446191829355948423161570147576341656367208541909817700984314012826168255282937767001) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_70f0344e9c6fe745
  have hBridge10 : q11EdgeS000G009082F00AtanPositive.hi = N3.frac (1091650591317181817186778029382623628234719498979801544259539993120502823712513138368990736068359638793463595079735321180147091849259663775515643941250382222283856807) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_731b5e199a2b5acc
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1720796439254 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1091650591316547430357275608483405949016923502879194039614447000763041897399460941446191829355948423161570147576341656367208541909817700984314012826168255282937767001 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 615445995886322840482189684567575846740466775923178107147961946171492922505482344225718266691200654266722630096398681703614841901806655559334050200815634576127819776 rfl
  have hInt13 : (1091650591316547430357275608483405949016923502879194039614447000763041897399460941446191829355948423161570147576341656367208541909817700984314012826168255282937767001 : Int) * 1099511627776 < ((1720796439254 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 82069695824906673717135946464334749700235621578526384372130936994801075387059036519912628212048333039301199826040610599586815164034320688790160999184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS000G009082F00AtanPositive.lo) = N3.frac (1720796439254) 1099511627776 := root129_rdn_cert (1720796439254 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1720796439256 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1091650591317181817186778029382623628234719498979801544259539993120502823712513138368990736068359638793463595079735321180147091849259663775515643941250382222283856807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 615445999720955909314376175251547349974070473229150813470459811786010118052465088756515773090052552405470482774158979177311918470495517681449214005495658191867871231 rfl
  have hInt17 : (1091650591317181817186778029382623628234719498979801544259539993120502823712513138368990736068359638793463595079735321180147091849259663775515643941250382222283856807 : Int) * 1099511627776 ≤ (1720796439256 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 82069691990273604884949455780363246466631924272553678049633071380283879840076291989115121813196434900553347148280313125889738595345458566674997194504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS000G009082F00AtanPositive.hi) = N3.frac (1720796439256) 1099511627776 := root129_rup_cert (1720796439256 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082F00AtanValue.lo = N3.frac (860398219627) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G009082F00AtanValue.hi = N3.frac (215099554907) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720796439254 : Int) * 549755813888 = (860398219627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082F00AtanPositive.lo) = q11EdgeS000G009082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720796439256 : Int) * 137438953472 = (215099554907 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082F00AtanPositive.hi) = q11EdgeS000G009082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082F00 : EV := ⟨⟨((60610254575 : Rat) / 274877906944), ((3788140911 : Rat) / 17179869184)⟩, ⟨((1173052440867 : Rat) / 1099511627776), ((293263110217 : Rat) / 274877906944)⟩, ⟨((860398219627 : Rat) / 549755813888), ((215099554907 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G009082F00AtU_exact : edge q11EdgeS000G009082F00U q11EdgeS000G009082Y = q11EdgeS000G009082F00 := by
  refine q11Edge082_exact q11EdgeS000G009082F00U q11EdgeS000G009082Y q11EdgeS000G009082F00LogArgument q11EdgeS000G009082F00AtanArgument q11EdgeS000G009082F00LogValue q11EdgeS000G009082F00AtanValue q11EdgeS000G009082F00
    q11EdgeS000G009082F00LogArgument_exact q11EdgeS000G009082F00AtanArgument_exact q11EdgeS000G009082F00LogValue_exact q11EdgeS000G009082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F00U = N3.frac (3633023215192352125389) (1250066367045031805000) := rfl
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
  have hInt18 : (0 : Int) * 1250066367045031805000 ≤ (3633023215192352125389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633023215192352125389 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082F00LogValue.lo = N3.frac (1173052440867) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G009082F00LogValue.hi = N3.frac (293263110217) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1173052440867 : Int) * (1099511627776 : Int) = (1173052440867 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F00LogValue.lo) = N3.frac (1173052440867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (293263110217 : Int) * (274877906944 : Int) = (293263110217 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F00LogValue.hi) = N3.frac (293263110217) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082F00AtanValue.lo = N3.frac (860398219627) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G009082F00AtanValue.hi = N3.frac (215099554907) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1173052440867 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73540813091 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F00LogValue.lo) - (1 : Rat)) = N3.frac (73540813091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3633023215192352125389 : Int) * (73540813091 : Int) * (1374462506057713603009241415680000 : Int) = (267175481223724639265889044667399 : Int) * 1250066367045031805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F00LogValue.lo) - (1 : Rat))) = N3.frac (267175481223724639265889044667399) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147597665715177504701939712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (860398219627 : Int) * (2147597665715177504701939712 : Int) = (56081065228116649361484375 : Int) * 250013273409006361 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082F00AtanValue.lo) = N3.frac (56081065228116649361484375) (2147597665715177504701939712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147597665715177504701939712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((267175481223724639265889044667399 : Int) * 2147597665715177504701939712 + (56081065228116649361484375 : Int) * 1374462506057713603009241415680000) * (1374462506057713603009241415680000 : Int) = (303067362969719294857239044667399 : Int) * 1374462506057713603009241415680000 * 2147597665715177504701939712 := rfl
  have hBridge57 : ((q11EdgeS000G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F00AtanValue.lo)) = N3.frac (303067362969719294857239044667399) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((293263110217 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (18385203273 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F00LogValue.hi) - (1 : Rat)) = N3.frac (18385203273) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343615626514428400752310353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3633023215192352125389 : Int) * (18385203273 : Int) * (343615626514428400752310353920000 : Int) = (66793870306839415620270349198197 : Int) * 1250066367045031805000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F00LogValue.hi) - (1 : Rat))) = N3.frac (66793870306839415620270349198197) (343615626514428400752310353920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536899416428794376175484928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (215099554907 : Int) * (536899416428794376175484928 : Int) = (14020266307045457430234375 : Int) * 250013273409006361 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082F00AtanValue.hi) = N3.frac (14020266307045457430234375) (536899416428794376175484928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343615626514428400752310353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536899416428794376175484928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343615626514428400752310353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((66793870306839415620270349198197 : Int) * 536899416428794376175484928 + (14020266307045457430234375 : Int) * 343615626514428400752310353920000) * (343615626514428400752310353920000 : Int) = (75766840743348508375620349198197 : Int) * 343615626514428400752310353920000 * 536899416428794376175484928 := rfl
  have hBridge77 : ((q11EdgeS000G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F00AtanValue.hi)) = N3.frac (75766840743348508375620349198197) (343615626514428400752310353920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374462506057713603009241415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (242441018300 : Int) * 1374462506057713603009241415680000 ≤ (303067362969719294857239044667399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 813882802955374411402260066074624 rfl
  have hInt80 : (303067362969719294857239044667399 : Int) * 1099511627776 < ((242441018300 : Int)+1) * 1374462506057713603009241415680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560579703102339191606981349605375 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F00AtanValue.lo))) = N3.frac (242441018300) 1099511627776 := root129_rdn_cert (242441018300 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343615626514428400752310353920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((242441018304 : Int)-1) * 343615626514428400752310353920000 < (75766840743348508375620349198197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182728288566006296443992116559871 rfl
  have hInt84 : (75766840743348508375620349198197 : Int) * 1099511627776 ≤ (242441018304 : Int) * 343615626514428400752310353920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160887337948422104308318237360128 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F00AtanValue.hi))) = N3.frac (242441018304) 1099511627776 := root129_rup_cert (242441018304 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082F00.g.lo = N3.frac (60610254575) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (242441018300 : Int) * 274877906944 = (60610254575 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F00AtanValue.lo))) = q11EdgeS000G009082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082F00.g.hi = N3.frac (3788140911) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (242441018304 : Int) * 17179869184 = (3788140911 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F00AtanValue.hi))) = q11EdgeS000G009082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082F00.l.lo = N3.frac (1173052440867) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1173052440867 : Int) * 1099511627776 = (1173052440867 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F00LogValue.lo) = q11EdgeS000G009082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082F00.l.hi = N3.frac (293263110217) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (293263110217 : Int) * 274877906944 = (293263110217 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F00LogValue.hi) = q11EdgeS000G009082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082F00.a.lo = N3.frac (860398219627) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (860398219627 : Int) * 549755813888 = (860398219627 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G009082F00AtanValue.lo = q11EdgeS000G009082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082F00.a.hi = N3.frac (215099554907) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (215099554907 : Int) * 137438953472 = (215099554907 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G009082F00AtanValue.hi = q11EdgeS000G009082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082F00_exact : edge (q11EdgeS000G009082X + frequencyEdge 0) q11EdgeS000G009082Y = q11EdgeS000G009082F00 := by
  rw [q11EdgeS000G009082F00U_exact]
  exact q11EdgeS000G009082F00AtU_exact

end Li2Lean.P0.Q11Data
end
