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
def q11EdgeS000G009082F01U : Rat := ((4883089582237383930389 : Rat) / 1250066367045031805000)
def q11EdgeS000G009082F01LogArgument : Rat := ((23844998912431332829640454345202929597691321 : Rat) / 1562665922017164178753632733461558025000000)
def q11EdgeS000G009082F01AtanArgument : Rat := ((257004714854599154231 : Rat) / 1097774475000000000)
theorem q11EdgeS000G009082F01U_exact : q11EdgeS000G009082X + frequencyEdge 1 = q11EdgeS000G009082F01U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007990031669836222889 : Int) * 2 + (3 : Int) * 1250066367045031805000) * (1250066367045031805000 : Int) = (4883089582237383930389 : Int) * 1250066367045031805000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G009082X + frequencyEdge 1) = N3.frac (4883089582237383930389) (1250066367045031805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082F01U = N3.frac (4883089582237383930389) (1250066367045031805000) := rfl
  have hInt9 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4883089582237383930389 : Int) * 1250066367045031805000 = (4883089582237383930389 : Int) * 1250066367045031805000 := rfl
  have hBridge12 : (q11EdgeS000G009082X + frequencyEdge 1) = q11EdgeS000G009082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G009082F01LogArgument_exact : q11EdgeS000G009082F01U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082F01LogArgument := by
  have hBridge1 : q11EdgeS000G009082F01U = N3.frac (4883089582237383930389) (1250066367045031805000) := rfl
  have hInt2 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4883089582237383930389 : Int) * (4883089582237383930389 : Int) * (1562665922017164178753632733461558025000000 : Int) = (23844563868155268718889829345202929597691321 : Int) * 1250066367045031805000 * 1250066367045031805000 := rfl
  have hBridge6 : (q11EdgeS000G009082F01U * q11EdgeS000G009082F01U) = N3.frac (23844563868155268718889829345202929597691321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F01U ^ 2) = (q11EdgeS000G009082F01U * q11EdgeS000G009082F01U) := pow_two q11EdgeS000G009082F01U
  have hBridge8 : (q11EdgeS000G009082F01U ^ 2) = N3.frac (23844563868155268718889829345202929597691321) (1562665922017164178753632733461558025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((23844563868155268718889829345202929597691321 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 1562665922017164178753632733461558025000000) * (1562665922017164178753632733461558025000000 : Int) = (23844998912431332829640454345202929597691321 : Int) * 1562665922017164178753632733461558025000000 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082F01U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (23844998912431332829640454345202929597691321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082F01LogArgument = N3.frac (23844998912431332829640454345202929597691321) (1562665922017164178753632733461558025000000) := rfl
  have hInt23 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23844998912431332829640454345202929597691321 : Int) * 1562665922017164178753632733461558025000000 = (23844998912431332829640454345202929597691321 : Int) * 1562665922017164178753632733461558025000000 := rfl
  have hBridge26 : ((q11EdgeS000G009082F01U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082F01AtanArgument_exact : q11EdgeS000G009082F01U / q11EdgeS000G009082Y = q11EdgeS000G009082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G009082F01U = N3.frac (4883089582237383930389) (1250066367045031805000) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1097774475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4883089582237383930389 : Int) * 250013273409006361 * (1097774475000000000 : Int) = (257004714854599154231 : Int) * 1250066367045031805000 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082F01U / q11EdgeS000G009082Y) = N3.frac (257004714854599154231) (1097774475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082F01AtanArgument = N3.frac (257004714854599154231) (1097774475000000000) := rfl
  have hInt10 : (1097774475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1097774475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (257004714854599154231 : Int) * 1097774475000000000 = (257004714854599154231 : Int) * 1097774475000000000 := rfl
  have hBridge13 : (q11EdgeS000G009082F01U / q11EdgeS000G009082Y) = q11EdgeS000G009082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082F01LogK : Int := 4
def q11EdgeS000G009082F01LogDown : Rat := ((1048602791515 : Rat) / 1099511627776)
def q11EdgeS000G009082F01LogUp : Rat := ((262150697879 : Rat) / 274877906944)
def q11EdgeS000G009082F01LogY : Rat := ((-50908836261 : Rat) / 2148114419291)
theorem q11EdgeS000G009082F01LogK_exact : logRed q11EdgeS000G009082F01LogArgument = q11EdgeS000G009082F01LogK := by
  have hBridge1 : q11EdgeS000G009082F01LogArgument = N3.frac (23844998912431332829640454345202929597691321) (1562665922017164178753632733461558025000000) := rfl
  have hInt2 : (1562665922017164178753632733461558025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-170206337815954288700430676910548498756919 : Int) * 23844998912431332829640454345202929597691321 + (2597208963814449325849539809832361543656111 : Int) * 1562665922017164178753632733461558025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082F01LogArgument.num = (23844998912431332829640454345202929597691321 : Int) ∧ q11EdgeS000G009082F01LogArgument.den = (1562665922017164178753632733461558025000000 : Nat) := N3.canonical hInt2 (-170206337815954288700430676910548498756919) (2597208963814449325849539809832361543656111) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23844998912431332829640454345202929597691321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23844998912431332829640454345202929597691321 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23844998912431332829640454345202929597691321 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562665922017164178753632733461558025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562665922017164178753632733461558025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562665922017164178753632733461558025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25002654752274626860058123735384928400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23844998912431332829640454345202929597691321 : Int) * 1 * (25002654752274626860058123735384928400000000 : Int) = (23844998912431332829640454345202929597691321 : Int) * 1562665922017164178753632733461558025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G009082F01LogArgument / pow2z (4 : Int)) = N3.frac (23844998912431332829640454345202929597691321) (25002654752274626860058123735384928400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25002654752274626860058123735384928400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002654752274626860058123735384928399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23844998912431332829640454345202929597691321 : Int) * 3 ≤ (4 : Int) * 25002654752274626860058123735384928400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28475622271804508951311131905930924806926037 rfl
  have hBridge42 : (q11EdgeS000G009082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25002654752274626860058123735384928400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002654752274626860058123735384928399999999 rfl
  have hInt45 : (2 : Int) * 25002654752274626860058123735384928400000000 ≤ (23844998912431332829640454345202929597691321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21529687232744744768805115564838931993073963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G009082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G009082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23844998912431332829640454345202929597691321 : Int) - (Nat.log2 1562665922017164178753632733461558025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G009082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G009082F01LogDown_exact : rdn (q11EdgeS000G009082F01LogArgument / pow2z q11EdgeS000G009082F01LogK) = q11EdgeS000G009082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G009082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G009082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F01LogArgument = N3.frac (23844998912431332829640454345202929597691321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25002654752274626860058123735384928400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23844998912431332829640454345202929597691321 : Int) * 1 * (25002654752274626860058123735384928400000000 : Int) = (23844998912431332829640454345202929597691321 : Int) * 1562665922017164178753632733461558025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F01LogArgument / pow2z q11EdgeS000G009082F01LogK) = N3.frac (23844998912431332829640454345202929597691321) (25002654752274626860058123735384928400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25002654752274626860058123735384928400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048602791515 : Int) * 25002654752274626860058123735384928400000000 ≤ (23844998912431332829640454345202929597691321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3369919981256253836370235703110638297732096 rfl
  have hInt18 : (23844998912431332829640454345202929597691321 : Int) * 1099511627776 < ((1048602791515 : Int)+1) * 25002654752274626860058123735384928400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21632734771018373023687888032274290102267903 rfl
  have hBridge19 : (rdn (q11EdgeS000G009082F01LogArgument / pow2z q11EdgeS000G009082F01LogK)) = N3.frac (1048602791515) 1099511627776 := root129_rdn_cert (1048602791515 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082F01LogDown = N3.frac (1048602791515) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048602791515 : Int) * 1099511627776 = (1048602791515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G009082F01LogArgument / pow2z q11EdgeS000G009082F01LogK)) = q11EdgeS000G009082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082F01LogUp_exact : rup (q11EdgeS000G009082F01LogArgument / pow2z q11EdgeS000G009082F01LogK) = q11EdgeS000G009082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G009082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G009082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F01LogArgument = N3.frac (23844998912431332829640454345202929597691321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25002654752274626860058123735384928400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23844998912431332829640454345202929597691321 : Int) * 1 * (25002654752274626860058123735384928400000000 : Int) = (23844998912431332829640454345202929597691321 : Int) * 1562665922017164178753632733461558025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F01LogArgument / pow2z q11EdgeS000G009082F01LogK) = N3.frac (23844998912431332829640454345202929597691321) (25002654752274626860058123735384928400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25002654752274626860058123735384928400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048602791516 : Int)-1) * 25002654752274626860058123735384928400000000 < (23844998912431332829640454345202929597691321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3369919981256253836370235703110638297732095 rfl
  have hInt18 : (23844998912431332829640454345202929597691321 : Int) * 1099511627776 ≤ (1048602791516 : Int) * 25002654752274626860058123735384928400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21632734771018373023687888032274290102267904 rfl
  have hBridge19 : (rup (q11EdgeS000G009082F01LogArgument / pow2z q11EdgeS000G009082F01LogK)) = N3.frac (1048602791516) 1099511627776 := root129_rup_cert (1048602791516 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082F01LogUp = N3.frac (262150697879) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048602791516 : Int) * 274877906944 = (262150697879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G009082F01LogArgument / pow2z q11EdgeS000G009082F01LogK)) = q11EdgeS000G009082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082F01LogY_exact : logCoordinate q11EdgeS000G009082F01LogDown = q11EdgeS000G009082F01LogY := by
  have hBridge1 : q11EdgeS000G009082F01LogDown = N3.frac (1048602791515) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048602791515 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-50908836261 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082F01LogDown - (1 : Rat)) = N3.frac (-50908836261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048602791515 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2148114419291 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082F01LogDown + (1 : Rat)) = N3.frac (2148114419291) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50908836261 : Int) * 1099511627776 * (2148114419291 : Int) = (-50908836261 : Int) * 1099511627776 * (2148114419291 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082F01LogDown - (1 : Rat)) / (q11EdgeS000G009082F01LogDown + (1 : Rat))) = N3.frac (-50908836261) (2148114419291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082F01LogDown = ((q11EdgeS000G009082F01LogDown - (1 : Rat)) / (q11EdgeS000G009082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082F01LogDown = N3.frac (-50908836261) (2148114419291) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082F01LogY = N3.frac (-50908836261) (2148114419291) := rfl
  have hInt23 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50908836261 : Int) * 2148114419291 = (-50908836261 : Int) * 2148114419291 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082F01LogDown = q11EdgeS000G009082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082F01LogH0 : Rat := ((805593884853611050279660875418577423358865266061226607616851844443697333493587255355758554098408062909740446097893662765075372 : Rat) / 805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385)
def q11EdgeS000G009082F01LogH1 : Rat := ((174608909932726491898630749169886237840141415374270520661684444492992287688089909809555551556885703041 : Rat) / 523650191754856078385734087466257138238149522433378199005861357750316889187991729562391786472017854755)
def q11EdgeS000G009082F01LogH2 : Rat := ((7568493814093644189626942264869915109569987766969898098705345003709549391712 : Rat) / 37827286740042404311246477961651334359613622976683753133898498701340376787785)
def q11EdgeS000G009082F01LogH3 : Rat := ((234321474450104126102684823507301280480290153485511 : Rat) / 1639533770418162059430643955073736979468042703017597)
def q11EdgeS000G009082F01LogH4 : Rat := ((50781676528510055458510580 : Rat) / 456825160278225105141325419)
def q11EdgeS000G009082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082F01LogP1 : Rat := ((2591709609449308460121 : Rat) / 4614395558365910152942681)
def q11EdgeS000G009082F01LogP2 : Rat := ((6716958699711886988203056097714304247334641 : Rat) / 21292646369067039732865505910048532200883671467761)
def q11EdgeS000G009082F01LogP3 : Rat := ((17408406408317429408911832520640896882696895067430186466290351561 : Rat) / 98252692831278972237003838861432037297697722017360397750385710912572407241)
def q11EdgeS000G009082F01LogP4 : Rat := ((45117534173635203597737639151826997993369100107104408293681436266472661984152638598881 : Rat) / 453376789398143790810159383087668517955107811630630475329750093290317652976616216071334880062353121)
def q11EdgeS000G009082F01LogP5 : Rat := ((116931546872467921428940637616060458371707764023460251478900050219343149863149834355867542901411249103724601 : Rat) / 2092059843264991372109017146811591143703039603538516676805617767788442856176481805532302709184161544558695954054843494457401)
def q11EdgeS000G009082F01LogP6 : Rat := ((303052613677147342776477556548337678498491518728935873673822689814090193655575099659961820425938341584892678953932650880975136721 : Rat) / 9653591648597658341582508048349224392826981641393943050490687708696637110550756899819505143161622205314650677621703707665557654682250677633549232081)
theorem q11EdgeS000G009082F01LogH6_exact : hsum (q11EdgeS000G009082F01LogY ^ 2) 6 0 = q11EdgeS000G009082F01LogH6 := by
  have hBridge1 : q11EdgeS000G009082F01LogY = N3.frac (-50908836261) (2148114419291) := rfl
  have hInt2 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50908836261 : Int) * (-50908836261 : Int) * (4614395558365910152942681 : Int) = (2591709609449308460121 : Int) * 2148114419291 * 2148114419291 := rfl
  have hBridge6 : (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) = N3.frac (2591709609449308460121) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F01LogY ^ 2) = (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) := pow_two q11EdgeS000G009082F01LogY
  have hBridge8 : (q11EdgeS000G009082F01LogY ^ 2) = N3.frac (2591709609449308460121) (4614395558365910152942681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082F01LogH5_exact : hsum (q11EdgeS000G009082F01LogY ^ 2) 5 1 = q11EdgeS000G009082F01LogH5 := by
  have hBridge1 : q11EdgeS000G009082F01LogY = N3.frac (-50908836261) (2148114419291) := rfl
  have hInt2 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50908836261 : Int) * (-50908836261 : Int) * (4614395558365910152942681 : Int) = (2591709609449308460121 : Int) * 2148114419291 * 2148114419291 := rfl
  have hBridge6 : (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) = N3.frac (2591709609449308460121) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F01LogY ^ 2) = (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) := pow_two q11EdgeS000G009082F01LogY
  have hBridge8 : (q11EdgeS000G009082F01LogY ^ 2) = N3.frac (2591709609449308460121) (4614395558365910152942681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2591709609449308460121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4614395558365910152942681 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH6)) = q11EdgeS000G009082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F01LogY ^ 2) 5 0 q11EdgeS000G009082F01LogH6 q11EdgeS000G009082F01LogH5 q11EdgeS000G009082F01LogH6_exact hBridge32
theorem q11EdgeS000G009082F01LogH4_exact : hsum (q11EdgeS000G009082F01LogY ^ 2) 4 2 = q11EdgeS000G009082F01LogH4 := by
  have hBridge1 : q11EdgeS000G009082F01LogY = N3.frac (-50908836261) (2148114419291) := rfl
  have hInt2 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50908836261 : Int) * (-50908836261 : Int) * (4614395558365910152942681 : Int) = (2591709609449308460121 : Int) * 2148114419291 * 2148114419291 := rfl
  have hBridge6 : (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) = N3.frac (2591709609449308460121) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F01LogY ^ 2) = (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) := pow_two q11EdgeS000G009082F01LogY
  have hBridge8 : (q11EdgeS000G009082F01LogY ^ 2) = N3.frac (2591709609449308460121) (4614395558365910152942681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F01LogH4 = N3.frac (50781676528510055458510580) (456825160278225105141325419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50758351142025011682369491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2591709609449308460121 : Int) * (1 : Int) * (50758351142025011682369491 : Int) = (2591709609449308460121 : Int) * 4614395558365910152942681 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH5) = N3.frac (2591709609449308460121) (50758351142025011682369491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50758351142025011682369491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456825160278225105141325419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50758351142025011682369491 + (2591709609449308460121 : Int) * 9) * (456825160278225105141325419 : Int) = (50781676528510055458510580 : Int) * 9 * 50758351142025011682369491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH5)) = N3.frac (50781676528510055458510580) (456825160278225105141325419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456825160278225105141325419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456825160278225105141325419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50781676528510055458510580 : Int) * 456825160278225105141325419 = (50781676528510055458510580 : Int) * 456825160278225105141325419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH5)) = q11EdgeS000G009082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F01LogY ^ 2) 4 1 q11EdgeS000G009082F01LogH5 q11EdgeS000G009082F01LogH4 q11EdgeS000G009082F01LogH5_exact hBridge32
theorem q11EdgeS000G009082F01LogH3_exact : hsum (q11EdgeS000G009082F01LogY ^ 2) 3 3 = q11EdgeS000G009082F01LogH3 := by
  have hBridge1 : q11EdgeS000G009082F01LogY = N3.frac (-50908836261) (2148114419291) := rfl
  have hInt2 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50908836261 : Int) * (-50908836261 : Int) * (4614395558365910152942681 : Int) = (2591709609449308460121 : Int) * 2148114419291 * 2148114419291 := rfl
  have hBridge6 : (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) = N3.frac (2591709609449308460121) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F01LogY ^ 2) = (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) := pow_two q11EdgeS000G009082F01LogY
  have hBridge8 : (q11EdgeS000G009082F01LogY ^ 2) = N3.frac (2591709609449308460121) (4614395558365910152942681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F01LogH3 = N3.frac (234321474450104126102684823507301280480290153485511) (1639533770418162059430643955073736979468042703017597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F01LogH4 = N3.frac (50781676528510055458510580) (456825160278225105141325419) := rfl
  have hInt19 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456825160278225105141325419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234219110059737437061520565010533854209720386145371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2591709609449308460121 : Int) * (50781676528510055458510580 : Int) * (234219110059737437061520565010533854209720386145371 : Int) = (14623484338098434452036928109632324367109620020 : Int) * 4614395558365910152942681 * 456825160278225105141325419 := rfl
  have hBridge23 : ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH4) = N3.frac (14623484338098434452036928109632324367109620020) (234219110059737437061520565010533854209720386145371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234219110059737437061520565010533854209720386145371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1639533770418162059430643955073736979468042703017597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234219110059737437061520565010533854209720386145371 + (14623484338098434452036928109632324367109620020 : Int) * 7) * (1639533770418162059430643955073736979468042703017597 : Int) = (234321474450104126102684823507301280480290153485511 : Int) * 7 * 234219110059737437061520565010533854209720386145371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH4)) = N3.frac (234321474450104126102684823507301280480290153485511) (1639533770418162059430643955073736979468042703017597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1639533770418162059430643955073736979468042703017597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1639533770418162059430643955073736979468042703017597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234321474450104126102684823507301280480290153485511 : Int) * 1639533770418162059430643955073736979468042703017597 = (234321474450104126102684823507301280480290153485511 : Int) * 1639533770418162059430643955073736979468042703017597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH4)) = q11EdgeS000G009082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F01LogY ^ 2) 3 2 q11EdgeS000G009082F01LogH4 q11EdgeS000G009082F01LogH3 q11EdgeS000G009082F01LogH4_exact hBridge32
theorem q11EdgeS000G009082F01LogH2_exact : hsum (q11EdgeS000G009082F01LogY ^ 2) 2 4 = q11EdgeS000G009082F01LogH2 := by
  have hBridge1 : q11EdgeS000G009082F01LogY = N3.frac (-50908836261) (2148114419291) := rfl
  have hInt2 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50908836261 : Int) * (-50908836261 : Int) * (4614395558365910152942681 : Int) = (2591709609449308460121 : Int) * 2148114419291 * 2148114419291 := rfl
  have hBridge6 : (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) = N3.frac (2591709609449308460121) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F01LogY ^ 2) = (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) := pow_two q11EdgeS000G009082F01LogY
  have hBridge8 : (q11EdgeS000G009082F01LogY ^ 2) = N3.frac (2591709609449308460121) (4614395558365910152942681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F01LogH2 = N3.frac (7568493814093644189626942264869915109569987766969898098705345003709549391712) (37827286740042404311246477961651334359613622976683753133898498701340376787785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F01LogH3 = N3.frac (234321474450104126102684823507301280480290153485511) (1639533770418162059430643955073736979468042703017597) := rfl
  have hInt19 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1639533770418162059430643955073736979468042703017597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7565457348008480862249295592330266871922724595336750626779699740268075357557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2591709609449308460121 : Int) * (234321474450104126102684823507301280480290153485511 : Int) * (7565457348008480862249295592330266871922724595336750626779699740268075357557 : Int) = (607293217032665475529334507929647529452634326629494385129052688294806831 : Int) * 4614395558365910152942681 * 1639533770418162059430643955073736979468042703017597 := rfl
  have hBridge23 : ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH3) = N3.frac (607293217032665475529334507929647529452634326629494385129052688294806831) (7565457348008480862249295592330266871922724595336750626779699740268075357557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7565457348008480862249295592330266871922724595336750626779699740268075357557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37827286740042404311246477961651334359613622976683753133898498701340376787785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7565457348008480862249295592330266871922724595336750626779699740268075357557 + (607293217032665475529334507929647529452634326629494385129052688294806831 : Int) * 5) * (37827286740042404311246477961651334359613622976683753133898498701340376787785 : Int) = (7568493814093644189626942264869915109569987766969898098705345003709549391712 : Int) * 5 * 7565457348008480862249295592330266871922724595336750626779699740268075357557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH3)) = N3.frac (7568493814093644189626942264869915109569987766969898098705345003709549391712) (37827286740042404311246477961651334359613622976683753133898498701340376787785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37827286740042404311246477961651334359613622976683753133898498701340376787785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37827286740042404311246477961651334359613622976683753133898498701340376787785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7568493814093644189626942264869915109569987766969898098705345003709549391712 : Int) * 37827286740042404311246477961651334359613622976683753133898498701340376787785 = (7568493814093644189626942264869915109569987766969898098705345003709549391712 : Int) * 37827286740042404311246477961651334359613622976683753133898498701340376787785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH3)) = q11EdgeS000G009082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F01LogY ^ 2) 2 3 q11EdgeS000G009082F01LogH3 q11EdgeS000G009082F01LogH2 q11EdgeS000G009082F01LogH3_exact hBridge32
theorem q11EdgeS000G009082F01LogH1_exact : hsum (q11EdgeS000G009082F01LogY ^ 2) 1 5 = q11EdgeS000G009082F01LogH1 := by
  have hBridge1 : q11EdgeS000G009082F01LogY = N3.frac (-50908836261) (2148114419291) := rfl
  have hInt2 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50908836261 : Int) * (-50908836261 : Int) * (4614395558365910152942681 : Int) = (2591709609449308460121 : Int) * 2148114419291 * 2148114419291 := rfl
  have hBridge6 : (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) = N3.frac (2591709609449308460121) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F01LogY ^ 2) = (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) := pow_two q11EdgeS000G009082F01LogY
  have hBridge8 : (q11EdgeS000G009082F01LogY ^ 2) = N3.frac (2591709609449308460121) (4614395558365910152942681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F01LogH1 = N3.frac (174608909932726491898630749169886237840141415374270520661684444492992287688089909809555551556885703041) (523650191754856078385734087466257138238149522433378199005861357750316889187991729562391786472017854755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F01LogH2 = N3.frac (7568493814093644189626942264869915109569987766969898098705345003709549391712) (37827286740042404311246477961651334359613622976683753133898498701340376787785) := rfl
  have hInt19 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37827286740042404311246477961651334359613622976683753133898498701340376787785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174550063918285359461911362488752379412716507477792733001953785916772296395997243187463928824005951585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2591709609449308460121 : Int) * (7568493814093644189626942264869915109569987766969898098705345003709549391712 : Int) * (174550063918285359461911362488752379412716507477792733001953785916772296395997243187463928824005951585 : Int) = (19615338147044145573128893711286142474969298825929219910219525406663764030888874030540910959917152 : Int) * 4614395558365910152942681 * 37827286740042404311246477961651334359613622976683753133898498701340376787785 := rfl
  have hBridge23 : ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH2) = N3.frac (19615338147044145573128893711286142474969298825929219910219525406663764030888874030540910959917152) (174550063918285359461911362488752379412716507477792733001953785916772296395997243187463928824005951585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174550063918285359461911362488752379412716507477792733001953785916772296395997243187463928824005951585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (523650191754856078385734087466257138238149522433378199005861357750316889187991729562391786472017854755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 174550063918285359461911362488752379412716507477792733001953785916772296395997243187463928824005951585 + (19615338147044145573128893711286142474969298825929219910219525406663764030888874030540910959917152 : Int) * 3) * (523650191754856078385734087466257138238149522433378199005861357750316889187991729562391786472017854755 : Int) = (174608909932726491898630749169886237840141415374270520661684444492992287688089909809555551556885703041 : Int) * 3 * 174550063918285359461911362488752379412716507477792733001953785916772296395997243187463928824005951585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH2)) = N3.frac (174608909932726491898630749169886237840141415374270520661684444492992287688089909809555551556885703041) (523650191754856078385734087466257138238149522433378199005861357750316889187991729562391786472017854755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (523650191754856078385734087466257138238149522433378199005861357750316889187991729562391786472017854755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (523650191754856078385734087466257138238149522433378199005861357750316889187991729562391786472017854755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174608909932726491898630749169886237840141415374270520661684444492992287688089909809555551556885703041 : Int) * 523650191754856078385734087466257138238149522433378199005861357750316889187991729562391786472017854755 = (174608909932726491898630749169886237840141415374270520661684444492992287688089909809555551556885703041 : Int) * 523650191754856078385734087466257138238149522433378199005861357750316889187991729562391786472017854755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH2)) = q11EdgeS000G009082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F01LogY ^ 2) 1 4 q11EdgeS000G009082F01LogH2 q11EdgeS000G009082F01LogH1 q11EdgeS000G009082F01LogH2_exact hBridge32
theorem q11EdgeS000G009082F01LogH0_exact : hsum (q11EdgeS000G009082F01LogY ^ 2) 0 6 = q11EdgeS000G009082F01LogH0 := by
  have hBridge1 : q11EdgeS000G009082F01LogY = N3.frac (-50908836261) (2148114419291) := rfl
  have hInt2 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50908836261 : Int) * (-50908836261 : Int) * (4614395558365910152942681 : Int) = (2591709609449308460121 : Int) * 2148114419291 * 2148114419291 := rfl
  have hBridge6 : (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) = N3.frac (2591709609449308460121) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F01LogY ^ 2) = (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) := pow_two q11EdgeS000G009082F01LogY
  have hBridge8 : (q11EdgeS000G009082F01LogY ^ 2) = N3.frac (2591709609449308460121) (4614395558365910152942681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F01LogH0 = N3.frac (805593884853611050279660875418577423358865266061226607616851844443697333493587255355758554098408062909740446097893662765075372) (805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F01LogH1 = N3.frac (174608909932726491898630749169886237840141415374270520661684444492992287688089909809555551556885703041) (523650191754856078385734087466257138238149522433378199005861357750316889187991729562391786472017854755) := rfl
  have hInt19 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (523650191754856078385734087466257138238149522433378199005861357750316889187991729562391786472017854755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2591709609449308460121 : Int) * (174608909932726491898630749169886237840141415374270520661684444492992287688089909809555551556885703041 : Int) * (805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385 : Int) = (150845196589372017689273896114833033195018698897687046689003845146833865641760225822011062505868254642503786778917398975987 : Int) * 4614395558365910152942681 * 523650191754856078385734087466257138238149522433378199005861357750316889187991729562391786472017854755 := rfl
  have hBridge23 : ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH1) = N3.frac (150845196589372017689273896114833033195018698897687046689003845146833865641760225822011062505868254642503786778917398975987) (805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385 + (150845196589372017689273896114833033195018698897687046689003845146833865641760225822011062505868254642503786778917398975987 : Int) * 1) * (805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385 : Int) = (805593884853611050279660875418577423358865266061226607616851844443697333493587255355758554098408062909740446097893662765075372 : Int) * 1 * 805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH1)) = N3.frac (805593884853611050279660875418577423358865266061226607616851844443697333493587255355758554098408062909740446097893662765075372) (805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (805593884853611050279660875418577423358865266061226607616851844443697333493587255355758554098408062909740446097893662765075372 : Int) * 805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385 = (805593884853611050279660875418577423358865266061226607616851844443697333493587255355758554098408062909740446097893662765075372 : Int) * 805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082F01LogY ^ 2) * q11EdgeS000G009082F01LogH1)) = q11EdgeS000G009082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F01LogY ^ 2) 0 5 q11EdgeS000G009082F01LogH1 q11EdgeS000G009082F01LogH0 q11EdgeS000G009082F01LogH1_exact hBridge32
theorem q11EdgeS000G009082F01LogP0_exact : (q11EdgeS000G009082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082F01LogP0 := by
  have hBridge1 : q11EdgeS000G009082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082F01LogP1_exact : (q11EdgeS000G009082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082F01LogP1 := by
  have hBridge1 : q11EdgeS000G009082F01LogP1 = N3.frac (2591709609449308460121) (4614395558365910152942681) := rfl
  have hBridge2 : q11EdgeS000G009082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082F01LogY = N3.frac (-50908836261) (2148114419291) := rfl
  have hInt4 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50908836261 : Int) * (-50908836261 : Int) * (4614395558365910152942681 : Int) = (2591709609449308460121 : Int) * 2148114419291 * 2148114419291 := rfl
  have hBridge8 : (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) = N3.frac (2591709609449308460121) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F01LogY ^ 2) = (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) := pow_two q11EdgeS000G009082F01LogY
  have hBridge10 : (q11EdgeS000G009082F01LogY ^ 2) = N3.frac (2591709609449308460121) (4614395558365910152942681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2591709609449308460121 : Int) * (4614395558365910152942681 : Int) = (2591709609449308460121 : Int) * 1 * 4614395558365910152942681 := rfl
  have hBridge15 : (q11EdgeS000G009082F01LogP0 * (q11EdgeS000G009082F01LogY ^ 2)) = N3.frac (2591709609449308460121) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2591709609449308460121 : Int) * 4614395558365910152942681 = (2591709609449308460121 : Int) * 4614395558365910152942681 := rfl
  have hBridge19 : (q11EdgeS000G009082F01LogP0 * (q11EdgeS000G009082F01LogY ^ 2)) = q11EdgeS000G009082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F01LogY ^ 2) 0 q11EdgeS000G009082F01LogP0 q11EdgeS000G009082F01LogP1 q11EdgeS000G009082F01LogP0_exact hBridge19
theorem q11EdgeS000G009082F01LogP2_exact : (q11EdgeS000G009082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082F01LogP2 := by
  have hBridge1 : q11EdgeS000G009082F01LogP2 = N3.frac (6716958699711886988203056097714304247334641) (21292646369067039732865505910048532200883671467761) := rfl
  have hBridge2 : q11EdgeS000G009082F01LogP1 = N3.frac (2591709609449308460121) (4614395558365910152942681) := rfl
  have hBridge3 : q11EdgeS000G009082F01LogY = N3.frac (-50908836261) (2148114419291) := rfl
  have hInt4 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50908836261 : Int) * (-50908836261 : Int) * (4614395558365910152942681 : Int) = (2591709609449308460121 : Int) * 2148114419291 * 2148114419291 := rfl
  have hBridge8 : (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) = N3.frac (2591709609449308460121) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F01LogY ^ 2) = (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) := pow_two q11EdgeS000G009082F01LogY
  have hBridge10 : (q11EdgeS000G009082F01LogY ^ 2) = N3.frac (2591709609449308460121) (4614395558365910152942681) := hBridge9.trans hBridge8
  have hInt11 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21292646369067039732865505910048532200883671467761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2591709609449308460121 : Int) * (2591709609449308460121 : Int) * (21292646369067039732865505910048532200883671467761 : Int) = (6716958699711886988203056097714304247334641 : Int) * 4614395558365910152942681 * 4614395558365910152942681 := rfl
  have hBridge15 : (q11EdgeS000G009082F01LogP1 * (q11EdgeS000G009082F01LogY ^ 2)) = N3.frac (6716958699711886988203056097714304247334641) (21292646369067039732865505910048532200883671467761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21292646369067039732865505910048532200883671467761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21292646369067039732865505910048532200883671467761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6716958699711886988203056097714304247334641 : Int) * 21292646369067039732865505910048532200883671467761 = (6716958699711886988203056097714304247334641 : Int) * 21292646369067039732865505910048532200883671467761 := rfl
  have hBridge19 : (q11EdgeS000G009082F01LogP1 * (q11EdgeS000G009082F01LogY ^ 2)) = q11EdgeS000G009082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F01LogY ^ 2) 1 q11EdgeS000G009082F01LogP1 q11EdgeS000G009082F01LogP2 q11EdgeS000G009082F01LogP1_exact hBridge19
theorem q11EdgeS000G009082F01LogP3_exact : (q11EdgeS000G009082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082F01LogP3 := by
  have hBridge1 : q11EdgeS000G009082F01LogP3 = N3.frac (17408406408317429408911832520640896882696895067430186466290351561) (98252692831278972237003838861432037297697722017360397750385710912572407241) := rfl
  have hBridge2 : q11EdgeS000G009082F01LogP2 = N3.frac (6716958699711886988203056097714304247334641) (21292646369067039732865505910048532200883671467761) := rfl
  have hBridge3 : q11EdgeS000G009082F01LogY = N3.frac (-50908836261) (2148114419291) := rfl
  have hInt4 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50908836261 : Int) * (-50908836261 : Int) * (4614395558365910152942681 : Int) = (2591709609449308460121 : Int) * 2148114419291 * 2148114419291 := rfl
  have hBridge8 : (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) = N3.frac (2591709609449308460121) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F01LogY ^ 2) = (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) := pow_two q11EdgeS000G009082F01LogY
  have hBridge10 : (q11EdgeS000G009082F01LogY ^ 2) = N3.frac (2591709609449308460121) (4614395558365910152942681) := hBridge9.trans hBridge8
  have hInt11 : (21292646369067039732865505910048532200883671467761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98252692831278972237003838861432037297697722017360397750385710912572407241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6716958699711886988203056097714304247334641 : Int) * (2591709609449308460121 : Int) * (98252692831278972237003838861432037297697722017360397750385710912572407241 : Int) = (17408406408317429408911832520640896882696895067430186466290351561 : Int) * 21292646369067039732865505910048532200883671467761 * 4614395558365910152942681 := rfl
  have hBridge15 : (q11EdgeS000G009082F01LogP2 * (q11EdgeS000G009082F01LogY ^ 2)) = N3.frac (17408406408317429408911832520640896882696895067430186466290351561) (98252692831278972237003838861432037297697722017360397750385710912572407241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98252692831278972237003838861432037297697722017360397750385710912572407241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98252692831278972237003838861432037297697722017360397750385710912572407241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17408406408317429408911832520640896882696895067430186466290351561 : Int) * 98252692831278972237003838861432037297697722017360397750385710912572407241 = (17408406408317429408911832520640896882696895067430186466290351561 : Int) * 98252692831278972237003838861432037297697722017360397750385710912572407241 := rfl
  have hBridge19 : (q11EdgeS000G009082F01LogP2 * (q11EdgeS000G009082F01LogY ^ 2)) = q11EdgeS000G009082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F01LogY ^ 2) 2 q11EdgeS000G009082F01LogP2 q11EdgeS000G009082F01LogP3 q11EdgeS000G009082F01LogP2_exact hBridge19
theorem q11EdgeS000G009082F01LogP4_exact : (q11EdgeS000G009082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082F01LogP4 := by
  have hBridge1 : q11EdgeS000G009082F01LogP4 = N3.frac (45117534173635203597737639151826997993369100107104408293681436266472661984152638598881) (453376789398143790810159383087668517955107811630630475329750093290317652976616216071334880062353121) := rfl
  have hBridge2 : q11EdgeS000G009082F01LogP3 = N3.frac (17408406408317429408911832520640896882696895067430186466290351561) (98252692831278972237003838861432037297697722017360397750385710912572407241) := rfl
  have hBridge3 : q11EdgeS000G009082F01LogY = N3.frac (-50908836261) (2148114419291) := rfl
  have hInt4 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50908836261 : Int) * (-50908836261 : Int) * (4614395558365910152942681 : Int) = (2591709609449308460121 : Int) * 2148114419291 * 2148114419291 := rfl
  have hBridge8 : (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) = N3.frac (2591709609449308460121) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F01LogY ^ 2) = (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) := pow_two q11EdgeS000G009082F01LogY
  have hBridge10 : (q11EdgeS000G009082F01LogY ^ 2) = N3.frac (2591709609449308460121) (4614395558365910152942681) := hBridge9.trans hBridge8
  have hInt11 : (98252692831278972237003838861432037297697722017360397750385710912572407241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (453376789398143790810159383087668517955107811630630475329750093290317652976616216071334880062353121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17408406408317429408911832520640896882696895067430186466290351561 : Int) * (2591709609449308460121 : Int) * (453376789398143790810159383087668517955107811630630475329750093290317652976616216071334880062353121 : Int) = (45117534173635203597737639151826997993369100107104408293681436266472661984152638598881 : Int) * 98252692831278972237003838861432037297697722017360397750385710912572407241 * 4614395558365910152942681 := rfl
  have hBridge15 : (q11EdgeS000G009082F01LogP3 * (q11EdgeS000G009082F01LogY ^ 2)) = N3.frac (45117534173635203597737639151826997993369100107104408293681436266472661984152638598881) (453376789398143790810159383087668517955107811630630475329750093290317652976616216071334880062353121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (453376789398143790810159383087668517955107811630630475329750093290317652976616216071334880062353121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (453376789398143790810159383087668517955107811630630475329750093290317652976616216071334880062353121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45117534173635203597737639151826997993369100107104408293681436266472661984152638598881 : Int) * 453376789398143790810159383087668517955107811630630475329750093290317652976616216071334880062353121 = (45117534173635203597737639151826997993369100107104408293681436266472661984152638598881 : Int) * 453376789398143790810159383087668517955107811630630475329750093290317652976616216071334880062353121 := rfl
  have hBridge19 : (q11EdgeS000G009082F01LogP3 * (q11EdgeS000G009082F01LogY ^ 2)) = q11EdgeS000G009082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F01LogY ^ 2) 3 q11EdgeS000G009082F01LogP3 q11EdgeS000G009082F01LogP4 q11EdgeS000G009082F01LogP3_exact hBridge19
theorem q11EdgeS000G009082F01LogP5_exact : (q11EdgeS000G009082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082F01LogP5 := by
  have hBridge1 : q11EdgeS000G009082F01LogP5 = N3.frac (116931546872467921428940637616060458371707764023460251478900050219343149863149834355867542901411249103724601) (2092059843264991372109017146811591143703039603538516676805617767788442856176481805532302709184161544558695954054843494457401) := rfl
  have hBridge2 : q11EdgeS000G009082F01LogP4 = N3.frac (45117534173635203597737639151826997993369100107104408293681436266472661984152638598881) (453376789398143790810159383087668517955107811630630475329750093290317652976616216071334880062353121) := rfl
  have hBridge3 : q11EdgeS000G009082F01LogY = N3.frac (-50908836261) (2148114419291) := rfl
  have hInt4 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50908836261 : Int) * (-50908836261 : Int) * (4614395558365910152942681 : Int) = (2591709609449308460121 : Int) * 2148114419291 * 2148114419291 := rfl
  have hBridge8 : (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) = N3.frac (2591709609449308460121) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F01LogY ^ 2) = (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) := pow_two q11EdgeS000G009082F01LogY
  have hBridge10 : (q11EdgeS000G009082F01LogY ^ 2) = N3.frac (2591709609449308460121) (4614395558365910152942681) := hBridge9.trans hBridge8
  have hInt11 : (453376789398143790810159383087668517955107811630630475329750093290317652976616216071334880062353121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2092059843264991372109017146811591143703039603538516676805617767788442856176481805532302709184161544558695954054843494457401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45117534173635203597737639151826997993369100107104408293681436266472661984152638598881 : Int) * (2591709609449308460121 : Int) * (2092059843264991372109017146811591143703039603538516676805617767788442856176481805532302709184161544558695954054843494457401 : Int) = (116931546872467921428940637616060458371707764023460251478900050219343149863149834355867542901411249103724601 : Int) * 453376789398143790810159383087668517955107811630630475329750093290317652976616216071334880062353121 * 4614395558365910152942681 := rfl
  have hBridge15 : (q11EdgeS000G009082F01LogP4 * (q11EdgeS000G009082F01LogY ^ 2)) = N3.frac (116931546872467921428940637616060458371707764023460251478900050219343149863149834355867542901411249103724601) (2092059843264991372109017146811591143703039603538516676805617767788442856176481805532302709184161544558695954054843494457401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2092059843264991372109017146811591143703039603538516676805617767788442856176481805532302709184161544558695954054843494457401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2092059843264991372109017146811591143703039603538516676805617767788442856176481805532302709184161544558695954054843494457401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116931546872467921428940637616060458371707764023460251478900050219343149863149834355867542901411249103724601 : Int) * 2092059843264991372109017146811591143703039603538516676805617767788442856176481805532302709184161544558695954054843494457401 = (116931546872467921428940637616060458371707764023460251478900050219343149863149834355867542901411249103724601 : Int) * 2092059843264991372109017146811591143703039603538516676805617767788442856176481805532302709184161544558695954054843494457401 := rfl
  have hBridge19 : (q11EdgeS000G009082F01LogP4 * (q11EdgeS000G009082F01LogY ^ 2)) = q11EdgeS000G009082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F01LogY ^ 2) 4 q11EdgeS000G009082F01LogP4 q11EdgeS000G009082F01LogP5 q11EdgeS000G009082F01LogP4_exact hBridge19
theorem q11EdgeS000G009082F01LogP6_exact : (q11EdgeS000G009082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082F01LogP6 := by
  have hBridge1 : q11EdgeS000G009082F01LogP6 = N3.frac (303052613677147342776477556548337678498491518728935873673822689814090193655575099659961820425938341584892678953932650880975136721) (9653591648597658341582508048349224392826981641393943050490687708696637110550756899819505143161622205314650677621703707665557654682250677633549232081) := rfl
  have hBridge2 : q11EdgeS000G009082F01LogP5 = N3.frac (116931546872467921428940637616060458371707764023460251478900050219343149863149834355867542901411249103724601) (2092059843264991372109017146811591143703039603538516676805617767788442856176481805532302709184161544558695954054843494457401) := rfl
  have hBridge3 : q11EdgeS000G009082F01LogY = N3.frac (-50908836261) (2148114419291) := rfl
  have hInt4 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50908836261 : Int) * (-50908836261 : Int) * (4614395558365910152942681 : Int) = (2591709609449308460121 : Int) * 2148114419291 * 2148114419291 := rfl
  have hBridge8 : (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) = N3.frac (2591709609449308460121) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F01LogY ^ 2) = (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) := pow_two q11EdgeS000G009082F01LogY
  have hBridge10 : (q11EdgeS000G009082F01LogY ^ 2) = N3.frac (2591709609449308460121) (4614395558365910152942681) := hBridge9.trans hBridge8
  have hInt11 : (2092059843264991372109017146811591143703039603538516676805617767788442856176481805532302709184161544558695954054843494457401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9653591648597658341582508048349224392826981641393943050490687708696637110550756899819505143161622205314650677621703707665557654682250677633549232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116931546872467921428940637616060458371707764023460251478900050219343149863149834355867542901411249103724601 : Int) * (2591709609449308460121 : Int) * (9653591648597658341582508048349224392826981641393943050490687708696637110550756899819505143161622205314650677621703707665557654682250677633549232081 : Int) = (303052613677147342776477556548337678498491518728935873673822689814090193655575099659961820425938341584892678953932650880975136721 : Int) * 2092059843264991372109017146811591143703039603538516676805617767788442856176481805532302709184161544558695954054843494457401 * 4614395558365910152942681 := rfl
  have hBridge15 : (q11EdgeS000G009082F01LogP5 * (q11EdgeS000G009082F01LogY ^ 2)) = N3.frac (303052613677147342776477556548337678498491518728935873673822689814090193655575099659961820425938341584892678953932650880975136721) (9653591648597658341582508048349224392826981641393943050490687708696637110550756899819505143161622205314650677621703707665557654682250677633549232081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9653591648597658341582508048349224392826981641393943050490687708696637110550756899819505143161622205314650677621703707665557654682250677633549232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9653591648597658341582508048349224392826981641393943050490687708696637110550756899819505143161622205314650677621703707665557654682250677633549232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (303052613677147342776477556548337678498491518728935873673822689814090193655575099659961820425938341584892678953932650880975136721 : Int) * 9653591648597658341582508048349224392826981641393943050490687708696637110550756899819505143161622205314650677621703707665557654682250677633549232081 = (303052613677147342776477556548337678498491518728935873673822689814090193655575099659961820425938341584892678953932650880975136721 : Int) * 9653591648597658341582508048349224392826981641393943050490687708696637110550756899819505143161622205314650677621703707665557654682250677633549232081 := rfl
  have hBridge19 : (q11EdgeS000G009082F01LogP5 * (q11EdgeS000G009082F01LogY ^ 2)) = q11EdgeS000G009082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F01LogY ^ 2) 5 q11EdgeS000G009082F01LogP5 q11EdgeS000G009082F01LogP6 q11EdgeS000G009082F01LogP5_exact hBridge19
def q11EdgeS000G009082F01LogPositive : QI := ⟨((2996368438151 : Rat) / 1099511627776), ((2996368438153 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082F01LogPositive_exact : logPos q11EdgeS000G009082F01LogArgument q11EdgeS000G009082F01LogK = q11EdgeS000G009082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082F01LogArgument q11EdgeS000G009082F01LogK q11EdgeS000G009082F01LogDown q11EdgeS000G009082F01LogUp q11EdgeS000G009082F01LogY q11EdgeS000G009082F01LogH0 q11EdgeS000G009082F01LogP6 q11EdgeS000G009082F01LogPositive
    q11EdgeS000G009082F01LogDown_exact q11EdgeS000G009082F01LogUp_exact q11EdgeS000G009082F01LogY_exact q11EdgeS000G009082F01LogH0_exact q11EdgeS000G009082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F01LogDown = N3.frac (1048602791515) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G009082F01LogUp = N3.frac (262150697879) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G009082F01LogY = N3.frac (-50908836261) (2148114419291) := rfl
  have hBridge7 : q11EdgeS000G009082F01LogH0 = N3.frac (805593884853611050279660875418577423358865266061226607616851844443697333493587255355758554098408062909740446097893662765075372) (805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385) := rfl
  have hBridge8 : q11EdgeS000G009082F01LogP6 = N3.frac (303052613677147342776477556548337678498491518728935873673822689814090193655575099659961820425938341584892678953932650880975136721) (9653591648597658341582508048349224392826981641393943050490687708696637110550756899819505143161622205314650677621703707665557654682250677633549232081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048602791515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048602791514 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2148114419291 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2148114419290 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50908836261 : Int) * 1 < (0 : Int) * 2148114419291 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50908836260 rfl
  have hBridge16 : q11EdgeS000G009082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G009082F01LogY) = N3.frac (50908836261) (2148114419291) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50908836261) (2148114419291))
  have hInt18 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1730183807404821006210313364973157978709698777983085513679910214953662305364622048826443105733247073035808160380369269696965913607067236035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50908836261 : Int) * (805593884853611050279660875418577423358865266061226607616851844443697333493587255355758554098408062909740446097893662765075372 : Int) * (1730183807404821006210313364973157978709698777983085513679910214953662305364622048826443105733247073035808160380369269696965913607067236035 : Int) = (-41011847176875372913267493765292277883327748472671185767982805973080030184267344676422707534045966555434163592406764854696774622471664092 : Int) * 2148114419291 * 805443039657021678261971601522462590325670247362328920570162840598550499627945495129936543035902194655097942311114745366099385 := rfl
  have hBridge22 : (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogH0) = N3.frac (-41011847176875372913267493765292277883327748472671185767982805973080030184267344676422707534045966555434163592406764854696774622471664092) (1730183807404821006210313364973157978709698777983085513679910214953662305364622048826443105733247073035808160380369269696965913607067236035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1730183807404821006210313364973157978709698777983085513679910214953662305364622048826443105733247073035808160380369269696965913607067236035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1730183807404821006210313364973157978709698777983085513679910214953662305364622048826443105733247073035808160380369269696965913607067236035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-41011847176875372913267493765292277883327748472671185767982805973080030184267344676422707534045966555434163592406764854696774622471664092 : Int) * (1730183807404821006210313364973157978709698777983085513679910214953662305364622048826443105733247073035808160380369269696965913607067236035 : Int) = (-82023694353750745826534987530584555766655496945342371535965611946160060368534689352845415068091933110868327184813529709393549244943328184 : Int) * 1 * 1730183807404821006210313364973157978709698777983085513679910214953662305364622048826443105733247073035808160380369269696965913607067236035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogH0)) = N3.frac (-82023694353750745826534987530584555766655496945342371535965611946160060368534689352845415068091933110868327184813529709393549244943328184) (1730183807404821006210313364973157978709698777983085513679910214953662305364622048826443105733247073035808160380369269696965913607067236035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9653591648597658341582508048349224392826981641393943050490687708696637110550756899819505143161622205314650677621703707665557654682250677633549232081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20737019418299806182930931394243027907767783734439267983669528719970107997215299327036287753317615903327011614293865708970061006629442821509682850770936302474571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50908836261 : Int) * (303052613677147342776477556548337678498491518728935873673822689814090193655575099659961820425938341584892678953932650880975136721 : Int) * (20737019418299806182930931394243027907767783734439267983669528719970107997215299327036287753317615903327011614293865708970061006629442821509682850770936302474571 : Int) = (15428055888157983190978937048660691206416565062468611235629619837692110199497453778377753093575580309027188624123398085721240635341477440181 : Int) * 2148114419291 * 9653591648597658341582508048349224392826981641393943050490687708696637110550756899819505143161622205314650677621703707665557654682250677633549232081 := rfl
  have hBridge32 : ((-q11EdgeS000G009082F01LogY) * q11EdgeS000G009082F01LogP6) = N3.frac (15428055888157983190978937048660691206416565062468611235629619837692110199497453778377753093575580309027188624123398085721240635341477440181) (20737019418299806182930931394243027907767783734439267983669528719970107997215299327036287753317615903327011614293865708970061006629442821509682850770936302474571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2148114419291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50908836261 : Int) * (-50908836261 : Int) * (4614395558365910152942681 : Int) = (2591709609449308460121 : Int) * 2148114419291 * 2148114419291 := rfl
  have hBridge37 : (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) = N3.frac (2591709609449308460121) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G009082F01LogY ^ 2) = (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogY) := pow_two q11EdgeS000G009082F01LogY
  have hBridge39 : (q11EdgeS000G009082F01LogY ^ 2) = N3.frac (2591709609449308460121) (4614395558365910152942681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4614395558365910152942681 - (2591709609449308460121 : Int) * 1) * (4614395558365910152942681 : Int) = (4611803848756460844482560 : Int) * 1 * 4614395558365910152942681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G009082F01LogY ^ 2)) = N3.frac (4611803848756460844482560) (4614395558365910152942681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20737019418299806182930931394243027907767783734439267983669528719970107997215299327036287753317615903327011614293865708970061006629442821509682850770936302474571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4614395558365910152942681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20725372317001716140912875116875562850010947632583925542044343629412475672993665687217094036484862571750438495230703720615579945344648553694385193989635529768960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4611803848756460844482560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15428055888157983190978937048660691206416565062468611235629619837692110199497453778377753093575580309027188624123398085721240635341477440181 : Int) * 4614395558365910152942681 * (20725372317001716140912875116875562850010947632583925542044343629412475672993665687217094036484862571750438495230703720615579945344648553694385193989635529768960 : Int) = (15428055888157983190978937048660691206416565062468611235629619837692110199497453778377753093575580309027188624123398085721240635341477440181 : Int) * 20737019418299806182930931394243027907767783734439267983669528719970107997215299327036287753317615903327011614293865708970061006629442821509682850770936302474571 * (4611803848756460844482560 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G009082F01LogY) * q11EdgeS000G009082F01LogP6) / ((1 : Rat) - (q11EdgeS000G009082F01LogY ^ 2))) = N3.frac (15428055888157983190978937048660691206416565062468611235629619837692110199497453778377753093575580309027188624123398085721240635341477440181) (20725372317001716140912875116875562850010947632583925542044343629412475672993665687217094036484862571750438495230703720615579945344648553694385193989635529768960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20725372317001716140912875116875562850010947632583925542044343629412475672993665687217094036484862571750438495230703720615579945344648553694385193989635529768960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10362686158500858070456437558437781425005473816291962771022171814706237836496832843608547018242431285875219247615351860307789972672324276847192596994817764884480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15428055888157983190978937048660691206416565062468611235629619837692110199497453778377753093575580309027188624123398085721240635341477440181 : Int) * (10362686158500858070456437558437781425005473816291962771022171814706237836496832843608547018242431285875219247615351860307789972672324276847192596994817764884480 : Int) = (15428055888157983190978937048660691206416565062468611235629619837692110199497453778377753093575580309027188624123398085721240635341477440181 : Int) * 1 * 20725372317001716140912875116875562850010947632583925542044343629412475672993665687217094036484862571750438495230703720615579945344648553694385193989635529768960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G009082F01LogY) * q11EdgeS000G009082F01LogP6) / ((1 : Rat) - (q11EdgeS000G009082F01LogY ^ 2)))) = N3.frac (15428055888157983190978937048660691206416565062468611235629619837692110199497453778377753093575580309027188624123398085721240635341477440181) (10362686158500858070456437558437781425005473816291962771022171814706237836496832843608547018242431285875219247615351860307789972672324276847192596994817764884480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G009082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G009082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G009082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G009082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((262150697879 : Int) * 1099511627776 - (1048602791515 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G009082F01LogUp - q11EdgeS000G009082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048602791515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048602791515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048602791515 : Int) = (1 : Int) * 1099511627776 * (1048602791515 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G009082F01LogUp - q11EdgeS000G009082F01LogDown) / q11EdgeS000G009082F01LogDown) = N3.frac (1) (1048602791515) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1730183807404821006210313364973157978709698777983085513679910214953662305364622048826443105733247073035808160380369269696965913607067236035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10362686158500858070456437558437781425005473816291962771022171814706237836496832843608547018242431285875219247615351860307789972672324276847192596994817764884480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-82023694353750745826534987530584555766655496945342371535965611946160060368534689352845415068091933110868327184813529709393549244943328184 : Int) * 10362686158500858070456437558437781425005473816291962771022171814706237836496832843608547018242431285875219247615351860307789972672324276847192596994817764884480 - (15428055888157983190978937048660691206416565062468611235629619837692110199497453778377753093575580309027188624123398085721240635341477440181 : Int) * 1730183807404821006210313364973157978709698777983085513679910214953662305364622048826443105733247073035808160380369269696965913607067236035) * (797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960 : Int) = (-37827718930985127594598127673497961320005438488171909446322302351407910385911967328017174069636795472586025650019668391126723402767268787345375121509041737341041 : Int) * 1730183807404821006210313364973157978709698777983085513679910214953662305364622048826443105733247073035808160380369269696965913607067236035 * 10362686158500858070456437558437781425005473816291962771022171814706237836496832843608547018242431285875219247615351860307789972672324276847192596994817764884480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082F01LogY) * q11EdgeS000G009082F01LogP6) / ((1 : Rat) - (q11EdgeS000G009082F01LogY ^ 2))))) = N3.frac (-37827718930985127594598127673497961320005438488171909446322302351407910385911967328017174069636795472586025650019668391126723402767268787345375121509041737341041) (797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G009082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (76096232815224272863878792953463475201170109162757981621618960355031997052217114349160968819109650517691791731489381145830138005806824619029410359249207296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37827718930985127594598127673497961320005438488171909446322302351407910385911967328017174069636795472586025650019668391126723402767268787345375121509041737341041 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960) * (76096232815224272863878792953463475201170109162757981621618960355031997052217114349160968819109650517691791731489381145830138005806824619029410359249207296000000000000000000000 : Int) = (207376024509152077371281354339121173151549396033866673394691257084994966365486077777586633328138296081863759345267481623651581633315057042647100224473444046184029434663000235103 : Int) * 797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082F01LogY) * q11EdgeS000G009082F01LogP6) / ((1 : Rat) - (q11EdgeS000G009082F01LogY ^ 2))))) + ((q11EdgeS000G009082F01LogK : Rat) * L2.lo)) = N3.frac (207376024509152077371281354339121173151549396033866673394691257084994966365486077777586633328138296081863759345267481623651581633315057042647100224473444046184029434663000235103) (76096232815224272863878792953463475201170109162757981621618960355031997052217114349160968819109650517691791731489381145830138005806824619029410359249207296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1730183807404821006210313364973157978709698777983085513679910214953662305364622048826443105733247073035808160380369269696965913607067236035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10362686158500858070456437558437781425005473816291962771022171814706237836496832843608547018242431285875219247615351860307789972672324276847192596994817764884480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-82023694353750745826534987530584555766655496945342371535965611946160060368534689352845415068091933110868327184813529709393549244943328184 : Int) * 10362686158500858070456437558437781425005473816291962771022171814706237836496832843608547018242431285875219247615351860307789972672324276847192596994817764884480 + (15428055888157983190978937048660691206416565062468611235629619837692110199497453778377753093575580309027188624123398085721240635341477440181 : Int) * 1730183807404821006210313364973157978709698777983085513679910214953662305364622048826443105733247073035808160380369269696965913607067236035) * (797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960 : Int) = (-37827718930985127592222207066721631908594682182678163000534151331787744255625005873012589098914187590715851673609029023536536354652265482144304063666454211553167 : Int) * 1730183807404821006210313364973157978709698777983085513679910214953662305364622048826443105733247073035808160380369269696965913607067236035 * 10362686158500858070456437558437781425005473816291962771022171814706237836496832843608547018242431285875219247615351860307789972672324276847192596994817764884480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082F01LogY) * q11EdgeS000G009082F01LogP6) / ((1 : Rat) - (q11EdgeS000G009082F01LogY ^ 2))))) = N3.frac (-37827718930985127592222207066721631908594682182678163000534151331787744255625005873012589098914187590715851673609029023536536354652265482144304063666454211553167) (797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048602791515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37827718930985127592222207066721631908594682182678163000534151331787744255625005873012589098914187590715851673609029023536536354652265482144304063666454211553167 : Int) * 1048602791515 + (1 : Int) * 797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960) * (797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960 : Int) = (-37827718930224184706449666256030343967426408217990841858318623178451262977115713353898961752470914546837045526682793428194342799836073745376906669926326189909903 : Int) * 797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960 * 1048602791515 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082F01LogY) * q11EdgeS000G009082F01LogP6) / ((1 : Rat) - (q11EdgeS000G009082F01LogY ^ 2))))) + ((q11EdgeS000G009082F01LogUp - q11EdgeS000G009082F01LogDown) / q11EdgeS000G009082F01LogDown)) = N3.frac (-37827718930224184706449666256030343967426408217990841858318623178451262977115713353898961752470914546837045526682793428194342799836073745376906669926326189909903) (797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G009082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (76096232815224272863878792953463475201170109162757981621618960355031997052217114349160968819109650517691791731489381145830138005806824619029410359249207296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37827718930224184706449666256030343967426408217990841858318623178451262977115713353898961752470914546837045526682793428194342799836073745376906669926326189909903 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960) * (76096232815224272863878792953463475201170109162757981621618960355031997052217114349160968819109650517691791731489381145830138005806824619029410359249207296000000000000000000000 : Int) = (207376024509224646540453657420088683531176586913514872883035961246483935399897611409202055917517311569685377673834561530018115688185350031895687619489712912217590504139547845537 : Int) * 797926834204566071425145691999709169725421483854481133368707229732380313410256128957858120404667209012391882066382093243699827895768969317233829968600967896104960 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082F01LogY) * q11EdgeS000G009082F01LogP6) / ((1 : Rat) - (q11EdgeS000G009082F01LogY ^ 2))))) + ((q11EdgeS000G009082F01LogUp - q11EdgeS000G009082F01LogDown) / q11EdgeS000G009082F01LogDown)) + ((q11EdgeS000G009082F01LogK : Rat) * L2.hi)) = N3.frac (207376024509224646540453657420088683531176586913514872883035961246483935399897611409202055917517311569685377673834561530018115688185350031895687619489712912217590504139547845537) (76096232815224272863878792953463475201170109162757981621618960355031997052217114349160968819109650517691791731489381145830138005806824619029410359249207296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (76096232815224272863878792953463475201170109162757981621618960355031997052217114349160968819109650517691791731489381145830138005806824619029410359249207296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996368438151 : Int) * 76096232815224272863878792953463475201170109162757981621618960355031997052217114349160968819109650517691791731489381145830138005806824619029410359249207296000000000000000000000 ≤ (207376024509152077371281354339121173151549396033866673394691257084994966365486077777586633328138296081863759345267481623651581633315057042647100224473444046184029434663000235103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45043744104306358544504194612023849987116840375569299422894792299737008552396681675395904505462405502167773168720559919002267673275908059004373204303975265012426497970225020928 rfl
  have hInt115 : (207376024509152077371281354339121173151549396033866673394691257084994966365486077777586633328138296081863759345267481623651581633315057042647100224473444046184029434663000235103 : Int) * 1099511627776 < ((2996368438151 : Int)+1) * 76096232815224272863878792953463475201170109162757981621618960355031997052217114349160968819109650517691791731489381145830138005806824619029410359249207296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31052488710917914319374598341439625214053268787188682198724168055294988499820432673765064313647245015524018562768821226827870332530916560025037154945232030987573502029774979071 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082F01LogY) * q11EdgeS000G009082F01LogP6) / ((1 : Rat) - (q11EdgeS000G009082F01LogY ^ 2))))) + ((q11EdgeS000G009082F01LogK : Rat) * L2.lo))) = N3.frac (2996368438151) 1099511627776 := root129_rdn_cert (2996368438151 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (76096232815224272863878792953463475201170109162757981621618960355031997052217114349160968819109650517691791731489381145830138005806824619029410359249207296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996368438153 : Int)-1) * 76096232815224272863878792953463475201170109162757981621618960355031997052217114349160968819109650517691791731489381145830138005806824619029410359249207296000000000000000000000 < (207376024509224646540453657420088683531176586913514872883035961246483935399897611409202055917517311569685377673834561530018115688185350031895687619489712912217590504139547845537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48738156612072964850032664132628726898199860870267330189173346838589313066221595000477103717415027749862410893360703134945674822224277242908253739685176115074717903020686835711 rfl
  have hInt119 : (207376024509224646540453657420088683531176586913514872883035961246483935399897611409202055917517311569685377673834561530018115688185350031895687619489712912217590504139547845537 : Int) * 1099511627776 ≤ (2996368438153 : Int) * 76096232815224272863878792953463475201170109162757981621618960355031997052217114349160968819109650517691791731489381145830138005806824619029410359249207296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27358076203151308013846128820834748302970248292490651432445613516442683985995519348683865101694622767829380838128678010884463183582547376121156619564031180925282096979313164288 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082F01LogY) * q11EdgeS000G009082F01LogP6) / ((1 : Rat) - (q11EdgeS000G009082F01LogY ^ 2))))) + ((q11EdgeS000G009082F01LogUp - q11EdgeS000G009082F01LogDown) / q11EdgeS000G009082F01LogDown)) + ((q11EdgeS000G009082F01LogK : Rat) * L2.hi))) = N3.frac (2996368438153) 1099511627776 := root129_rup_cert (2996368438153 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G009082F01LogPositive.lo = N3.frac (2996368438151) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G009082F01LogPositive.hi = N3.frac (2996368438153) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996368438151 : Int) * 1099511627776 = (2996368438151 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082F01LogY) * q11EdgeS000G009082F01LogP6) / ((1 : Rat) - (q11EdgeS000G009082F01LogY ^ 2))))) + ((q11EdgeS000G009082F01LogK : Rat) * L2.lo))) = q11EdgeS000G009082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996368438153 : Int) * 1099511627776 = (2996368438153 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G009082F01LogY * q11EdgeS000G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082F01LogY) * q11EdgeS000G009082F01LogP6) / ((1 : Rat) - (q11EdgeS000G009082F01LogY ^ 2))))) + ((q11EdgeS000G009082F01LogUp - q11EdgeS000G009082F01LogDown) / q11EdgeS000G009082F01LogDown)) + ((q11EdgeS000G009082F01LogK : Rat) * L2.hi))) = q11EdgeS000G009082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G009082F01LogValue : QI := ⟨((2996368438151 : Rat) / 1099511627776), ((2996368438153 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082F01LogValue_exact : logI q11EdgeS000G009082F01LogArgument = q11EdgeS000G009082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082F01LogArgument q11EdgeS000G009082F01LogK q11EdgeS000G009082F01LogPositive q11EdgeS000G009082F01LogValue q11EdgeS000G009082F01LogK_exact q11EdgeS000G009082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F01LogArgument = N3.frac (23844998912431332829640454345202929597691321) (1562665922017164178753632733461558025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562665922017164178753632733461558025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562665922017164178753632733461558024999999 rfl
  have hInt7 : (0 : Int) * 1562665922017164178753632733461558025000000 < (23844998912431332829640454345202929597691321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23844998912431332829640454345202929597691320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082F01LogPositive.lo = N3.frac (2996368438151) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G009082F01LogPositive.hi = N3.frac (2996368438153) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G009082F01LogValue.lo = N3.frac (2996368438151) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G009082F01LogValue.hi = N3.frac (2996368438153) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2996368438151 : Int) * 1099511627776 = (2996368438151 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G009082F01LogPositive.lo = q11EdgeS000G009082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996368438153 : Int) * 1099511627776 = (2996368438153 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G009082F01LogPositive.hi = q11EdgeS000G009082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082F01AtanMagnitude : Rat := ((257004714854599154231 : Rat) / 1097774475000000000)
def q11EdgeS000G009082F01AtanReduced : Rat := ((1097774475000000000 : Rat) / 257004714854599154231)
def q11EdgeS000G009082F01AtanRatio : Rat := ((1097774475000000000 : Rat) / 257004714854599154231)
def q11EdgeS000G009082F01AtanDown : Rat := ((1174118343 : Rat) / 274877906944)
def q11EdgeS000G009082F01AtanUp : Rat := ((4696473373 : Rat) / 1099511627776)
def q11EdgeS000G009082F01AtanIndex : Nat := 0
theorem q11EdgeS000G009082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082F01AtanArgument = q11EdgeS000G009082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082F01AtanArgument = N3.frac (257004714854599154231) (1097774475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1097774475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1097774474999999999 rfl
  have hInt5 : (0 : Int) * 1097774475000000000 ≤ (257004714854599154231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257004714854599154231 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082F01AtanMagnitude = N3.frac (257004714854599154231) (1097774475000000000) := rfl
  have hInt8 : (1097774475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1097774475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (257004714854599154231 : Int) * 1097774475000000000 = (257004714854599154231 : Int) * 1097774475000000000 := rfl
  have hBridge11 : q11EdgeS000G009082F01AtanArgument = q11EdgeS000G009082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082F01AtanMagnitude = q11EdgeS000G009082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G009082F01AtanMagnitude = N3.frac (257004714854599154231) (1097774475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1097774475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1097774474999999999 rfl
  have hInt5 : (1 : Int) * 1097774475000000000 < (257004714854599154231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255906940379599154230 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1097774475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (257004714854599154231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (257004714854599154231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1097774475000000000 * (257004714854599154231 : Int) = (1097774475000000000 : Int) * 1 * (257004714854599154231 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082F01AtanMagnitude) = N3.frac (1097774475000000000) (257004714854599154231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082F01AtanReduced = N3.frac (1097774475000000000) (257004714854599154231) := rfl
  have hInt14 : (257004714854599154231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (257004714854599154231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1097774475000000000 : Int) * 257004714854599154231 = (1097774475000000000 : Int) * 257004714854599154231 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082F01AtanMagnitude) = q11EdgeS000G009082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082F01AtanIndex_exact : atIdx q11EdgeS000G009082F01AtanReduced = q11EdgeS000G009082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G009082F01AtanReduced = N3.frac (1097774475000000000) (257004714854599154231) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (257004714854599154231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257004714854599154230 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1097774475000000000 : Int) * 8 < (1 : Int) * 257004714854599154231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248222519054599154230 rfl
  have hBridge13 : q11EdgeS000G009082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082F01AtanIndex]
theorem q11EdgeS000G009082F01AtanRatio_exact : (q11EdgeS000G009082F01AtanReduced - (q11EdgeS000G009082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082F01AtanReduced * ((q11EdgeS000G009082F01AtanIndex : Rat) / 4)) = q11EdgeS000G009082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G009082F01AtanReduced = N3.frac (1097774475000000000) (257004714854599154231) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (257004714854599154231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (257004714854599154231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1097774475000000000 : Int) * 1 - (0 : Int) * 257004714854599154231) * (257004714854599154231 : Int) = (1097774475000000000 : Int) * 257004714854599154231 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082F01AtanReduced - ((q11EdgeS000G009082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1097774475000000000) (257004714854599154231) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (257004714854599154231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1097774475000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 257004714854599154231 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082F01AtanReduced * ((q11EdgeS000G009082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082F01AtanReduced * ((q11EdgeS000G009082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (257004714854599154231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (257004714854599154231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1097774475000000000 : Int) * 1 * (257004714854599154231 : Int) = (1097774475000000000 : Int) * 257004714854599154231 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082F01AtanReduced - ((q11EdgeS000G009082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082F01AtanReduced * ((q11EdgeS000G009082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1097774475000000000) (257004714854599154231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082F01AtanRatio = N3.frac (1097774475000000000) (257004714854599154231) := rfl
  have hInt35 : (257004714854599154231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (257004714854599154231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1097774475000000000 : Int) * 257004714854599154231 = (1097774475000000000 : Int) * 257004714854599154231 := rfl
  have hBridge38 : ((q11EdgeS000G009082F01AtanReduced - ((q11EdgeS000G009082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082F01AtanReduced * ((q11EdgeS000G009082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082F01AtanDown_exact : rdn q11EdgeS000G009082F01AtanRatio = q11EdgeS000G009082F01AtanDown := by
  have hBridge1 : q11EdgeS000G009082F01AtanRatio = N3.frac (1097774475000000000) (257004714854599154231) := rfl
  have hInt2 : 0 < (257004714854599154231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4696473372 : Int) * 257004714854599154231 ≤ (1097774475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145116038020387363068 rfl
  have hInt4 : (1097774475000000000 : Int) * 1099511627776 < ((4696473372 : Int)+1) * 257004714854599154231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111888676834211791162 rfl
  have hBridge5 : (rdn q11EdgeS000G009082F01AtanRatio) = N3.frac (4696473372) 1099511627776 := root129_rdn_cert (4696473372 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082F01AtanDown = N3.frac (1174118343) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4696473372 : Int) * 274877906944 = (1174118343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082F01AtanRatio) = q11EdgeS000G009082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082F01AtanUp_exact : rup q11EdgeS000G009082F01AtanRatio = q11EdgeS000G009082F01AtanUp := by
  have hBridge1 : q11EdgeS000G009082F01AtanRatio = N3.frac (1097774475000000000) (257004714854599154231) := rfl
  have hInt2 : 0 < (257004714854599154231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4696473373 : Int)-1) * 257004714854599154231 < (1097774475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145116038020387363067 rfl
  have hInt4 : (1097774475000000000 : Int) * 1099511627776 ≤ (4696473373 : Int) * 257004714854599154231 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111888676834211791163 rfl
  have hBridge5 : (rup q11EdgeS000G009082F01AtanRatio) = N3.frac (4696473373) 1099511627776 := root129_rup_cert (4696473373 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082F01AtanUp = N3.frac (4696473373) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4696473373 : Int) * 1099511627776 = (4696473373 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082F01AtanRatio) = q11EdgeS000G009082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082F01AtanH0 : Rat := ((948105008067412371978985924634846973161456063781675141406986932765344247780346194207956354912484196101122760179123597 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G009082F01AtanH1 : Rat := ((12548004251438579497818139365541016097207858183495941223387009471592673528819831033562527717161 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G009082F01AtanH2 : Rat := ((33214221441745151552844764792317476270441989304213076527108578689964717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G009082F01AtanH3 : Rat := ((62798007340680966087753418116207351457946927271 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G009082F01AtanH4 : Rat := ((831124094000107236019655 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G009082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082F01AtanP1 : Rat := ((1378553883369065649 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G009082F01AtanP2 : Rat := ((1900410809351931456157939587271791201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G009082F01AtanP3 : Rat := ((2619818701228654171156457731583390156783039241989554449 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G009082F01AtanP4 : Rat := ((3611561244301663167743171755474069392185129221419421061146218430941022401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G009082F01AtanP5 : Rat := ((4978731778357272577781870639027234415660766465942349919707123183876111563999543196148603249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G009082F01AtanP6 : Rat := ((6863450027307392348366968254223654414287016620671990275547442657593543895272956733240784099325484425535693601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G009082F01AtanH6_exact : hsum (-q11EdgeS000G009082F01AtanDown ^ 2) 6 0 = q11EdgeS000G009082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G009082F01AtanDown = N3.frac (1174118343) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1174118343 : Int) * (1174118343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1378553883369065649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F01AtanDown ^ 2) = (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) := pow_two q11EdgeS000G009082F01AtanDown
  have hBridge8 : (q11EdgeS000G009082F01AtanDown ^ 2) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F01AtanDown ^ 2)) = N3.frac (-1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082F01AtanH5_exact : hsum (-q11EdgeS000G009082F01AtanDown ^ 2) 5 1 = q11EdgeS000G009082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G009082F01AtanDown = N3.frac (1174118343) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1174118343 : Int) * (1174118343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1378553883369065649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F01AtanDown ^ 2) = (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) := pow_two q11EdgeS000G009082F01AtanDown
  have hBridge8 : (q11EdgeS000G009082F01AtanDown ^ 2) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F01AtanDown ^ 2)) = N3.frac (-1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1378553883369065649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH6)) = q11EdgeS000G009082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F01AtanDown ^ 2) 5 0 q11EdgeS000G009082F01AtanH6 q11EdgeS000G009082F01AtanH5 q11EdgeS000G009082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_416c8deba6460778 : q11EdgeS000G009082F01AtanH4 = N3.frac (831124094000107236019655) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F01AtanH4_exact : hsum (-q11EdgeS000G009082F01AtanDown ^ 2) 4 2 = q11EdgeS000G009082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G009082F01AtanDown = N3.frac (1174118343) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1174118343 : Int) * (1174118343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1378553883369065649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F01AtanDown ^ 2) = (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) := pow_two q11EdgeS000G009082F01AtanDown
  have hBridge8 : (q11EdgeS000G009082F01AtanDown ^ 2) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F01AtanDown ^ 2)) = N3.frac (-1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F01AtanH4 = N3.frac (831124094000107236019655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_416c8deba6460778
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1378553883369065649 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1378553883369065649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH5) = N3.frac (-1378553883369065649) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1378553883369065649 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831124094000107236019655 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH5)) = N3.frac (831124094000107236019655) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831124094000107236019655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831124094000107236019655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH5)) = q11EdgeS000G009082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F01AtanDown ^ 2) 4 1 q11EdgeS000G009082F01AtanH5 q11EdgeS000G009082F01AtanH4 q11EdgeS000G009082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_166eafeaffebee9b : q11EdgeS000G009082F01AtanH3 = N3.frac (62798007340680966087753418116207351457946927271) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F01AtanH3_exact : hsum (-q11EdgeS000G009082F01AtanDown ^ 2) 3 3 = q11EdgeS000G009082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G009082F01AtanDown = N3.frac (1174118343) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1174118343 : Int) * (1174118343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1378553883369065649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F01AtanDown ^ 2) = (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) := pow_two q11EdgeS000G009082F01AtanDown
  have hBridge8 : (q11EdgeS000G009082F01AtanDown ^ 2) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F01AtanDown ^ 2)) = N3.frac (-1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F01AtanH3 = N3.frac (62798007340680966087753418116207351457946927271) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_166eafeaffebee9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F01AtanH4 = N3.frac (831124094000107236019655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_416c8deba6460778
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1378553883369065649 : Int) * (831124094000107236019655 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-127305483038382687309219938633506127703455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH4) = N3.frac (-127305483038382687309219938633506127703455) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-127305483038382687309219938633506127703455 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62798007340680966087753418116207351457946927271 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH4)) = N3.frac (62798007340680966087753418116207351457946927271) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62798007340680966087753418116207351457946927271 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62798007340680966087753418116207351457946927271 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH4)) = q11EdgeS000G009082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F01AtanDown ^ 2) 3 2 q11EdgeS000G009082F01AtanH4 q11EdgeS000G009082F01AtanH3 q11EdgeS000G009082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7efc888cf61f54fe : q11EdgeS000G009082F01AtanH2 = N3.frac (33214221441745151552844764792317476270441989304213076527108578689964717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F01AtanH2_exact : hsum (-q11EdgeS000G009082F01AtanDown ^ 2) 2 4 = q11EdgeS000G009082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G009082F01AtanDown = N3.frac (1174118343) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1174118343 : Int) * (1174118343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1378553883369065649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F01AtanDown ^ 2) = (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) := pow_two q11EdgeS000G009082F01AtanDown
  have hBridge8 : (q11EdgeS000G009082F01AtanDown ^ 2) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F01AtanDown ^ 2)) = N3.frac (-1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F01AtanH2 = N3.frac (33214221441745151552844764792317476270441989304213076527108578689964717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7efc888cf61f54fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F01AtanH3 = N3.frac (62798007340680966087753418116207351457946927271) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_166eafeaffebee9b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1378553883369065649 : Int) * (62798007340680966087753418116207351457946927271 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-86570436887334836999558978141743895794524871381753922213827413879 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH3) = N3.frac (-86570436887334836999558978141743895794524871381753922213827413879) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-86570436887334836999558978141743895794524871381753922213827413879 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33214221441745151552844764792317476270441989304213076527108578689964717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH3)) = N3.frac (33214221441745151552844764792317476270441989304213076527108578689964717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33214221441745151552844764792317476270441989304213076527108578689964717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33214221441745151552844764792317476270441989304213076527108578689964717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH3)) = q11EdgeS000G009082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F01AtanDown ^ 2) 2 3 q11EdgeS000G009082F01AtanH3 q11EdgeS000G009082F01AtanH2 q11EdgeS000G009082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a8406cd4ddd65fcb : q11EdgeS000G009082F01AtanH1 = N3.frac (12548004251438579497818139365541016097207858183495941223387009471592673528819831033562527717161) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F01AtanH1_exact : hsum (-q11EdgeS000G009082F01AtanDown ^ 2) 1 5 = q11EdgeS000G009082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G009082F01AtanDown = N3.frac (1174118343) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1174118343 : Int) * (1174118343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1378553883369065649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F01AtanDown ^ 2) = (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) := pow_two q11EdgeS000G009082F01AtanDown
  have hBridge8 : (q11EdgeS000G009082F01AtanDown ^ 2) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F01AtanDown ^ 2)) = N3.frac (-1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F01AtanH1 = N3.frac (12548004251438579497818139365541016097207858183495941223387009471592673528819831033562527717161) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a8406cd4ddd65fcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F01AtanH2 = N3.frac (33214221441745151552844764792317476270441989304213076527108578689964717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7efc888cf61f54fe
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1378553883369065649 : Int) * (33214221441745151552844764792317476270441989304213076527108578689964717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-45787593951597865162025020251124956395707162075360177205232143438425907441025509066706333 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH2) = N3.frac (-45787593951597865162025020251124956395707162075360177205232143438425907441025509066706333) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-45787593951597865162025020251124956395707162075360177205232143438425907441025509066706333 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12548004251438579497818139365541016097207858183495941223387009471592673528819831033562527717161 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH2)) = N3.frac (12548004251438579497818139365541016097207858183495941223387009471592673528819831033562527717161) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12548004251438579497818139365541016097207858183495941223387009471592673528819831033562527717161 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12548004251438579497818139365541016097207858183495941223387009471592673528819831033562527717161 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH2)) = q11EdgeS000G009082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F01AtanDown ^ 2) 1 4 q11EdgeS000G009082F01AtanH2 q11EdgeS000G009082F01AtanH1 q11EdgeS000G009082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f9674160151e9296 : q11EdgeS000G009082F01AtanH0 = N3.frac (948105008067412371978985924634846973161456063781675141406986932765344247780346194207956354912484196101122760179123597) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F01AtanH0_exact : hsum (-q11EdgeS000G009082F01AtanDown ^ 2) 0 6 = q11EdgeS000G009082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G009082F01AtanDown = N3.frac (1174118343) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1174118343 : Int) * (1174118343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1378553883369065649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F01AtanDown ^ 2) = (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) := pow_two q11EdgeS000G009082F01AtanDown
  have hBridge8 : (q11EdgeS000G009082F01AtanDown ^ 2) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F01AtanDown ^ 2)) = N3.frac (-1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F01AtanH0 = N3.frac (948105008067412371978985924634846973161456063781675141406986932765344247780346194207956354912484196101122760179123597) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f9674160151e9296
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F01AtanH1 = N3.frac (12548004251438579497818139365541016097207858183495941223387009471592673528819831033562527717161) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a8406cd4ddd65fcb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1378553883369065649 : Int) * (12548004251438579497818139365541016097207858183495941223387009471592673528819831033562527717161 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-5766033329784066478477774858734023275162413899669040518877274318432346305436129199426845684086505786725837634163 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH1) = N3.frac (-5766033329784066478477774858734023275162413899669040518877274318432346305436129199426845684086505786725837634163) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-5766033329784066478477774858734023275162413899669040518877274318432346305436129199426845684086505786725837634163 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948105008067412371978985924634846973161456063781675141406986932765344247780346194207956354912484196101122760179123597 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH1)) = N3.frac (948105008067412371978985924634846973161456063781675141406986932765344247780346194207956354912484196101122760179123597) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948105008067412371978985924634846973161456063781675141406986932765344247780346194207956354912484196101122760179123597 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948105008067412371978985924634846973161456063781675141406986932765344247780346194207956354912484196101122760179123597 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082F01AtanDown ^ 2)) * q11EdgeS000G009082F01AtanH1)) = q11EdgeS000G009082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F01AtanDown ^ 2) 0 5 q11EdgeS000G009082F01AtanH1 q11EdgeS000G009082F01AtanH0 q11EdgeS000G009082F01AtanH1_exact hBridge33
theorem q11EdgeS000G009082F01AtanP0_exact : (q11EdgeS000G009082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G009082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e95a0fe97b21f0cd : q11EdgeS000G009082F01AtanP1 = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F01AtanP1_exact : (q11EdgeS000G009082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G009082F01AtanP1 = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e95a0fe97b21f0cd
  have hBridge2 : q11EdgeS000G009082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082F01AtanDown = N3.frac (1174118343) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1174118343 : Int) * (1174118343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1378553883369065649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F01AtanDown ^ 2) = (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) := pow_two q11EdgeS000G009082F01AtanDown
  have hBridge10 : (q11EdgeS000G009082F01AtanDown ^ 2) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1378553883369065649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1378553883369065649 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F01AtanP0 * (q11EdgeS000G009082F01AtanDown ^ 2)) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1378553883369065649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1378553883369065649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F01AtanP0 * (q11EdgeS000G009082F01AtanDown ^ 2)) = q11EdgeS000G009082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F01AtanDown ^ 2) 0 q11EdgeS000G009082F01AtanP0 q11EdgeS000G009082F01AtanP1 q11EdgeS000G009082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_28c63c008cc333a0 : q11EdgeS000G009082F01AtanP2 = N3.frac (1900410809351931456157939587271791201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F01AtanP2_exact : (q11EdgeS000G009082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G009082F01AtanP2 = N3.frac (1900410809351931456157939587271791201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_28c63c008cc333a0
  have hBridge2 : q11EdgeS000G009082F01AtanP1 = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e95a0fe97b21f0cd
  have hBridge3 : q11EdgeS000G009082F01AtanDown = N3.frac (1174118343) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1174118343 : Int) * (1174118343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1378553883369065649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F01AtanDown ^ 2) = (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) := pow_two q11EdgeS000G009082F01AtanDown
  have hBridge10 : (q11EdgeS000G009082F01AtanDown ^ 2) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1378553883369065649 : Int) * (1378553883369065649 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1900410809351931456157939587271791201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F01AtanP1 * (q11EdgeS000G009082F01AtanDown ^ 2)) = N3.frac (1900410809351931456157939587271791201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1900410809351931456157939587271791201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1900410809351931456157939587271791201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F01AtanP1 * (q11EdgeS000G009082F01AtanDown ^ 2)) = q11EdgeS000G009082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F01AtanDown ^ 2) 1 q11EdgeS000G009082F01AtanP1 q11EdgeS000G009082F01AtanP2 q11EdgeS000G009082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c678414e84c3d988 : q11EdgeS000G009082F01AtanP3 = N3.frac (2619818701228654171156457731583390156783039241989554449) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F01AtanP3_exact : (q11EdgeS000G009082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G009082F01AtanP3 = N3.frac (2619818701228654171156457731583390156783039241989554449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c678414e84c3d988
  have hBridge2 : q11EdgeS000G009082F01AtanP2 = N3.frac (1900410809351931456157939587271791201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_28c63c008cc333a0
  have hBridge3 : q11EdgeS000G009082F01AtanDown = N3.frac (1174118343) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1174118343 : Int) * (1174118343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1378553883369065649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F01AtanDown ^ 2) = (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) := pow_two q11EdgeS000G009082F01AtanDown
  have hBridge10 : (q11EdgeS000G009082F01AtanDown ^ 2) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1900410809351931456157939587271791201 : Int) * (1378553883369065649 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2619818701228654171156457731583390156783039241989554449 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F01AtanP2 * (q11EdgeS000G009082F01AtanDown ^ 2)) = N3.frac (2619818701228654171156457731583390156783039241989554449) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2619818701228654171156457731583390156783039241989554449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2619818701228654171156457731583390156783039241989554449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F01AtanP2 * (q11EdgeS000G009082F01AtanDown ^ 2)) = q11EdgeS000G009082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F01AtanDown ^ 2) 2 q11EdgeS000G009082F01AtanP2 q11EdgeS000G009082F01AtanP3 q11EdgeS000G009082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9bc25c174f8d4621 : q11EdgeS000G009082F01AtanP4 = N3.frac (3611561244301663167743171755474069392185129221419421061146218430941022401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F01AtanP4_exact : (q11EdgeS000G009082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G009082F01AtanP4 = N3.frac (3611561244301663167743171755474069392185129221419421061146218430941022401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9bc25c174f8d4621
  have hBridge2 : q11EdgeS000G009082F01AtanP3 = N3.frac (2619818701228654171156457731583390156783039241989554449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c678414e84c3d988
  have hBridge3 : q11EdgeS000G009082F01AtanDown = N3.frac (1174118343) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1174118343 : Int) * (1174118343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1378553883369065649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F01AtanDown ^ 2) = (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) := pow_two q11EdgeS000G009082F01AtanDown
  have hBridge10 : (q11EdgeS000G009082F01AtanDown ^ 2) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2619818701228654171156457731583390156783039241989554449 : Int) * (1378553883369065649 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (3611561244301663167743171755474069392185129221419421061146218430941022401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F01AtanP3 * (q11EdgeS000G009082F01AtanDown ^ 2)) = N3.frac (3611561244301663167743171755474069392185129221419421061146218430941022401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3611561244301663167743171755474069392185129221419421061146218430941022401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (3611561244301663167743171755474069392185129221419421061146218430941022401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F01AtanP3 * (q11EdgeS000G009082F01AtanDown ^ 2)) = q11EdgeS000G009082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F01AtanDown ^ 2) 3 q11EdgeS000G009082F01AtanP3 q11EdgeS000G009082F01AtanP4 q11EdgeS000G009082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_30ad32649a5c97a4 : q11EdgeS000G009082F01AtanP5 = N3.frac (4978731778357272577781870639027234415660766465942349919707123183876111563999543196148603249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F01AtanP5_exact : (q11EdgeS000G009082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G009082F01AtanP5 = N3.frac (4978731778357272577781870639027234415660766465942349919707123183876111563999543196148603249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_30ad32649a5c97a4
  have hBridge2 : q11EdgeS000G009082F01AtanP4 = N3.frac (3611561244301663167743171755474069392185129221419421061146218430941022401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9bc25c174f8d4621
  have hBridge3 : q11EdgeS000G009082F01AtanDown = N3.frac (1174118343) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1174118343 : Int) * (1174118343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1378553883369065649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F01AtanDown ^ 2) = (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) := pow_two q11EdgeS000G009082F01AtanDown
  have hBridge10 : (q11EdgeS000G009082F01AtanDown ^ 2) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3611561244301663167743171755474069392185129221419421061146218430941022401 : Int) * (1378553883369065649 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (4978731778357272577781870639027234415660766465942349919707123183876111563999543196148603249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F01AtanP4 * (q11EdgeS000G009082F01AtanDown ^ 2)) = N3.frac (4978731778357272577781870639027234415660766465942349919707123183876111563999543196148603249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4978731778357272577781870639027234415660766465942349919707123183876111563999543196148603249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (4978731778357272577781870639027234415660766465942349919707123183876111563999543196148603249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F01AtanP4 * (q11EdgeS000G009082F01AtanDown ^ 2)) = q11EdgeS000G009082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F01AtanDown ^ 2) 4 q11EdgeS000G009082F01AtanP4 q11EdgeS000G009082F01AtanP5 q11EdgeS000G009082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5a8ba7b7fb6e9c84 : q11EdgeS000G009082F01AtanP6 = N3.frac (6863450027307392348366968254223654414287016620671990275547442657593543895272956733240784099325484425535693601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F01AtanP6_exact : (q11EdgeS000G009082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G009082F01AtanP6 = N3.frac (6863450027307392348366968254223654414287016620671990275547442657593543895272956733240784099325484425535693601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5a8ba7b7fb6e9c84
  have hBridge2 : q11EdgeS000G009082F01AtanP5 = N3.frac (4978731778357272577781870639027234415660766465942349919707123183876111563999543196148603249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_30ad32649a5c97a4
  have hBridge3 : q11EdgeS000G009082F01AtanDown = N3.frac (1174118343) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1174118343 : Int) * (1174118343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1378553883369065649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F01AtanDown ^ 2) = (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanDown) := pow_two q11EdgeS000G009082F01AtanDown
  have hBridge10 : (q11EdgeS000G009082F01AtanDown ^ 2) = N3.frac (1378553883369065649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4978731778357272577781870639027234415660766465942349919707123183876111563999543196148603249 : Int) * (1378553883369065649 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (6863450027307392348366968254223654414287016620671990275547442657593543895272956733240784099325484425535693601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F01AtanP5 * (q11EdgeS000G009082F01AtanDown ^ 2)) = N3.frac (6863450027307392348366968254223654414287016620671990275547442657593543895272956733240784099325484425535693601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6863450027307392348366968254223654414287016620671990275547442657593543895272956733240784099325484425535693601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (6863450027307392348366968254223654414287016620671990275547442657593543895272956733240784099325484425535693601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F01AtanP5 * (q11EdgeS000G009082F01AtanDown ^ 2)) = q11EdgeS000G009082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F01AtanDown ^ 2) 5 q11EdgeS000G009082F01AtanP5 q11EdgeS000G009082F01AtanP6 q11EdgeS000G009082F01AtanP5_exact hBridge19
def q11EdgeS000G009082F01AtanSeries : QI := ⟨((1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073 : Rat) / (5005 * 2 ^ 494)), ((1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G009082F01AtanShifted : QI := ⟨((1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073 : Rat) / (5005 * 2 ^ 494)), ((1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G009082F01AtanPositive : QI := ⟨((7648730065932561081139135088358412475123418982505962293736718832164599223256390871537972261063608599648805420901016721544005519546084998244998397839460707817966712757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7648730065937001788945652034647524648156485204589810551528642561290687390884436414404368280129727382692109663085162629092973765296728721477023084972469754718584653899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G009082F01AtanValue : QI := ⟨((1722412381367 : Rat) / 1099511627776), ((1722412381369 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4e6e43aa4484f658 : q11EdgeS000G009082F01AtanSeries.lo = N3.frac (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ce7df4253b79d30 : q11EdgeS000G009082F01AtanSeries.hi = N3.frac (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F01AtanSeries_exact : atser q11EdgeS000G009082F01AtanRatio = q11EdgeS000G009082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082F01AtanRatio q11EdgeS000G009082F01AtanDown q11EdgeS000G009082F01AtanUp q11EdgeS000G009082F01AtanH0 q11EdgeS000G009082F01AtanP6 q11EdgeS000G009082F01AtanSeries
    q11EdgeS000G009082F01AtanDown_exact q11EdgeS000G009082F01AtanUp_exact q11EdgeS000G009082F01AtanH0_exact q11EdgeS000G009082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F01AtanDown = N3.frac (1174118343) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G009082F01AtanUp = N3.frac (4696473373) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082F01AtanH0 = N3.frac (948105008067412371978985924634846973161456063781675141406986932765344247780346194207956354912484196101122760179123597) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f9674160151e9296
  have hBridge7 : q11EdgeS000G009082F01AtanP6 = N3.frac (6863450027307392348366968254223654414287016620671990275547442657593543895272956733240784099325484425535693601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5a8ba7b7fb6e9c84
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (1174118343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1174118343 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1174118343 : Int) * (948105008067412371978985924634846973161456063781675141406986932765344247780346194207956354912484196101122760179123597 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (1113187481062111846485666584652589408186894265074642730793062186121098396028441501509801912846165854339937315621098980901839771 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanH0) = N3.frac (1113187481062111846485666584652589408186894265074642730793062186121098396028441501509801912846165854339937315621098980901839771) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1174118343 : Int) * (6863450027307392348366968254223654414287016620671990275547442657593543895272956733240784099325484425535693601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (8058502573325460255715503522582679872307307481076856768837876791021248125815649492343362446720785191382275458161823143 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanP6) = N3.frac (8058502573325460255715503522582679872307307481076856768837876791021248125815649492343362446720785191382275458161823143) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8058502573325460255715503522582679872307307481076856768837876791021248125815649492343362446720785191382275458161823143 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (8058502573325460255715503522582679872307307481076856768837876791021248125815649492343362446720785191382275458161823143 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanP6) / (13 : Rat)) = N3.frac (8058502573325460255715503522582679872307307481076856768837876791021248125815649492343362446720785191382275458161823143) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1113187481062111846485666584652589408186894265074642730793062186121098396028441501509801912846165854339937315621098980901839771 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (8058502573325460255715503522582679872307307481076856768837876791021248125815649492343362446720785191382275458161823143 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanH0) - ((q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanP6) / (13 : Rat))) = N3.frac (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1113187481062111846485666584652589408186894265074642730793062186121098396028441501509801912846165854339937315621098980901839771 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (8058502573325460255715503522582679872307307481076856768837876791021248125815649492343362446720785191382275458161823143 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (1093430883941303421036850825179094499353702701643192879032730475872230007729306699774218443915920674456216943584856169881425891993564585681168416262183 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanH0) + ((q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanP6) / (13 : Rat))) = N3.frac (1093430883941303421036850825179094499353702701643192879032730475872230007729306699774218443915920674456216943584856169881425891993564585681168416262183) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4696473373 : Int) * 274877906944 - (1174118343 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G009082F01AtanUp - q11EdgeS000G009082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1093430883941303421036850825179094499353702701643192879032730475872230007729306699774218443915920674456216943584856169881425891993564585681168416262183 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanH0) + ((q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G009082F01AtanUp - q11EdgeS000G009082F01AtanDown)) = N3.frac (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082F01AtanSeries.lo = N3.frac (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4e6e43aa4484f658
  have hBridge52 : q11EdgeS000G009082F01AtanSeries.hi = N3.frac (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3ce7df4253b79d30
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanH0) - ((q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanP6) / (13 : Rat))) = q11EdgeS000G009082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanH0) + ((q11EdgeS000G009082F01AtanDown * q11EdgeS000G009082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G009082F01AtanUp - q11EdgeS000G009082F01AtanDown)) = q11EdgeS000G009082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_06b29c516c9c964d : q11EdgeS000G009082F01AtanShifted.lo = N3.frac (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec84a0a66be41dd3 : q11EdgeS000G009082F01AtanShifted.hi = N3.frac (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F01AtanShifted_exact : atanS q11EdgeS000G009082F01AtanReduced = q11EdgeS000G009082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082F01AtanReduced q11EdgeS000G009082F01AtanRatio q11EdgeS000G009082F01AtanIndex q11EdgeS000G009082F01AtanSeries q11EdgeS000G009082F01AtanShifted
    q11EdgeS000G009082F01AtanIndex_exact q11EdgeS000G009082F01AtanRatio_exact q11EdgeS000G009082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F01AtanSeries.lo = N3.frac (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4e6e43aa4484f658
  have hBridge5 : q11EdgeS000G009082F01AtanSeries.hi = N3.frac (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3ce7df4253b79d30
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082F01AtanSeries.lo) = N3.frac (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082F01AtanSeries.hi) = N3.frac (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082F01AtanShifted.lo = N3.frac (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06b29c516c9c964d
  have hBridge17 : q11EdgeS000G009082F01AtanShifted.hi = N3.frac (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec84a0a66be41dd3
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082F01AtanSeries.lo) = q11EdgeS000G009082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082F01AtanSeries.hi) = q11EdgeS000G009082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dab53c246a6076f0 : q11EdgeS000G009082F01AtanPositive.lo = N3.frac (7648730065932561081139135088358412475123418982505962293736718832164599223256390871537972261063608599648805420901016721544005519546084998244998397839460707817966712757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78a488668dc54504 : q11EdgeS000G009082F01AtanPositive.hi = N3.frac (7648730065937001788945652034647524648156485204589810551528642561290687390884436414404368280129727382692109663085162629092973765296728721477023084972469754718584653899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G009082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F01AtanPositive_exact : atanP q11EdgeS000G009082F01AtanMagnitude = q11EdgeS000G009082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082F01AtanMagnitude q11EdgeS000G009082F01AtanReduced q11EdgeS000G009082F01AtanShifted q11EdgeS000G009082F01AtanPositive
    q11EdgeS000G009082F01AtanReduced_exact q11EdgeS000G009082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F01AtanMagnitude = N3.frac (257004714854599154231) (1097774475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1097774475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1097774474999999999 rfl
  have hInt7 : (1 : Int) * 1097774475000000000 < (257004714854599154231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255906940379599154230 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082F01AtanShifted.lo = N3.frac (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06b29c516c9c964d
  have hBridge24 : q11EdgeS000G009082F01AtanShifted.hi = N3.frac (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec84a0a66be41dd3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (1093430884174124401203219624359853901496388314087351279688092196941596948330849076542702066715766191820849688905279620802345074109234389274846262872103 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7648730065932561081139135088358412475123418982505962293736718832164599223256390871537972261063608599648805420901016721544005519546084998244998397839460707817966712757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082F01AtanShifted.hi) = N3.frac (7648730065932561081139135088358412475123418982505962293736718832164599223256390871537972261063608599648805420901016721544005519546084998244998397839460707817966712757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (1093430883941303421036850825172889452372242097246291941320341812370553380968877520062213278786834313399338893475751780797450887396200233578383812442073 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7648730065937001788945652034647524648156485204589810551528642561290687390884436414404368280129727382692109663085162629092973765296728721477023084972469754718584653899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082F01AtanShifted.lo) = N3.frac (7648730065937001788945652034647524648156485204589810551528642561290687390884436414404368280129727382692109663085162629092973765296728721477023084972469754718584653899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082F01AtanPositive.lo = N3.frac (7648730065932561081139135088358412475123418982505962293736718832164599223256390871537972261063608599648805420901016721544005519546084998244998397839460707817966712757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dab53c246a6076f0
  have hBridge46 : q11EdgeS000G009082F01AtanPositive.hi = N3.frac (7648730065937001788945652034647524648156485204589810551528642561290687390884436414404368280129727382692109663085162629092973765296728721477023084972469754718584653899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_78a488668dc54504
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7648730065932561081139135088358412475123418982505962293736718832164599223256390871537972261063608599648805420901016721544005519546084998244998397839460707817966712757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7648730065932561081139135088358412475123418982505962293736718832164599223256390871537972261063608599648805420901016721544005519546084998244998397839460707817966712757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082F01AtanShifted.hi) = q11EdgeS000G009082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7648730065937001788945652034647524648156485204589810551528642561290687390884436414404368280129727382692109663085162629092973765296728721477023084972469754718584653899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7648730065937001788945652034647524648156485204589810551528642561290687390884436414404368280129727382692109663085162629092973765296728721477023084972469754718584653899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082F01AtanShifted.lo) = q11EdgeS000G009082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082F01AtanValue_exact : atanI q11EdgeS000G009082F01AtanArgument = q11EdgeS000G009082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082F01AtanArgument q11EdgeS000G009082F01AtanMagnitude q11EdgeS000G009082F01AtanPositive q11EdgeS000G009082F01AtanValue
    q11EdgeS000G009082F01AtanMagnitude_exact q11EdgeS000G009082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F01AtanArgument = N3.frac (257004714854599154231) (1097774475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1097774475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1097774474999999999 rfl
  have hInt7 : (0 : Int) * 1097774475000000000 ≤ (257004714854599154231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257004714854599154231 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082F01AtanPositive.lo = N3.frac (7648730065932561081139135088358412475123418982505962293736718832164599223256390871537972261063608599648805420901016721544005519546084998244998397839460707817966712757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dab53c246a6076f0
  have hBridge10 : q11EdgeS000G009082F01AtanPositive.hi = N3.frac (7648730065937001788945652034647524648156485204589810551528642561290687390884436414404368280129727382692109663085162629092973765296728721477023084972469754718584653899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_78a488668dc54504
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1722412381367 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7648730065932561081139135088358412475123418982505962293736718832164599223256390871537972261063608599648805420901016721544005519546084998244998397839460707817966712757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4418681830951830179643820343274797144188816447237088370134773678382009715916726958596777438712338103460541520110114394875036397994337900374315406125709442032894738432 rfl
  have hInt13 : (7648730065932561081139135088358412475123418982505962293736718832164599223256390871537972261063608599648805420901016721544005519546084998244998397839460707817966712757 : Int) * 1099511627776 < ((1722412381367 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 463928011026776419751459073948577030896100335274843070505876503782048269331062706622638825610404807681625289346960651247375201466548933362554072274290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G009082F01AtanPositive.lo) = N3.frac (1722412381367) 1099511627776 := root129_rdn_cert (1722412381367 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1722412381369 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7648730065937001788945652034647524648156485204589810551528642561290687390884436414404368280129727382692109663085162629092973765296728721477023084972469754718584653899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4418681857794261655519029003494635884918616347704891847359426632223455477161609107411955688901229613814767060107921663378099929214142548469345706358469607343075098623 rfl
  have hInt17 : (7648730065937001788945652034647524648156485204589810551528642561290687390884436414404368280129727382692109663085162629092973765296728721477023084972469754718584653899 : Int) * 1099511627776 ≤ (1722412381369 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 463927984184344943876250413728738290166300434807039593281223549940602508086180557807460575421513297327399749349153382744311670246744285267523772041530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G009082F01AtanPositive.hi) = N3.frac (1722412381369) 1099511627776 := root129_rup_cert (1722412381369 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082F01AtanValue.lo = N3.frac (1722412381367) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G009082F01AtanValue.hi = N3.frac (1722412381369) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722412381367 : Int) * 1099511627776 = (1722412381367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082F01AtanPositive.lo) = q11EdgeS000G009082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722412381369 : Int) * 1099511627776 = (1722412381369 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082F01AtanPositive.hi) = q11EdgeS000G009082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082F01 : EV := ⟨⟨((396514860365 : Rat) / 274877906944), ((1586059441465 : Rat) / 1099511627776)⟩, ⟨((2996368438151 : Rat) / 2199023255552), ((2996368438153 : Rat) / 2199023255552)⟩, ⟨((1722412381367 : Rat) / 1099511627776), ((1722412381369 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G009082F01AtU_exact : edge q11EdgeS000G009082F01U q11EdgeS000G009082Y = q11EdgeS000G009082F01 := by
  refine q11Edge082_exact q11EdgeS000G009082F01U q11EdgeS000G009082Y q11EdgeS000G009082F01LogArgument q11EdgeS000G009082F01AtanArgument q11EdgeS000G009082F01LogValue q11EdgeS000G009082F01AtanValue q11EdgeS000G009082F01
    q11EdgeS000G009082F01LogArgument_exact q11EdgeS000G009082F01AtanArgument_exact q11EdgeS000G009082F01LogValue_exact q11EdgeS000G009082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F01U = N3.frac (4883089582237383930389) (1250066367045031805000) := rfl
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
  have hInt18 : (0 : Int) * 1250066367045031805000 ≤ (4883089582237383930389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883089582237383930389 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082F01LogValue.lo = N3.frac (2996368438151) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G009082F01LogValue.hi = N3.frac (2996368438153) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2996368438151 : Int) * (2199023255552 : Int) = (2996368438151 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F01LogValue.lo) = N3.frac (2996368438151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996368438153 : Int) * (2199023255552 : Int) = (2996368438153 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F01LogValue.hi) = N3.frac (2996368438153) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082F01AtanValue.lo = N3.frac (1722412381367) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G009082F01AtanValue.hi = N3.frac (1722412381369) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2996368438151 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797345182599 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F01LogValue.lo) - (1 : Rat)) = N3.frac (797345182599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4883089582237383930389 : Int) * (797345182599 : Int) * (2748925012115427206018482831360000 : Int) = (3893507954596341516940085510101011 : Int) * 1250066367045031805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F01LogValue.lo) - (1 : Rat))) = N3.frac (3893507954596341516940085510101011) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (1722412381367 : Int) * (4295195331430355009403879424 : Int) = (112267458144014081059921875 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082F01AtanValue.lo) = N3.frac (112267458144014081059921875) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3893507954596341516940085510101011 : Int) * 4295195331430355009403879424 + (112267458144014081059921875 : Int) * 2748925012115427206018482831360000) * (2748925012115427206018482831360000 : Int) = (3965359127808510528818435510101011 : Int) * 2748925012115427206018482831360000 * 4295195331430355009403879424 := rfl
  have hBridge57 : ((q11EdgeS000G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F01AtanValue.lo)) = N3.frac (3965359127808510528818435510101011) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996368438153 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797345182601 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F01LogValue.hi) - (1 : Rat)) = N3.frac (797345182601) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4883089582237383930389 : Int) * (797345182601 : Int) * (2748925012115427206018482831360000 : Int) = (3893507954606107696104560277961789 : Int) * 1250066367045031805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F01LogValue.hi) - (1 : Rat))) = N3.frac (3893507954606107696104560277961789) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (1722412381369 : Int) * (4295195331430355009403879424 : Int) = (112267458144144441778828125 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082F01AtanValue.hi) = N3.frac (112267458144144441778828125) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3893507954606107696104560277961789 : Int) * 4295195331430355009403879424 + (112267458144144441778828125 : Int) * 2748925012115427206018482831360000) * (2748925012115427206018482831360000 : Int) = (3965359127818360138843010277961789 : Int) * 2748925012115427206018482831360000 * 4295195331430355009403879424 := rfl
  have hBridge77 : ((q11EdgeS000G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F01AtanValue.hi)) = N3.frac (3965359127818360138843010277961789) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748925012115427206018482831360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1586059441460 : Int) * 2748925012115427206018482831360000 ≤ (3965359127808510528818435510101011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1936831740229355725402522607681536 rfl
  have hInt80 : (3965359127808510528818435510101011 : Int) * 1099511627776 < ((1586059441460 : Int)+1) * 2748925012115427206018482831360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812093271886071480615960223678463 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F01AtanValue.lo))) = N3.frac (1586059441460) 1099511627776 := root129_rdn_cert (1586059441460 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748925012115427206018482831360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1586059441465 : Int)-1) * 2748925012115427206018482831360000 < (3965359127818360138843010277961789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1770892442846657274149939408011263 rfl
  have hInt84 : (3965359127818360138843010277961789 : Int) * 1099511627776 ≤ (1586059441465 : Int) * 2748925012115427206018482831360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978032569268769931868543423348736 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F01AtanValue.hi))) = N3.frac (1586059441465) 1099511627776 := root129_rup_cert (1586059441465 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082F01.g.lo = N3.frac (396514860365) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1586059441460 : Int) * 274877906944 = (396514860365 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F01AtanValue.lo))) = q11EdgeS000G009082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082F01.g.hi = N3.frac (1586059441465) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1586059441465 : Int) * 1099511627776 = (1586059441465 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F01AtanValue.hi))) = q11EdgeS000G009082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082F01.l.lo = N3.frac (2996368438151) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2996368438151 : Int) * 2199023255552 = (2996368438151 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F01LogValue.lo) = q11EdgeS000G009082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082F01.l.hi = N3.frac (2996368438153) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996368438153 : Int) * 2199023255552 = (2996368438153 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F01LogValue.hi) = q11EdgeS000G009082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082F01.a.lo = N3.frac (1722412381367) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722412381367 : Int) * 1099511627776 = (1722412381367 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G009082F01AtanValue.lo = q11EdgeS000G009082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082F01.a.hi = N3.frac (1722412381369) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722412381369 : Int) * 1099511627776 = (1722412381369 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G009082F01AtanValue.hi = q11EdgeS000G009082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082F01_exact : edge (q11EdgeS000G009082X + frequencyEdge 1) q11EdgeS000G009082Y = q11EdgeS000G009082F01 := by
  rw [q11EdgeS000G009082F01U_exact]
  exact q11EdgeS000G009082F01AtU_exact

end Li2Lean.P0.Q11Data
end
