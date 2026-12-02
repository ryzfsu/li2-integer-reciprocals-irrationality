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
def q11EdgeS000G009082F02U : Rat := ((6133155949282415735389 : Rat) / 1250066367045031805000)
def q11EdgeS000G009082F02LogArgument : Rat := ((37616036942494354207014894005917309666981321 : Rat) / 1562665922017164178753632733461558025000000)
def q11EdgeS000G009082F02AtanArgument : Rat := ((6133155949282415735389 : Rat) / 20857715025000000000)
theorem q11EdgeS000G009082F02U_exact : q11EdgeS000G009082X + frequencyEdge 2 = q11EdgeS000G009082F02U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007990031669836222889 : Int) * 2 + (5 : Int) * 1250066367045031805000) * (1250066367045031805000 : Int) = (6133155949282415735389 : Int) * 1250066367045031805000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G009082X + frequencyEdge 2) = N3.frac (6133155949282415735389) (1250066367045031805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082F02U = N3.frac (6133155949282415735389) (1250066367045031805000) := rfl
  have hInt9 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6133155949282415735389 : Int) * 1250066367045031805000 = (6133155949282415735389 : Int) * 1250066367045031805000 := rfl
  have hBridge12 : (q11EdgeS000G009082X + frequencyEdge 2) = q11EdgeS000G009082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G009082F02LogArgument_exact : q11EdgeS000G009082F02U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082F02LogArgument := by
  have hBridge1 : q11EdgeS000G009082F02U = N3.frac (6133155949282415735389) (1250066367045031805000) := rfl
  have hInt2 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6133155949282415735389 : Int) * (6133155949282415735389 : Int) * (1562665922017164178753632733461558025000000 : Int) = (37615601898218290096264269005917309666981321 : Int) * 1250066367045031805000 * 1250066367045031805000 := rfl
  have hBridge6 : (q11EdgeS000G009082F02U * q11EdgeS000G009082F02U) = N3.frac (37615601898218290096264269005917309666981321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F02U ^ 2) = (q11EdgeS000G009082F02U * q11EdgeS000G009082F02U) := pow_two q11EdgeS000G009082F02U
  have hBridge8 : (q11EdgeS000G009082F02U ^ 2) = N3.frac (37615601898218290096264269005917309666981321) (1562665922017164178753632733461558025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((37615601898218290096264269005917309666981321 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 1562665922017164178753632733461558025000000) * (1562665922017164178753632733461558025000000 : Int) = (37616036942494354207014894005917309666981321 : Int) * 1562665922017164178753632733461558025000000 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082F02U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (37616036942494354207014894005917309666981321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082F02LogArgument = N3.frac (37616036942494354207014894005917309666981321) (1562665922017164178753632733461558025000000) := rfl
  have hInt23 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37616036942494354207014894005917309666981321 : Int) * 1562665922017164178753632733461558025000000 = (37616036942494354207014894005917309666981321 : Int) * 1562665922017164178753632733461558025000000 := rfl
  have hBridge26 : ((q11EdgeS000G009082F02U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082F02AtanArgument_exact : q11EdgeS000G009082F02U / q11EdgeS000G009082Y = q11EdgeS000G009082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G009082F02U = N3.frac (6133155949282415735389) (1250066367045031805000) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6133155949282415735389 : Int) * 250013273409006361 * (20857715025000000000 : Int) = (6133155949282415735389 : Int) * 1250066367045031805000 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082F02U / q11EdgeS000G009082Y) = N3.frac (6133155949282415735389) (20857715025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082F02AtanArgument = N3.frac (6133155949282415735389) (20857715025000000000) := rfl
  have hInt10 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6133155949282415735389 : Int) * 20857715025000000000 = (6133155949282415735389 : Int) * 20857715025000000000 := rfl
  have hBridge13 : (q11EdgeS000G009082F02U / q11EdgeS000G009082Y) = q11EdgeS000G009082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082F02LogK : Int := 5
def q11EdgeS000G009082F02LogDown : Rat := ((103387196327 : Rat) / 137438953472)
def q11EdgeS000G009082F02LogUp : Rat := ((827097570617 : Rat) / 1099511627776)
def q11EdgeS000G009082F02LogY : Rat := ((-34051757145 : Rat) / 240826149799)
theorem q11EdgeS000G009082F02LogK_exact : logRed q11EdgeS000G009082F02LogArgument = q11EdgeS000G009082F02LogK := by
  have hBridge1 : q11EdgeS000G009082F02LogArgument = N3.frac (37616036942494354207014894005917309666981321) (1562665922017164178753632733461558025000000) := rfl
  have hInt2 : (1562665922017164178753632733461558025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (47992341628889673896348971068832724553081 : Int) * 37616036942494354207014894005917309666981321 + (-1155257608317700675896914050537591336897604 : Int) * 1562665922017164178753632733461558025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082F02LogArgument.num = (37616036942494354207014894005917309666981321 : Int) ∧ q11EdgeS000G009082F02LogArgument.den = (1562665922017164178753632733461558025000000 : Nat) := N3.canonical hInt2 (47992341628889673896348971068832724553081) (-1155257608317700675896914050537591336897604) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37616036942494354207014894005917309666981321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37616036942494354207014894005917309666981321 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37616036942494354207014894005917309666981321 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (37616036942494354207014894005917309666981321 : Int) * 1 * (25002654752274626860058123735384928400000000 : Int) = (37616036942494354207014894005917309666981321 : Int) * 1562665922017164178753632733461558025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G009082F02LogArgument / pow2z (4 : Int)) = N3.frac (37616036942494354207014894005917309666981321) (25002654752274626860058123735384928400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25002654752274626860058123735384928400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002654752274626860058123735384928399999999 rfl
  have hInt41 : (4 : Int) * 25002654752274626860058123735384928400000000 < (37616036942494354207014894005917309666981321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12837491818384555180812187076212215400943962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G009082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G009082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37616036942494354207014894005917309666981321 : Int) - (Nat.log2 1562665922017164178753632733461558025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G009082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G009082F02LogDown_exact : rdn (q11EdgeS000G009082F02LogArgument / pow2z q11EdgeS000G009082F02LogK) = q11EdgeS000G009082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G009082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G009082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F02LogArgument = N3.frac (37616036942494354207014894005917309666981321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50005309504549253720116247470769856800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37616036942494354207014894005917309666981321 : Int) * 1 * (50005309504549253720116247470769856800000000 : Int) = (37616036942494354207014894005917309666981321 : Int) * 1562665922017164178753632733461558025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F02LogArgument / pow2z q11EdgeS000G009082F02LogK) = N3.frac (37616036942494354207014894005917309666981321) (50005309504549253720116247470769856800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50005309504549253720116247470769856800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827097570616 : Int) * 50005309504549253720116247470769856800000000 ≤ (37616036942494354207014894005917309666981321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10255147820911094138243497475084944096772096 rfl
  have hInt18 : (37616036942494354207014894005917309666981321 : Int) * 1099511627776 < ((827097570616 : Int)+1) * 50005309504549253720116247470769856800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39750161683638159581872749995684912703227903 rfl
  have hBridge19 : (rdn (q11EdgeS000G009082F02LogArgument / pow2z q11EdgeS000G009082F02LogK)) = N3.frac (827097570616) 1099511627776 := root129_rdn_cert (827097570616 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082F02LogDown = N3.frac (103387196327) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827097570616 : Int) * 137438953472 = (103387196327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G009082F02LogArgument / pow2z q11EdgeS000G009082F02LogK)) = q11EdgeS000G009082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082F02LogUp_exact : rup (q11EdgeS000G009082F02LogArgument / pow2z q11EdgeS000G009082F02LogK) = q11EdgeS000G009082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G009082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G009082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F02LogArgument = N3.frac (37616036942494354207014894005917309666981321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50005309504549253720116247470769856800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37616036942494354207014894005917309666981321 : Int) * 1 * (50005309504549253720116247470769856800000000 : Int) = (37616036942494354207014894005917309666981321 : Int) * 1562665922017164178753632733461558025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F02LogArgument / pow2z q11EdgeS000G009082F02LogK) = N3.frac (37616036942494354207014894005917309666981321) (50005309504549253720116247470769856800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50005309504549253720116247470769856800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827097570617 : Int)-1) * 50005309504549253720116247470769856800000000 < (37616036942494354207014894005917309666981321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10255147820911094138243497475084944096772095 rfl
  have hInt18 : (37616036942494354207014894005917309666981321 : Int) * 1099511627776 ≤ (827097570617 : Int) * 50005309504549253720116247470769856800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39750161683638159581872749995684912703227904 rfl
  have hBridge19 : (rup (q11EdgeS000G009082F02LogArgument / pow2z q11EdgeS000G009082F02LogK)) = N3.frac (827097570617) 1099511627776 := root129_rup_cert (827097570617 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082F02LogUp = N3.frac (827097570617) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827097570617 : Int) * 1099511627776 = (827097570617 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G009082F02LogArgument / pow2z q11EdgeS000G009082F02LogK)) = q11EdgeS000G009082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082F02LogY_exact : logCoordinate q11EdgeS000G009082F02LogDown = q11EdgeS000G009082F02LogY := by
  have hBridge1 : q11EdgeS000G009082F02LogDown = N3.frac (103387196327) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((103387196327 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-34051757145 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082F02LogDown - (1 : Rat)) = N3.frac (-34051757145) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((103387196327 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (240826149799 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082F02LogDown + (1 : Rat)) = N3.frac (240826149799) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34051757145 : Int) * 137438953472 * (240826149799 : Int) = (-34051757145 : Int) * 137438953472 * (240826149799 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082F02LogDown - (1 : Rat)) / (q11EdgeS000G009082F02LogDown + (1 : Rat))) = N3.frac (-34051757145) (240826149799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082F02LogDown = ((q11EdgeS000G009082F02LogDown - (1 : Rat)) / (q11EdgeS000G009082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082F02LogDown = N3.frac (-34051757145) (240826149799) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082F02LogY = N3.frac (-34051757145) (240826149799) := rfl
  have hInt23 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34051757145 : Int) * 240826149799 = (-34051757145 : Int) * 240826149799 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082F02LogDown = q11EdgeS000G009082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082F02LogH0 : Rat := ((7266892532172187603657621622431118331259596721615760257902088582968304600867062205807161255830703842596079058874436 : Rat) / 7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011)
def q11EdgeS000G009082F02LogH1 : Rat := ((125972321031135331726449081240797137492928040939401996908227472962432543063200193467904654251 : Rat) / 373373146359235425067181899767368328758705186555951958432673916814564316629493043113677412833)
def q11EdgeS000G009082F02LogH2 : Rat := ((2177054227187177602127144092607706655506937594801202954112346206962336 : Rat) / 10729625014250352654194183484952111038400062093369997446166589203566055)
def q11EdgeS000G009082F02LogH3 : Rat := ((37585235884345090443745936713236658600083847511 : Rat) / 259003298490983118284474365170421557169708341677)
def q11EdgeS000G009082F02LogH4 : Rat := ((648405278179072792103636 : Rat) / 5741726208274028386299699)
def q11EdgeS000G009082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082F02LogP1 : Rat := ((1159522164662058551025 : Rat) / 57997234427010387740401)
def q11EdgeS000G009082F02LogP2 : Rat := ((1344491650342586023996746361185322528550625 : Rat) / 3363679201181598938759407339875604638567640801)
def q11EdgeS000G009082F02LogP3 : Rat := ((1558967868775298881791886717579432558543768418302015980858140625 : Rat) / 195084091168188230076257881544583837061819310788545408112119803701201)
def q11EdgeS000G009082F02LogP4 : Rat := ((1807657797840930597458015403400999758016309560155606578751402585639647218263187890625 : Rat) / 11314337768461679547490360599011161477536520804725816922202239903471645958469486154959921601)
def q11EdgeS000G009082F02LogP5 : Rat := ((2096019282720765676525939804487501425426344365314170652640938709194190216252135254591593404464513681640625 : Rat) / 656200299943849606285497732755870257619189698368376034467163156186309391482239881412322183732195744951150500302001)
def q11EdgeS000G009082F02LogP6 : Rat := ((2430380815873797514220851667712402126548806427518681338378086658263252607181243259944855393270049972849267264410780332275390625 : Rat) / 38057802626917976990938539741605883899875969884599109409183317786508595784972558608468115324858842635470960704077755652011845458488842401)
theorem q11EdgeS000G009082F02LogH6_exact : hsum (q11EdgeS000G009082F02LogY ^ 2) 6 0 = q11EdgeS000G009082F02LogH6 := by
  have hBridge1 : q11EdgeS000G009082F02LogY = N3.frac (-34051757145) (240826149799) := rfl
  have hInt2 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34051757145 : Int) * (-34051757145 : Int) * (57997234427010387740401 : Int) = (1159522164662058551025 : Int) * 240826149799 * 240826149799 := rfl
  have hBridge6 : (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) = N3.frac (1159522164662058551025) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F02LogY ^ 2) = (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) := pow_two q11EdgeS000G009082F02LogY
  have hBridge8 : (q11EdgeS000G009082F02LogY ^ 2) = N3.frac (1159522164662058551025) (57997234427010387740401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082F02LogH5_exact : hsum (q11EdgeS000G009082F02LogY ^ 2) 5 1 = q11EdgeS000G009082F02LogH5 := by
  have hBridge1 : q11EdgeS000G009082F02LogY = N3.frac (-34051757145) (240826149799) := rfl
  have hInt2 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34051757145 : Int) * (-34051757145 : Int) * (57997234427010387740401 : Int) = (1159522164662058551025 : Int) * 240826149799 * 240826149799 := rfl
  have hBridge6 : (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) = N3.frac (1159522164662058551025) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F02LogY ^ 2) = (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) := pow_two q11EdgeS000G009082F02LogY
  have hBridge8 : (q11EdgeS000G009082F02LogY ^ 2) = N3.frac (1159522164662058551025) (57997234427010387740401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159522164662058551025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57997234427010387740401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH6)) = q11EdgeS000G009082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F02LogY ^ 2) 5 0 q11EdgeS000G009082F02LogH6 q11EdgeS000G009082F02LogH5 q11EdgeS000G009082F02LogH6_exact hBridge32
theorem q11EdgeS000G009082F02LogH4_exact : hsum (q11EdgeS000G009082F02LogY ^ 2) 4 2 = q11EdgeS000G009082F02LogH4 := by
  have hBridge1 : q11EdgeS000G009082F02LogY = N3.frac (-34051757145) (240826149799) := rfl
  have hInt2 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34051757145 : Int) * (-34051757145 : Int) * (57997234427010387740401 : Int) = (1159522164662058551025 : Int) * 240826149799 * 240826149799 := rfl
  have hBridge6 : (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) = N3.frac (1159522164662058551025) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F02LogY ^ 2) = (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) := pow_two q11EdgeS000G009082F02LogY
  have hBridge8 : (q11EdgeS000G009082F02LogY ^ 2) = N3.frac (1159522164662058551025) (57997234427010387740401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F02LogH4 = N3.frac (648405278179072792103636) (5741726208274028386299699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637969578697114265144411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159522164662058551025 : Int) * (1 : Int) * (637969578697114265144411 : Int) = (1159522164662058551025 : Int) * 57997234427010387740401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH5) = N3.frac (1159522164662058551025) (637969578697114265144411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (637969578697114265144411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5741726208274028386299699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 637969578697114265144411 + (1159522164662058551025 : Int) * 9) * (5741726208274028386299699 : Int) = (648405278179072792103636 : Int) * 9 * 637969578697114265144411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH5)) = N3.frac (648405278179072792103636) (5741726208274028386299699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5741726208274028386299699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5741726208274028386299699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (648405278179072792103636 : Int) * 5741726208274028386299699 = (648405278179072792103636 : Int) * 5741726208274028386299699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH5)) = q11EdgeS000G009082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F02LogY ^ 2) 4 1 q11EdgeS000G009082F02LogH5 q11EdgeS000G009082F02LogH4 q11EdgeS000G009082F02LogH5_exact hBridge32
theorem q11EdgeS000G009082F02LogH3_exact : hsum (q11EdgeS000G009082F02LogY ^ 2) 3 3 = q11EdgeS000G009082F02LogH3 := by
  have hBridge1 : q11EdgeS000G009082F02LogY = N3.frac (-34051757145) (240826149799) := rfl
  have hInt2 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34051757145 : Int) * (-34051757145 : Int) * (57997234427010387740401 : Int) = (1159522164662058551025 : Int) * 240826149799 * 240826149799 := rfl
  have hBridge6 : (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) = N3.frac (1159522164662058551025) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F02LogY ^ 2) = (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) := pow_two q11EdgeS000G009082F02LogY
  have hBridge8 : (q11EdgeS000G009082F02LogY ^ 2) = N3.frac (1159522164662058551025) (57997234427010387740401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F02LogH3 = N3.frac (37585235884345090443745936713236658600083847511) (259003298490983118284474365170421557169708341677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F02LogH4 = N3.frac (648405278179072792103636) (5741726208274028386299699) := rfl
  have hInt19 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5741726208274028386299699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37000471212997588326353480738631651024244048811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159522164662058551025 : Int) * (648405278179072792103636 : Int) * (37000471212997588326353480738631651024244048811 : Int) = (83537810192500302484636567800715367977114100 : Int) * 57997234427010387740401 * 5741726208274028386299699 := rfl
  have hBridge23 : ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH4) = N3.frac (83537810192500302484636567800715367977114100) (37000471212997588326353480738631651024244048811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37000471212997588326353480738631651024244048811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259003298490983118284474365170421557169708341677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37000471212997588326353480738631651024244048811 + (83537810192500302484636567800715367977114100 : Int) * 7) * (259003298490983118284474365170421557169708341677 : Int) = (37585235884345090443745936713236658600083847511 : Int) * 7 * 37000471212997588326353480738631651024244048811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH4)) = N3.frac (37585235884345090443745936713236658600083847511) (259003298490983118284474365170421557169708341677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259003298490983118284474365170421557169708341677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259003298490983118284474365170421557169708341677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37585235884345090443745936713236658600083847511 : Int) * 259003298490983118284474365170421557169708341677 = (37585235884345090443745936713236658600083847511 : Int) * 259003298490983118284474365170421557169708341677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH4)) = q11EdgeS000G009082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F02LogY ^ 2) 3 2 q11EdgeS000G009082F02LogH4 q11EdgeS000G009082F02LogH3 q11EdgeS000G009082F02LogH4_exact hBridge32
theorem q11EdgeS000G009082F02LogH2_exact : hsum (q11EdgeS000G009082F02LogY ^ 2) 2 4 = q11EdgeS000G009082F02LogH2 := by
  have hBridge1 : q11EdgeS000G009082F02LogY = N3.frac (-34051757145) (240826149799) := rfl
  have hInt2 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34051757145 : Int) * (-34051757145 : Int) * (57997234427010387740401 : Int) = (1159522164662058551025 : Int) * 240826149799 * 240826149799 := rfl
  have hBridge6 : (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) = N3.frac (1159522164662058551025) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F02LogY ^ 2) = (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) := pow_two q11EdgeS000G009082F02LogY
  have hBridge8 : (q11EdgeS000G009082F02LogY ^ 2) = N3.frac (1159522164662058551025) (57997234427010387740401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F02LogH2 = N3.frac (2177054227187177602127144092607706655506937594801202954112346206962336) (10729625014250352654194183484952111038400062093369997446166589203566055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F02LogH3 = N3.frac (37585235884345090443745936713236658600083847511) (259003298490983118284474365170421557169708341677) := rfl
  have hInt19 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (259003298490983118284474365170421557169708341677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2145925002850070530838836696990422207680012418673999489233317840713211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159522164662058551025 : Int) * (37585235884345090443745936713236658600083847511 : Int) * (2145925002850070530838836696990422207680012418673999489233317840713211 : Int) = (6225844867421414257661479123456889565385035225440692975805673249825 : Int) * 57997234427010387740401 * 259003298490983118284474365170421557169708341677 := rfl
  have hBridge23 : ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH3) = N3.frac (6225844867421414257661479123456889565385035225440692975805673249825) (2145925002850070530838836696990422207680012418673999489233317840713211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2145925002850070530838836696990422207680012418673999489233317840713211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10729625014250352654194183484952111038400062093369997446166589203566055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2145925002850070530838836696990422207680012418673999489233317840713211 + (6225844867421414257661479123456889565385035225440692975805673249825 : Int) * 5) * (10729625014250352654194183484952111038400062093369997446166589203566055 : Int) = (2177054227187177602127144092607706655506937594801202954112346206962336 : Int) * 5 * 2145925002850070530838836696990422207680012418673999489233317840713211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH3)) = N3.frac (2177054227187177602127144092607706655506937594801202954112346206962336) (10729625014250352654194183484952111038400062093369997446166589203566055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10729625014250352654194183484952111038400062093369997446166589203566055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10729625014250352654194183484952111038400062093369997446166589203566055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2177054227187177602127144092607706655506937594801202954112346206962336 : Int) * 10729625014250352654194183484952111038400062093369997446166589203566055 = (2177054227187177602127144092607706655506937594801202954112346206962336 : Int) * 10729625014250352654194183484952111038400062093369997446166589203566055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH3)) = q11EdgeS000G009082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F02LogY ^ 2) 2 3 q11EdgeS000G009082F02LogH3 q11EdgeS000G009082F02LogH2 q11EdgeS000G009082F02LogH3_exact hBridge32
theorem q11EdgeS000G009082F02LogH1_exact : hsum (q11EdgeS000G009082F02LogY ^ 2) 1 5 = q11EdgeS000G009082F02LogH1 := by
  have hBridge1 : q11EdgeS000G009082F02LogY = N3.frac (-34051757145) (240826149799) := rfl
  have hInt2 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34051757145 : Int) * (-34051757145 : Int) * (57997234427010387740401 : Int) = (1159522164662058551025 : Int) * 240826149799 * 240826149799 := rfl
  have hBridge6 : (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) = N3.frac (1159522164662058551025) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F02LogY ^ 2) = (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) := pow_two q11EdgeS000G009082F02LogY
  have hBridge8 : (q11EdgeS000G009082F02LogY ^ 2) = N3.frac (1159522164662058551025) (57997234427010387740401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F02LogH1 = N3.frac (125972321031135331726449081240797137492928040939401996908227472962432543063200193467904654251) (373373146359235425067181899767368328758705186555951958432673916814564316629493043113677412833) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F02LogH2 = N3.frac (2177054227187177602127144092607706655506937594801202954112346206962336) (10729625014250352654194183484952111038400062093369997446166589203566055) := rfl
  have hInt19 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10729625014250352654194183484952111038400062093369997446166589203566055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124457715453078475022393966589122776252901728851983986144224638938188105543164347704559137611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159522164662058551025 : Int) * (2177054227187177602127144092607706655506937594801202954112346206962336 : Int) * (124457715453078475022393966589122776252901728851983986144224638938188105543164347704559137611 : Int) = (504868526018952234685038217224787080008770695806003588000944674748145840011948587781838880 : Int) * 57997234427010387740401 * 10729625014250352654194183484952111038400062093369997446166589203566055 := rfl
  have hBridge23 : ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH2) = N3.frac (504868526018952234685038217224787080008770695806003588000944674748145840011948587781838880) (124457715453078475022393966589122776252901728851983986144224638938188105543164347704559137611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124457715453078475022393966589122776252901728851983986144224638938188105543164347704559137611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (373373146359235425067181899767368328758705186555951958432673916814564316629493043113677412833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124457715453078475022393966589122776252901728851983986144224638938188105543164347704559137611 + (504868526018952234685038217224787080008770695806003588000944674748145840011948587781838880 : Int) * 3) * (373373146359235425067181899767368328758705186555951958432673916814564316629493043113677412833 : Int) = (125972321031135331726449081240797137492928040939401996908227472962432543063200193467904654251 : Int) * 3 * 124457715453078475022393966589122776252901728851983986144224638938188105543164347704559137611 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH2)) = N3.frac (125972321031135331726449081240797137492928040939401996908227472962432543063200193467904654251) (373373146359235425067181899767368328758705186555951958432673916814564316629493043113677412833) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (373373146359235425067181899767368328758705186555951958432673916814564316629493043113677412833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (373373146359235425067181899767368328758705186555951958432673916814564316629493043113677412833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125972321031135331726449081240797137492928040939401996908227472962432543063200193467904654251 : Int) * 373373146359235425067181899767368328758705186555951958432673916814564316629493043113677412833 = (125972321031135331726449081240797137492928040939401996908227472962432543063200193467904654251 : Int) * 373373146359235425067181899767368328758705186555951958432673916814564316629493043113677412833 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH2)) = q11EdgeS000G009082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F02LogY ^ 2) 1 4 q11EdgeS000G009082F02LogH2 q11EdgeS000G009082F02LogH1 q11EdgeS000G009082F02LogH2_exact hBridge32
theorem q11EdgeS000G009082F02LogH0_exact : hsum (q11EdgeS000G009082F02LogY ^ 2) 0 6 = q11EdgeS000G009082F02LogH0 := by
  have hBridge1 : q11EdgeS000G009082F02LogY = N3.frac (-34051757145) (240826149799) := rfl
  have hInt2 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34051757145 : Int) * (-34051757145 : Int) * (57997234427010387740401 : Int) = (1159522164662058551025 : Int) * 240826149799 * 240826149799 := rfl
  have hBridge6 : (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) = N3.frac (1159522164662058551025) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F02LogY ^ 2) = (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) := pow_two q11EdgeS000G009082F02LogY
  have hBridge8 : (q11EdgeS000G009082F02LogY ^ 2) = N3.frac (1159522164662058551025) (57997234427010387740401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082F02LogH0 = N3.frac (7266892532172187603657621622431118331259596721615760257902088582968304600867062205807161255830703842596079058874436) (7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082F02LogH1 = N3.frac (125972321031135331726449081240797137492928040939401996908227472962432543063200193467904654251) (373373146359235425067181899767368328758705186555951958432673916814564316629493043113677412833) := rfl
  have hInt19 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (373373146359235425067181899767368328758705186555951958432673916814564316629493043113677412833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1159522164662058551025 : Int) * (125972321031135331726449081240797137492928040939401996908227472962432543063200193467904654251 : Int) * (7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011 : Int) = (48689232789841934517146562116545497448510039563623878763293864918901294562423510271617234776550648133423555552425 : Int) * 57997234427010387740401 * 373373146359235425067181899767368328758705186555951958432673916814564316629493043113677412833 := rfl
  have hBridge23 : ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH1) = N3.frac (48689232789841934517146562116545497448510039563623878763293864918901294562423510271617234776550648133423555552425) (7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011 + (48689232789841934517146562116545497448510039563623878763293864918901294562423510271617234776550648133423555552425 : Int) * 1) * (7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011 : Int) = (7266892532172187603657621622431118331259596721615760257902088582968304600867062205807161255830703842596079058874436 : Int) * 1 * 7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH1)) = N3.frac (7266892532172187603657621622431118331259596721615760257902088582968304600867062205807161255830703842596079058874436) (7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7266892532172187603657621622431118331259596721615760257902088582968304600867062205807161255830703842596079058874436 : Int) * 7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011 = (7266892532172187603657621622431118331259596721615760257902088582968304600867062205807161255830703842596079058874436 : Int) * 7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082F02LogY ^ 2) * q11EdgeS000G009082F02LogH1)) = q11EdgeS000G009082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082F02LogY ^ 2) 0 5 q11EdgeS000G009082F02LogH1 q11EdgeS000G009082F02LogH0 q11EdgeS000G009082F02LogH1_exact hBridge32
theorem q11EdgeS000G009082F02LogP0_exact : (q11EdgeS000G009082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082F02LogP0 := by
  have hBridge1 : q11EdgeS000G009082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082F02LogP1_exact : (q11EdgeS000G009082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082F02LogP1 := by
  have hBridge1 : q11EdgeS000G009082F02LogP1 = N3.frac (1159522164662058551025) (57997234427010387740401) := rfl
  have hBridge2 : q11EdgeS000G009082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082F02LogY = N3.frac (-34051757145) (240826149799) := rfl
  have hInt4 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34051757145 : Int) * (-34051757145 : Int) * (57997234427010387740401 : Int) = (1159522164662058551025 : Int) * 240826149799 * 240826149799 := rfl
  have hBridge8 : (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) = N3.frac (1159522164662058551025) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F02LogY ^ 2) = (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) := pow_two q11EdgeS000G009082F02LogY
  have hBridge10 : (q11EdgeS000G009082F02LogY ^ 2) = N3.frac (1159522164662058551025) (57997234427010387740401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1159522164662058551025 : Int) * (57997234427010387740401 : Int) = (1159522164662058551025 : Int) * 1 * 57997234427010387740401 := rfl
  have hBridge15 : (q11EdgeS000G009082F02LogP0 * (q11EdgeS000G009082F02LogY ^ 2)) = N3.frac (1159522164662058551025) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1159522164662058551025 : Int) * 57997234427010387740401 = (1159522164662058551025 : Int) * 57997234427010387740401 := rfl
  have hBridge19 : (q11EdgeS000G009082F02LogP0 * (q11EdgeS000G009082F02LogY ^ 2)) = q11EdgeS000G009082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F02LogY ^ 2) 0 q11EdgeS000G009082F02LogP0 q11EdgeS000G009082F02LogP1 q11EdgeS000G009082F02LogP0_exact hBridge19
theorem q11EdgeS000G009082F02LogP2_exact : (q11EdgeS000G009082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082F02LogP2 := by
  have hBridge1 : q11EdgeS000G009082F02LogP2 = N3.frac (1344491650342586023996746361185322528550625) (3363679201181598938759407339875604638567640801) := rfl
  have hBridge2 : q11EdgeS000G009082F02LogP1 = N3.frac (1159522164662058551025) (57997234427010387740401) := rfl
  have hBridge3 : q11EdgeS000G009082F02LogY = N3.frac (-34051757145) (240826149799) := rfl
  have hInt4 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34051757145 : Int) * (-34051757145 : Int) * (57997234427010387740401 : Int) = (1159522164662058551025 : Int) * 240826149799 * 240826149799 := rfl
  have hBridge8 : (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) = N3.frac (1159522164662058551025) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F02LogY ^ 2) = (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) := pow_two q11EdgeS000G009082F02LogY
  have hBridge10 : (q11EdgeS000G009082F02LogY ^ 2) = N3.frac (1159522164662058551025) (57997234427010387740401) := hBridge9.trans hBridge8
  have hInt11 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3363679201181598938759407339875604638567640801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1159522164662058551025 : Int) * (1159522164662058551025 : Int) * (3363679201181598938759407339875604638567640801 : Int) = (1344491650342586023996746361185322528550625 : Int) * 57997234427010387740401 * 57997234427010387740401 := rfl
  have hBridge15 : (q11EdgeS000G009082F02LogP1 * (q11EdgeS000G009082F02LogY ^ 2)) = N3.frac (1344491650342586023996746361185322528550625) (3363679201181598938759407339875604638567640801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3363679201181598938759407339875604638567640801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3363679201181598938759407339875604638567640801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1344491650342586023996746361185322528550625 : Int) * 3363679201181598938759407339875604638567640801 = (1344491650342586023996746361185322528550625 : Int) * 3363679201181598938759407339875604638567640801 := rfl
  have hBridge19 : (q11EdgeS000G009082F02LogP1 * (q11EdgeS000G009082F02LogY ^ 2)) = q11EdgeS000G009082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F02LogY ^ 2) 1 q11EdgeS000G009082F02LogP1 q11EdgeS000G009082F02LogP2 q11EdgeS000G009082F02LogP1_exact hBridge19
theorem q11EdgeS000G009082F02LogP3_exact : (q11EdgeS000G009082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082F02LogP3 := by
  have hBridge1 : q11EdgeS000G009082F02LogP3 = N3.frac (1558967868775298881791886717579432558543768418302015980858140625) (195084091168188230076257881544583837061819310788545408112119803701201) := rfl
  have hBridge2 : q11EdgeS000G009082F02LogP2 = N3.frac (1344491650342586023996746361185322528550625) (3363679201181598938759407339875604638567640801) := rfl
  have hBridge3 : q11EdgeS000G009082F02LogY = N3.frac (-34051757145) (240826149799) := rfl
  have hInt4 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34051757145 : Int) * (-34051757145 : Int) * (57997234427010387740401 : Int) = (1159522164662058551025 : Int) * 240826149799 * 240826149799 := rfl
  have hBridge8 : (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) = N3.frac (1159522164662058551025) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F02LogY ^ 2) = (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) := pow_two q11EdgeS000G009082F02LogY
  have hBridge10 : (q11EdgeS000G009082F02LogY ^ 2) = N3.frac (1159522164662058551025) (57997234427010387740401) := hBridge9.trans hBridge8
  have hInt11 : (3363679201181598938759407339875604638567640801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195084091168188230076257881544583837061819310788545408112119803701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1344491650342586023996746361185322528550625 : Int) * (1159522164662058551025 : Int) * (195084091168188230076257881544583837061819310788545408112119803701201 : Int) = (1558967868775298881791886717579432558543768418302015980858140625 : Int) * 3363679201181598938759407339875604638567640801 * 57997234427010387740401 := rfl
  have hBridge15 : (q11EdgeS000G009082F02LogP2 * (q11EdgeS000G009082F02LogY ^ 2)) = N3.frac (1558967868775298881791886717579432558543768418302015980858140625) (195084091168188230076257881544583837061819310788545408112119803701201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (195084091168188230076257881544583837061819310788545408112119803701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (195084091168188230076257881544583837061819310788545408112119803701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1558967868775298881791886717579432558543768418302015980858140625 : Int) * 195084091168188230076257881544583837061819310788545408112119803701201 = (1558967868775298881791886717579432558543768418302015980858140625 : Int) * 195084091168188230076257881544583837061819310788545408112119803701201 := rfl
  have hBridge19 : (q11EdgeS000G009082F02LogP2 * (q11EdgeS000G009082F02LogY ^ 2)) = q11EdgeS000G009082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F02LogY ^ 2) 2 q11EdgeS000G009082F02LogP2 q11EdgeS000G009082F02LogP3 q11EdgeS000G009082F02LogP2_exact hBridge19
theorem q11EdgeS000G009082F02LogP4_exact : (q11EdgeS000G009082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082F02LogP4 := by
  have hBridge1 : q11EdgeS000G009082F02LogP4 = N3.frac (1807657797840930597458015403400999758016309560155606578751402585639647218263187890625) (11314337768461679547490360599011161477536520804725816922202239903471645958469486154959921601) := rfl
  have hBridge2 : q11EdgeS000G009082F02LogP3 = N3.frac (1558967868775298881791886717579432558543768418302015980858140625) (195084091168188230076257881544583837061819310788545408112119803701201) := rfl
  have hBridge3 : q11EdgeS000G009082F02LogY = N3.frac (-34051757145) (240826149799) := rfl
  have hInt4 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34051757145 : Int) * (-34051757145 : Int) * (57997234427010387740401 : Int) = (1159522164662058551025 : Int) * 240826149799 * 240826149799 := rfl
  have hBridge8 : (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) = N3.frac (1159522164662058551025) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F02LogY ^ 2) = (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) := pow_two q11EdgeS000G009082F02LogY
  have hBridge10 : (q11EdgeS000G009082F02LogY ^ 2) = N3.frac (1159522164662058551025) (57997234427010387740401) := hBridge9.trans hBridge8
  have hInt11 : (195084091168188230076257881544583837061819310788545408112119803701201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11314337768461679547490360599011161477536520804725816922202239903471645958469486154959921601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1558967868775298881791886717579432558543768418302015980858140625 : Int) * (1159522164662058551025 : Int) * (11314337768461679547490360599011161477536520804725816922202239903471645958469486154959921601 : Int) = (1807657797840930597458015403400999758016309560155606578751402585639647218263187890625 : Int) * 195084091168188230076257881544583837061819310788545408112119803701201 * 57997234427010387740401 := rfl
  have hBridge15 : (q11EdgeS000G009082F02LogP3 * (q11EdgeS000G009082F02LogY ^ 2)) = N3.frac (1807657797840930597458015403400999758016309560155606578751402585639647218263187890625) (11314337768461679547490360599011161477536520804725816922202239903471645958469486154959921601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11314337768461679547490360599011161477536520804725816922202239903471645958469486154959921601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11314337768461679547490360599011161477536520804725816922202239903471645958469486154959921601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1807657797840930597458015403400999758016309560155606578751402585639647218263187890625 : Int) * 11314337768461679547490360599011161477536520804725816922202239903471645958469486154959921601 = (1807657797840930597458015403400999758016309560155606578751402585639647218263187890625 : Int) * 11314337768461679547490360599011161477536520804725816922202239903471645958469486154959921601 := rfl
  have hBridge19 : (q11EdgeS000G009082F02LogP3 * (q11EdgeS000G009082F02LogY ^ 2)) = q11EdgeS000G009082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F02LogY ^ 2) 3 q11EdgeS000G009082F02LogP3 q11EdgeS000G009082F02LogP4 q11EdgeS000G009082F02LogP3_exact hBridge19
theorem q11EdgeS000G009082F02LogP5_exact : (q11EdgeS000G009082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082F02LogP5 := by
  have hBridge1 : q11EdgeS000G009082F02LogP5 = N3.frac (2096019282720765676525939804487501425426344365314170652640938709194190216252135254591593404464513681640625) (656200299943849606285497732755870257619189698368376034467163156186309391482239881412322183732195744951150500302001) := rfl
  have hBridge2 : q11EdgeS000G009082F02LogP4 = N3.frac (1807657797840930597458015403400999758016309560155606578751402585639647218263187890625) (11314337768461679547490360599011161477536520804725816922202239903471645958469486154959921601) := rfl
  have hBridge3 : q11EdgeS000G009082F02LogY = N3.frac (-34051757145) (240826149799) := rfl
  have hInt4 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34051757145 : Int) * (-34051757145 : Int) * (57997234427010387740401 : Int) = (1159522164662058551025 : Int) * 240826149799 * 240826149799 := rfl
  have hBridge8 : (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) = N3.frac (1159522164662058551025) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F02LogY ^ 2) = (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) := pow_two q11EdgeS000G009082F02LogY
  have hBridge10 : (q11EdgeS000G009082F02LogY ^ 2) = N3.frac (1159522164662058551025) (57997234427010387740401) := hBridge9.trans hBridge8
  have hInt11 : (11314337768461679547490360599011161477536520804725816922202239903471645958469486154959921601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (656200299943849606285497732755870257619189698368376034467163156186309391482239881412322183732195744951150500302001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1807657797840930597458015403400999758016309560155606578751402585639647218263187890625 : Int) * (1159522164662058551025 : Int) * (656200299943849606285497732755870257619189698368376034467163156186309391482239881412322183732195744951150500302001 : Int) = (2096019282720765676525939804487501425426344365314170652640938709194190216252135254591593404464513681640625 : Int) * 11314337768461679547490360599011161477536520804725816922202239903471645958469486154959921601 * 57997234427010387740401 := rfl
  have hBridge15 : (q11EdgeS000G009082F02LogP4 * (q11EdgeS000G009082F02LogY ^ 2)) = N3.frac (2096019282720765676525939804487501425426344365314170652640938709194190216252135254591593404464513681640625) (656200299943849606285497732755870257619189698368376034467163156186309391482239881412322183732195744951150500302001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (656200299943849606285497732755870257619189698368376034467163156186309391482239881412322183732195744951150500302001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (656200299943849606285497732755870257619189698368376034467163156186309391482239881412322183732195744951150500302001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2096019282720765676525939804487501425426344365314170652640938709194190216252135254591593404464513681640625 : Int) * 656200299943849606285497732755870257619189698368376034467163156186309391482239881412322183732195744951150500302001 = (2096019282720765676525939804487501425426344365314170652640938709194190216252135254591593404464513681640625 : Int) * 656200299943849606285497732755870257619189698368376034467163156186309391482239881412322183732195744951150500302001 := rfl
  have hBridge19 : (q11EdgeS000G009082F02LogP4 * (q11EdgeS000G009082F02LogY ^ 2)) = q11EdgeS000G009082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F02LogY ^ 2) 4 q11EdgeS000G009082F02LogP4 q11EdgeS000G009082F02LogP5 q11EdgeS000G009082F02LogP4_exact hBridge19
theorem q11EdgeS000G009082F02LogP6_exact : (q11EdgeS000G009082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082F02LogP6 := by
  have hBridge1 : q11EdgeS000G009082F02LogP6 = N3.frac (2430380815873797514220851667712402126548806427518681338378086658263252607181243259944855393270049972849267264410780332275390625) (38057802626917976990938539741605883899875969884599109409183317786508595784972558608468115324858842635470960704077755652011845458488842401) := rfl
  have hBridge2 : q11EdgeS000G009082F02LogP5 = N3.frac (2096019282720765676525939804487501425426344365314170652640938709194190216252135254591593404464513681640625) (656200299943849606285497732755870257619189698368376034467163156186309391482239881412322183732195744951150500302001) := rfl
  have hBridge3 : q11EdgeS000G009082F02LogY = N3.frac (-34051757145) (240826149799) := rfl
  have hInt4 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34051757145 : Int) * (-34051757145 : Int) * (57997234427010387740401 : Int) = (1159522164662058551025 : Int) * 240826149799 * 240826149799 := rfl
  have hBridge8 : (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) = N3.frac (1159522164662058551025) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F02LogY ^ 2) = (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) := pow_two q11EdgeS000G009082F02LogY
  have hBridge10 : (q11EdgeS000G009082F02LogY ^ 2) = N3.frac (1159522164662058551025) (57997234427010387740401) := hBridge9.trans hBridge8
  have hInt11 : (656200299943849606285497732755870257619189698368376034467163156186309391482239881412322183732195744951150500302001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38057802626917976990938539741605883899875969884599109409183317786508595784972558608468115324858842635470960704077755652011845458488842401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2096019282720765676525939804487501425426344365314170652640938709194190216252135254591593404464513681640625 : Int) * (1159522164662058551025 : Int) * (38057802626917976990938539741605883899875969884599109409183317786508595784972558608468115324858842635470960704077755652011845458488842401 : Int) = (2430380815873797514220851667712402126548806427518681338378086658263252607181243259944855393270049972849267264410780332275390625 : Int) * 656200299943849606285497732755870257619189698368376034467163156186309391482239881412322183732195744951150500302001 * 57997234427010387740401 := rfl
  have hBridge15 : (q11EdgeS000G009082F02LogP5 * (q11EdgeS000G009082F02LogY ^ 2)) = N3.frac (2430380815873797514220851667712402126548806427518681338378086658263252607181243259944855393270049972849267264410780332275390625) (38057802626917976990938539741605883899875969884599109409183317786508595784972558608468115324858842635470960704077755652011845458488842401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38057802626917976990938539741605883899875969884599109409183317786508595784972558608468115324858842635470960704077755652011845458488842401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38057802626917976990938539741605883899875969884599109409183317786508595784972558608468115324858842635470960704077755652011845458488842401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2430380815873797514220851667712402126548806427518681338378086658263252607181243259944855393270049972849267264410780332275390625 : Int) * 38057802626917976990938539741605883899875969884599109409183317786508595784972558608468115324858842635470960704077755652011845458488842401 = (2430380815873797514220851667712402126548806427518681338378086658263252607181243259944855393270049972849267264410780332275390625 : Int) * 38057802626917976990938539741605883899875969884599109409183317786508595784972558608468115324858842635470960704077755652011845458488842401 := rfl
  have hBridge19 : (q11EdgeS000G009082F02LogP5 * (q11EdgeS000G009082F02LogY ^ 2)) = q11EdgeS000G009082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F02LogY ^ 2) 5 q11EdgeS000G009082F02LogP5 q11EdgeS000G009082F02LogP6 q11EdgeS000G009082F02LogP5_exact hBridge19
def q11EdgeS000G009082F02LogPositive : QI := ⟨((3497587375267 : Rat) / 1099511627776), ((1748793687655 : Rat) / 549755813888)⟩
theorem q11EdgeS000G009082F02LogPositive_exact : logPos q11EdgeS000G009082F02LogArgument q11EdgeS000G009082F02LogK = q11EdgeS000G009082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082F02LogArgument q11EdgeS000G009082F02LogK q11EdgeS000G009082F02LogDown q11EdgeS000G009082F02LogUp q11EdgeS000G009082F02LogY q11EdgeS000G009082F02LogH0 q11EdgeS000G009082F02LogP6 q11EdgeS000G009082F02LogPositive
    q11EdgeS000G009082F02LogDown_exact q11EdgeS000G009082F02LogUp_exact q11EdgeS000G009082F02LogY_exact q11EdgeS000G009082F02LogH0_exact q11EdgeS000G009082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F02LogDown = N3.frac (103387196327) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G009082F02LogUp = N3.frac (827097570617) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082F02LogY = N3.frac (-34051757145) (240826149799) := rfl
  have hBridge7 : q11EdgeS000G009082F02LogH0 = N3.frac (7266892532172187603657621622431118331259596721615760257902088582968304600867062205807161255830703842596079058874436) (7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011) := rfl
  have hBridge8 : q11EdgeS000G009082F02LogP6 = N3.frac (2430380815873797514220851667712402126548806427518681338378086658263252607181243259944855393270049972849267264410780332275390625) (38057802626917976990938539741605883899875969884599109409183317786508595784972558608468115324858842635470960704077755652011845458488842401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (103387196327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103387196326 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (240826149799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240826149798 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34051757145 : Int) * 1 < (0 : Int) * 240826149799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34051757144 rfl
  have hBridge16 : q11EdgeS000G009082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G009082F02LogY) = N3.frac (34051757145) (240826149799) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34051757145) (240826149799))
  have hInt18 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1738332109056688822292422938449340877338084693358861680370456835381275569726686799619614876943346307100757851554358363219925789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34051757145 : Int) * (7266892532172187603657621622431118331259596721615760257902088582968304600867062205807161255830703842596079058874436 : Int) * (1738332109056688822292422938449340877338084693358861680370456835381275569726686799619614876943346307100757851554358363219925789 : Int) = (-247450459704341431603128845215325325906809449515098040306624487615513891501111358661753463785400342482499990442012451720845220 : Int) * 240826149799 * 7218203299382345669140475060314572833811086682052136379138794718049403306304638695535544021054153194462655503322011 := rfl
  have hBridge22 : (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogH0) = N3.frac (-247450459704341431603128845215325325906809449515098040306624487615513891501111358661753463785400342482499990442012451720845220) (1738332109056688822292422938449340877338084693358861680370456835381275569726686799619614876943346307100757851554358363219925789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1738332109056688822292422938449340877338084693358861680370456835381275569726686799619614876943346307100757851554358363219925789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1738332109056688822292422938449340877338084693358861680370456835381275569726686799619614876943346307100757851554358363219925789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-247450459704341431603128845215325325906809449515098040306624487615513891501111358661753463785400342482499990442012451720845220 : Int) * (1738332109056688822292422938449340877338084693358861680370456835381275569726686799619614876943346307100757851554358363219925789 : Int) = (-494900919408682863206257690430650651813618899030196080613248975231027783002222717323506927570800684964999980884024903441690440 : Int) * 1 * 1738332109056688822292422938449340877338084693358861680370456835381275569726686799619614876943346307100757851554358363219925789 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogH0)) = N3.frac (-494900919408682863206257690430650651813618899030196080613248975231027783002222717323506927570800684964999980884024903441690440) (1738332109056688822292422938449340877338084693358861680370456835381275569726686799619614876943346307100757851554358363219925789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38057802626917976990938539741605883899875969884599109409183317786508595784972558608468115324858842635470960704077755652011845458488842401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9165314076450924436505800037414293348891332640948877865637972075505540189712941392547249331139663185059697533434672092795123610108471796233328827399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34051757145 : Int) * (2430380815873797514220851667712402126548806427518681338378086658263252607181243259944855393270049972849267264410780332275390625 : Int) * (9165314076450924436505800037414293348891332640948877865637972075505540189712941392547249331139663185059697533434672092795123610108471796233328827399 : Int) = (82758737312001513923153124884010954917821513459481181885094175076944885257523778486810321943775209077477092578914393394584006822509765625 : Int) * 240826149799 * 38057802626917976990938539741605883899875969884599109409183317786508595784972558608468115324858842635470960704077755652011845458488842401 := rfl
  have hBridge32 : ((-q11EdgeS000G009082F02LogY) * q11EdgeS000G009082F02LogP6) = N3.frac (82758737312001513923153124884010954917821513459481181885094175076944885257523778486810321943775209077477092578914393394584006822509765625) (9165314076450924436505800037414293348891332640948877865637972075505540189712941392547249331139663185059697533434672092795123610108471796233328827399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (240826149799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34051757145 : Int) * (-34051757145 : Int) * (57997234427010387740401 : Int) = (1159522164662058551025 : Int) * 240826149799 * 240826149799 := rfl
  have hBridge37 : (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) = N3.frac (1159522164662058551025) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G009082F02LogY ^ 2) = (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogY) := pow_two q11EdgeS000G009082F02LogY
  have hBridge39 : (q11EdgeS000G009082F02LogY ^ 2) = N3.frac (1159522164662058551025) (57997234427010387740401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57997234427010387740401 - (1159522164662058551025 : Int) * 1) * (57997234427010387740401 : Int) = (56837712262348329189376 : Int) * 1 * 57997234427010387740401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G009082F02LogY ^ 2)) = N3.frac (56837712262348329189376) (57997234427010387740401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9165314076450924436505800037414293348891332640948877865637972075505540189712941392547249331139663185059697533434672092795123610108471796233328827399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57997234427010387740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8982074566451381394758397731262906640897609195051105289698542272243781121409336390405917345976926879422558910964834566901329346403229785572113383424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56837712262348329189376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (82758737312001513923153124884010954917821513459481181885094175076944885257523778486810321943775209077477092578914393394584006822509765625 : Int) * 57997234427010387740401 * (8982074566451381394758397731262906640897609195051105289698542272243781121409336390405917345976926879422558910964834566901329346403229785572113383424 : Int) = (82758737312001513923153124884010954917821513459481181885094175076944885257523778486810321943775209077477092578914393394584006822509765625 : Int) * 9165314076450924436505800037414293348891332640948877865637972075505540189712941392547249331139663185059697533434672092795123610108471796233328827399 * (56837712262348329189376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G009082F02LogY) * q11EdgeS000G009082F02LogP6) / ((1 : Rat) - (q11EdgeS000G009082F02LogY ^ 2))) = N3.frac (82758737312001513923153124884010954917821513459481181885094175076944885257523778486810321943775209077477092578914393394584006822509765625) (8982074566451381394758397731262906640897609195051105289698542272243781121409336390405917345976926879422558910964834566901329346403229785572113383424) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8982074566451381394758397731262906640897609195051105289698542272243781121409336390405917345976926879422558910964834566901329346403229785572113383424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4491037283225690697379198865631453320448804597525552644849271136121890560704668195202958672988463439711279455482417283450664673201614892786056691712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (82758737312001513923153124884010954917821513459481181885094175076944885257523778486810321943775209077477092578914393394584006822509765625 : Int) * (4491037283225690697379198865631453320448804597525552644849271136121890560704668195202958672988463439711279455482417283450664673201614892786056691712 : Int) = (82758737312001513923153124884010954917821513459481181885094175076944885257523778486810321943775209077477092578914393394584006822509765625 : Int) * 1 * 8982074566451381394758397731262906640897609195051105289698542272243781121409336390405917345976926879422558910964834566901329346403229785572113383424 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G009082F02LogY) * q11EdgeS000G009082F02LogP6) / ((1 : Rat) - (q11EdgeS000G009082F02LogY ^ 2)))) = N3.frac (82758737312001513923153124884010954917821513459481181885094175076944885257523778486810321943775209077477092578914393394584006822509765625) (4491037283225690697379198865631453320448804597525552644849271136121890560704668195202958672988463439711279455482417283450664673201614892786056691712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G009082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G009082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G009082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G009082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((827097570617 : Int) * 137438953472 - (103387196327 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G009082F02LogUp - q11EdgeS000G009082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827097570616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (103387196327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (827097570616 : Int) = (1 : Int) * 1099511627776 * (103387196327 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G009082F02LogUp - q11EdgeS000G009082F02LogDown) / q11EdgeS000G009082F02LogDown) = N3.frac (1) (827097570616) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1738332109056688822292422938449340877338084693358861680370456835381275569726686799619614876943346307100757851554358363219925789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4491037283225690697379198865631453320448804597525552644849271136121890560704668195202958672988463439711279455482417283450664673201614892786056691712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-494900919408682863206257690430650651813618899030196080613248975231027783002222717323506927570800684964999980884024903441690440 : Int) * 4491037283225690697379198865631453320448804597525552644849271136121890560704668195202958672988463439711279455482417283450664673201614892786056691712 - (82758737312001513923153124884010954917821513459481181885094175076944885257523778486810321943775209077477092578914393394584006822509765625 : Int) * 1738332109056688822292422938449340877338084693358861680370456835381275569726686799619614876943346307100757851554358363219925789) * (49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832 : Int) = (-14064518028771524210135339139913929899135867469043036435390384776962969660504391699657635657737090104093245200733663942635219634380532066771771804595 : Int) * 1738332109056688822292422938449340877338084693358861680370456835381275569726686799619614876943346307100757851554358363219925789 * 4491037283225690697379198865631453320448804597525552644849271136121890560704668195202958672988463439711279455482417283450664673201614892786056691712 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082F02LogY) * q11EdgeS000G009082F02LogP6) / ((1 : Rat) - (q11EdgeS000G009082F02LogY ^ 2))))) = N3.frac (-14064518028771524210135339139913929899135867469043036435390384776962969660504391699657635657737090104093245200733663942635219634380532066771771804595) (49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G009082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4711285602138767020337218048281286861890492493894679936727712869390563599372038855288748302733716758425147439032229434772235050699020750107443200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-14064518028771524210135339139913929899135867469043036435390384776962969660504391699657635657737090104093245200733663942635219634380532066771771804595 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832) * (4711285602138767020337218048281286861890492493894679936727712869390563599372038855288748302733716758425147439032229434772235050699020750107443200000000000000000000 : Int) = (14986774698008546803269302823719089941979493647319345390410552024542361566829904291946389252656779186489265301339311878894121877987968982517701340141833135330091197 : Int) * 49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082F02LogY) * q11EdgeS000G009082F02LogP6) / ((1 : Rat) - (q11EdgeS000G009082F02LogY ^ 2))))) + ((q11EdgeS000G009082F02LogK : Rat) * L2.lo)) = N3.frac (14986774698008546803269302823719089941979493647319345390410552024542361566829904291946389252656779186489265301339311878894121877987968982517701340141833135330091197) (4711285602138767020337218048281286861890492493894679936727712869390563599372038855288748302733716758425147439032229434772235050699020750107443200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1738332109056688822292422938449340877338084693358861680370456835381275569726686799619614876943346307100757851554358363219925789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4491037283225690697379198865631453320448804597525552644849271136121890560704668195202958672988463439711279455482417283450664673201614892786056691712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-494900919408682863206257690430650651813618899030196080613248975231027783002222717323506927570800684964999980884024903441690440 : Int) * 4491037283225690697379198865631453320448804597525552644849271136121890560704668195202958672988463439711279455482417283450664673201614892786056691712 + (82758737312001513923153124884010954917821513459481181885094175076944885257523778486810321943775209077477092578914393394584006822509765625 : Int) * 1738332109056688822292422938449340877338084693358861680370456835381275569726686799619614876943346307100757851554358363219925789) * (49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832 : Int) = (-14064518026950831989271305833604561151687626460850963139281798775490897808811604223992112531027263021330190601029167905899102979699683916676556960845 : Int) * 1738332109056688822292422938449340877338084693358861680370456835381275569726686799619614876943346307100757851554358363219925789 * 4491037283225690697379198865631453320448804597525552644849271136121890560704668195202958672988463439711279455482417283450664673201614892786056691712 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082F02LogY) * q11EdgeS000G009082F02LogP6) / ((1 : Rat) - (q11EdgeS000G009082F02LogY ^ 2))))) = N3.frac (-14064518026950831989271305833604561151687626460850963139281798775490897808811604223992112531027263021330190601029167905899102979699683916676556960845) (49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827097570616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-14064518026950831989271305833604561151687626460850963139281798775490897808811604223992112531027263021330190601029167905899102979699683916676556960845 : Int) * 827097570616 + (1 : Int) * 49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832) * (49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832 : Int) = (-14064518026891103352807424362390203453533705340683578968935762781019068070631266349890193431324853812237496706358766885505173444209334552522140988493 : Int) * 49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832 * 827097570616 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082F02LogY) * q11EdgeS000G009082F02LogP6) / ((1 : Rat) - (q11EdgeS000G009082F02LogY ^ 2))))) + ((q11EdgeS000G009082F02LogUp - q11EdgeS000G009082F02LogDown) / q11EdgeS000G009082F02LogDown)) = N3.frac (-14064518026891103352807424362390203453533705340683578968935762781019068070631266349890193431324853812237496706358766885505173444209334552522140988493) (49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G009082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4711285602138767020337218048281286861890492493894679936727712869390563599372038855288748302733716758425147439032229434772235050699020750107443200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14064518026891103352807424362390203453533705340683578968935762781019068070631266349890193431324853812237496706358766885505173444209334552522140988493 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832) * (4711285602138767020337218048281286861890492493894679936727712869390563599372038855288748302733716758425147439032229434772235050699020750107443200000000000000000000 : Int) = (14986774698187877710859684620374853514096156442001770641329827904288589497408120392854110410422262379180296873813721225123118780475030527397559106591579154607972163 : Int) * 49401410115482597671171187521945986524936850572781079093341982497340796167751350147232545402873097836824074010306590117957311405217763820646623608832 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082F02LogY) * q11EdgeS000G009082F02LogP6) / ((1 : Rat) - (q11EdgeS000G009082F02LogY ^ 2))))) + ((q11EdgeS000G009082F02LogUp - q11EdgeS000G009082F02LogDown) / q11EdgeS000G009082F02LogDown)) + ((q11EdgeS000G009082F02LogK : Rat) * L2.hi)) = N3.frac (14986774698187877710859684620374853514096156442001770641329827904288589497408120392854110410422262379180296873813721225123118780475030527397559106591579154607972163) (4711285602138767020337218048281286861890492493894679936727712869390563599372038855288748302733716758425147439032229434772235050699020750107443200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4711285602138767020337218048281286861890492493894679936727712869390563599372038855288748302733716758425147439032229434772235050699020750107443200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497587375267 : Int) * 4711285602138767020337218048281286861890492493894679936727712869390563599372038855288748302733716758425147439032229434772235050699020750107443200000000000000000000 ≤ (14986774698008546803269302823719089941979493647319345390410552024542361566829904291946389252656779186489265301339311878894121877987968982517701340141833135330091197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1810337054039503479243168478563684473286086870541389719545742386808366852550756958145898054586218453679701478248351883119180736774517104876266939362267087998287872 rfl
  have hInt115 : (14986774698008546803269302823719089941979493647319345390410552024542361566829904291946389252656779186489265301339311878894121877987968982517701340141833135330091197 : Int) * 1099511627776 < ((3497587375267 : Int)+1) * 4711285602138767020337218048281286861890492493894679936727712869390563599372038855288748302733716758425147439032229434772235050699020750107443200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2900948548099263541094049569717602388604405623353290217181970482582196746821281897142850248147498304745445960783877551653054313924503645231176260637732912001712127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082F02LogY) * q11EdgeS000G009082F02LogP6) / ((1 : Rat) - (q11EdgeS000G009082F02LogY ^ 2))))) + ((q11EdgeS000G009082F02LogK : Rat) * L2.lo))) = N3.frac (3497587375267) 1099511627776 := root129_rdn_cert (3497587375267 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4711285602138767020337218048281286861890492493894679936727712869390563599372038855288748302733716758425147439032229434772235050699020750107443200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497587375310 : Int)-1) * 4711285602138767020337218048281286861890492493894679936727712869390563599372038855288748302733716758425147439032229434772235050699020750107443200000000000000000000 < (14986774698187877710859684620374853514096156442001770641329827904288589497408120392854110410422262379180296873813721225123118780475030527397559106591579154607972163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1112759879459411707378048760945911428056066744663095291971303618375005674265486377460197402655704687770245415287067127896290597361336744879538697361444086625599487 rfl
  have hInt119 : (14986774698187877710859684620374853514096156442001770641329827904288589497408120392854110410422262379180296873813721225123118780475030527397559106591579154607972163 : Int) * 1099511627776 ≤ (3497587375310 : Int) * 4711285602138767020337218048281286861890492493894679936727712869390563599372038855288748302733716758425147439032229434772235050699020750107443200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3598525722679355312959169287335375433834425749231584644756409251015557925106552477828550900078012070654902023745162306875944453337684005227904502638555913374400512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082F02LogY) * q11EdgeS000G009082F02LogP6) / ((1 : Rat) - (q11EdgeS000G009082F02LogY ^ 2))))) + ((q11EdgeS000G009082F02LogUp - q11EdgeS000G009082F02LogDown) / q11EdgeS000G009082F02LogDown)) + ((q11EdgeS000G009082F02LogK : Rat) * L2.hi))) = N3.frac (3497587375310) 1099511627776 := root129_rup_cert (3497587375310 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G009082F02LogPositive.lo = N3.frac (3497587375267) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G009082F02LogPositive.hi = N3.frac (1748793687655) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497587375267 : Int) * 1099511627776 = (3497587375267 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082F02LogY) * q11EdgeS000G009082F02LogP6) / ((1 : Rat) - (q11EdgeS000G009082F02LogY ^ 2))))) + ((q11EdgeS000G009082F02LogK : Rat) * L2.lo))) = q11EdgeS000G009082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497587375310 : Int) * 549755813888 = (1748793687655 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G009082F02LogY * q11EdgeS000G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082F02LogY) * q11EdgeS000G009082F02LogP6) / ((1 : Rat) - (q11EdgeS000G009082F02LogY ^ 2))))) + ((q11EdgeS000G009082F02LogUp - q11EdgeS000G009082F02LogDown) / q11EdgeS000G009082F02LogDown)) + ((q11EdgeS000G009082F02LogK : Rat) * L2.hi))) = q11EdgeS000G009082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G009082F02LogValue : QI := ⟨((3497587375267 : Rat) / 1099511627776), ((1748793687655 : Rat) / 549755813888)⟩
theorem q11EdgeS000G009082F02LogValue_exact : logI q11EdgeS000G009082F02LogArgument = q11EdgeS000G009082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082F02LogArgument q11EdgeS000G009082F02LogK q11EdgeS000G009082F02LogPositive q11EdgeS000G009082F02LogValue q11EdgeS000G009082F02LogK_exact q11EdgeS000G009082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F02LogArgument = N3.frac (37616036942494354207014894005917309666981321) (1562665922017164178753632733461558025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562665922017164178753632733461558025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562665922017164178753632733461558024999999 rfl
  have hInt7 : (0 : Int) * 1562665922017164178753632733461558025000000 < (37616036942494354207014894005917309666981321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37616036942494354207014894005917309666981320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082F02LogPositive.lo = N3.frac (3497587375267) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G009082F02LogPositive.hi = N3.frac (1748793687655) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G009082F02LogValue.lo = N3.frac (3497587375267) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G009082F02LogValue.hi = N3.frac (1748793687655) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497587375267 : Int) * 1099511627776 = (3497587375267 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G009082F02LogPositive.lo = q11EdgeS000G009082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1748793687655 : Int) * 549755813888 = (1748793687655 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G009082F02LogPositive.hi = q11EdgeS000G009082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082F02AtanMagnitude : Rat := ((6133155949282415735389 : Rat) / 20857715025000000000)
def q11EdgeS000G009082F02AtanReduced : Rat := ((20857715025000000000 : Rat) / 6133155949282415735389)
def q11EdgeS000G009082F02AtanRatio : Rat := ((20857715025000000000 : Rat) / 6133155949282415735389)
def q11EdgeS000G009082F02AtanDown : Rat := ((3739233175 : Rat) / 1099511627776)
def q11EdgeS000G009082F02AtanUp : Rat := ((467404147 : Rat) / 137438953472)
def q11EdgeS000G009082F02AtanIndex : Nat := 0
theorem q11EdgeS000G009082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082F02AtanArgument = q11EdgeS000G009082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082F02AtanArgument = N3.frac (6133155949282415735389) (20857715025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt5 : (0 : Int) * 20857715025000000000 ≤ (6133155949282415735389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133155949282415735389 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082F02AtanMagnitude = N3.frac (6133155949282415735389) (20857715025000000000) := rfl
  have hInt8 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6133155949282415735389 : Int) * 20857715025000000000 = (6133155949282415735389 : Int) * 20857715025000000000 := rfl
  have hBridge11 : q11EdgeS000G009082F02AtanArgument = q11EdgeS000G009082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082F02AtanMagnitude = q11EdgeS000G009082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G009082F02AtanMagnitude = N3.frac (6133155949282415735389) (20857715025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt5 : (1 : Int) * 20857715025000000000 < (6133155949282415735389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6112298234257415735388 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (20857715025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6133155949282415735389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6133155949282415735389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 20857715025000000000 * (6133155949282415735389 : Int) = (20857715025000000000 : Int) * 1 * (6133155949282415735389 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082F02AtanMagnitude) = N3.frac (20857715025000000000) (6133155949282415735389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082F02AtanReduced = N3.frac (20857715025000000000) (6133155949282415735389) := rfl
  have hInt14 : (6133155949282415735389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6133155949282415735389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (20857715025000000000 : Int) * 6133155949282415735389 = (20857715025000000000 : Int) * 6133155949282415735389 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082F02AtanMagnitude) = q11EdgeS000G009082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082F02AtanIndex_exact : atIdx q11EdgeS000G009082F02AtanReduced = q11EdgeS000G009082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G009082F02AtanReduced = N3.frac (20857715025000000000) (6133155949282415735389) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6133155949282415735389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6133155949282415735388 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (20857715025000000000 : Int) * 8 < (1 : Int) * 6133155949282415735389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5966294229082415735388 rfl
  have hBridge13 : q11EdgeS000G009082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082F02AtanIndex]
theorem q11EdgeS000G009082F02AtanRatio_exact : (q11EdgeS000G009082F02AtanReduced - (q11EdgeS000G009082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082F02AtanReduced * ((q11EdgeS000G009082F02AtanIndex : Rat) / 4)) = q11EdgeS000G009082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G009082F02AtanReduced = N3.frac (20857715025000000000) (6133155949282415735389) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6133155949282415735389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6133155949282415735389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((20857715025000000000 : Int) * 1 - (0 : Int) * 6133155949282415735389) * (6133155949282415735389 : Int) = (20857715025000000000 : Int) * 6133155949282415735389 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082F02AtanReduced - ((q11EdgeS000G009082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (20857715025000000000) (6133155949282415735389) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6133155949282415735389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20857715025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6133155949282415735389 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082F02AtanReduced * ((q11EdgeS000G009082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082F02AtanReduced * ((q11EdgeS000G009082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6133155949282415735389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6133155949282415735389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (20857715025000000000 : Int) * 1 * (6133155949282415735389 : Int) = (20857715025000000000 : Int) * 6133155949282415735389 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082F02AtanReduced - ((q11EdgeS000G009082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082F02AtanReduced * ((q11EdgeS000G009082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (20857715025000000000) (6133155949282415735389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082F02AtanRatio = N3.frac (20857715025000000000) (6133155949282415735389) := rfl
  have hInt35 : (6133155949282415735389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6133155949282415735389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (20857715025000000000 : Int) * 6133155949282415735389 = (20857715025000000000 : Int) * 6133155949282415735389 := rfl
  have hBridge38 : ((q11EdgeS000G009082F02AtanReduced - ((q11EdgeS000G009082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082F02AtanReduced * ((q11EdgeS000G009082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082F02AtanDown_exact : rdn q11EdgeS000G009082F02AtanRatio = q11EdgeS000G009082F02AtanDown := by
  have hBridge1 : q11EdgeS000G009082F02AtanRatio = N3.frac (20857715025000000000) (6133155949282415735389) := rfl
  have hInt2 : 0 < (6133155949282415735389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3739233175 : Int) * 6133155949282415735389 ≤ (20857715025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5820256172491429669925 rfl
  have hInt4 : (20857715025000000000 : Int) * 1099511627776 < ((3739233175 : Int)+1) * 6133155949282415735389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312899776790986065463 rfl
  have hBridge5 : (rdn q11EdgeS000G009082F02AtanRatio) = N3.frac (3739233175) 1099511627776 := root129_rdn_cert (3739233175 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082F02AtanDown = N3.frac (3739233175) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3739233175 : Int) * 1099511627776 = (3739233175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082F02AtanRatio) = q11EdgeS000G009082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082F02AtanUp_exact : rup q11EdgeS000G009082F02AtanRatio = q11EdgeS000G009082F02AtanUp := by
  have hBridge1 : q11EdgeS000G009082F02AtanRatio = N3.frac (20857715025000000000) (6133155949282415735389) := rfl
  have hInt2 : 0 < (6133155949282415735389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3739233176 : Int)-1) * 6133155949282415735389 < (20857715025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5820256172491429669924 rfl
  have hInt4 : (20857715025000000000 : Int) * 1099511627776 ≤ (3739233176 : Int) * 6133155949282415735389 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312899776790986065464 rfl
  have hBridge5 : (rup q11EdgeS000G009082F02AtanRatio) = N3.frac (3739233176) 1099511627776 := root129_rup_cert (3739233176 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082F02AtanUp = N3.frac (467404147) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3739233176 : Int) * 137438953472 = (467404147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082F02AtanRatio) = q11EdgeS000G009082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082F02AtanH0 : Rat := ((1789492266728200889119610745558039391439104004611089820445349755185113137100897487058323150821836005433433188626304051410193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G009082F02AtanH1 : Rat := ((493409581377024965255527669278432194717867991093163360735972611238536972919841007191021211256274431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G009082F02AtanH2 : Rat := ((1224414900895896815154869929087297827492459874187858263143676304644525907893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G009082F02AtanH3 : Rat := ((144687360574204324369696412767375501900355626483999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G009082F02AtanH4 : Rat := ((13298058178978287736542311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G009082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082F02AtanP1 : Rat := ((13981864737020580625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G009082F02AtanP2 : Rat := ((195492541524339590198906264812125390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G009082F02AtanP3 : Rat := ((2733350272689695302102527681423577294448286938742431640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G009082F02AtanP4 : Rat := ((38217333791645638944697768107839519167403867129316038857066400097808837890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G009082F02AtanP5 : Rat := ((534349591684355200975969304057610806805524134356981993837076762697289453650392117404937744140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G009082F02AtanP6 : Rat := ((7471203713212831667673812029555625614402598177379148649512225574066261605425700375328896595751400053501129150390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G009082F02AtanH6_exact : hsum (-q11EdgeS000G009082F02AtanDown ^ 2) 6 0 = q11EdgeS000G009082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G009082F02AtanDown = N3.frac (3739233175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3739233175 : Int) * (3739233175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13981864737020580625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F02AtanDown ^ 2) = (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) := pow_two q11EdgeS000G009082F02AtanDown
  have hBridge8 : (q11EdgeS000G009082F02AtanDown ^ 2) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F02AtanDown ^ 2)) = N3.frac (-13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082F02AtanH5_exact : hsum (-q11EdgeS000G009082F02AtanDown ^ 2) 5 1 = q11EdgeS000G009082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G009082F02AtanDown = N3.frac (3739233175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3739233175 : Int) * (3739233175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13981864737020580625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F02AtanDown ^ 2) = (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) := pow_two q11EdgeS000G009082F02AtanDown
  have hBridge8 : (q11EdgeS000G009082F02AtanDown ^ 2) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F02AtanDown ^ 2)) = N3.frac (-13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13981864737020580625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH6)) = q11EdgeS000G009082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F02AtanDown ^ 2) 5 0 q11EdgeS000G009082F02AtanH6 q11EdgeS000G009082F02AtanH5 q11EdgeS000G009082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fa5ee13ab4dad555 : q11EdgeS000G009082F02AtanH4 = N3.frac (13298058178978287736542311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F02AtanH4_exact : hsum (-q11EdgeS000G009082F02AtanDown ^ 2) 4 2 = q11EdgeS000G009082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G009082F02AtanDown = N3.frac (3739233175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3739233175 : Int) * (3739233175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13981864737020580625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F02AtanDown ^ 2) = (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) := pow_two q11EdgeS000G009082F02AtanDown
  have hBridge8 : (q11EdgeS000G009082F02AtanDown ^ 2) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F02AtanDown ^ 2)) = N3.frac (-13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F02AtanH4 = N3.frac (13298058178978287736542311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa5ee13ab4dad555
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13981864737020580625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13981864737020580625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH5) = N3.frac (-13981864737020580625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13981864737020580625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298058178978287736542311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH5)) = N3.frac (13298058178978287736542311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298058178978287736542311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298058178978287736542311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH5)) = q11EdgeS000G009082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F02AtanDown ^ 2) 4 1 q11EdgeS000G009082F02AtanH5 q11EdgeS000G009082F02AtanH4 q11EdgeS000G009082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_944795e6158343b8 : q11EdgeS000G009082F02AtanH3 = N3.frac (144687360574204324369696412767375501900355626483999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F02AtanH3_exact : hsum (-q11EdgeS000G009082F02AtanDown ^ 2) 3 3 = q11EdgeS000G009082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G009082F02AtanDown = N3.frac (3739233175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3739233175 : Int) * (3739233175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13981864737020580625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F02AtanDown ^ 2) = (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) := pow_two q11EdgeS000G009082F02AtanDown
  have hBridge8 : (q11EdgeS000G009082F02AtanDown ^ 2) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F02AtanDown ^ 2)) = N3.frac (-13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F02AtanH3 = N3.frac (144687360574204324369696412767375501900355626483999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_944795e6158343b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F02AtanH4 = N3.frac (13298058178978287736542311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa5ee13ab4dad555
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13981864737020580625 : Int) * (13298058178978287736542311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-185931650723504638340810219502435083099324375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH4) = N3.frac (-185931650723504638340810219502435083099324375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-185931650723504638340810219502435083099324375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687360574204324369696412767375501900355626483999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH4)) = N3.frac (144687360574204324369696412767375501900355626483999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687360574204324369696412767375501900355626483999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687360574204324369696412767375501900355626483999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH4)) = q11EdgeS000G009082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F02AtanDown ^ 2) 3 2 q11EdgeS000G009082F02AtanH4 q11EdgeS000G009082F02AtanH3 q11EdgeS000G009082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9ec55d46e8ff9f7d : q11EdgeS000G009082F02AtanH2 = N3.frac (1224414900895896815154869929087297827492459874187858263143676304644525907893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F02AtanH2_exact : hsum (-q11EdgeS000G009082F02AtanDown ^ 2) 2 4 = q11EdgeS000G009082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G009082F02AtanDown = N3.frac (3739233175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3739233175 : Int) * (3739233175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13981864737020580625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F02AtanDown ^ 2) = (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) := pow_two q11EdgeS000G009082F02AtanDown
  have hBridge8 : (q11EdgeS000G009082F02AtanDown ^ 2) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F02AtanDown ^ 2)) = N3.frac (-13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F02AtanH2 = N3.frac (1224414900895896815154869929087297827492459874187858263143676304644525907893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ec55d46e8ff9f7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F02AtanH3 = N3.frac (144687360574204324369696412767375501900355626483999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_944795e6158343b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13981864737020580625 : Int) * (144687360574204324369696412767375501900355626483999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2022999104705049271047785508940795197293269389134966919358570251919375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH3) = N3.frac (-2022999104705049271047785508940795197293269389134966919358570251919375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2022999104705049271047785508940795197293269389134966919358570251919375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224414900895896815154869929087297827492459874187858263143676304644525907893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH3)) = N3.frac (1224414900895896815154869929087297827492459874187858263143676304644525907893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224414900895896815154869929087297827492459874187858263143676304644525907893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224414900895896815154869929087297827492459874187858263143676304644525907893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH3)) = q11EdgeS000G009082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F02AtanDown ^ 2) 2 3 q11EdgeS000G009082F02AtanH3 q11EdgeS000G009082F02AtanH2 q11EdgeS000G009082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e07c2cad74e5b87 : q11EdgeS000G009082F02AtanH1 = N3.frac (493409581377024965255527669278432194717867991093163360735972611238536972919841007191021211256274431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F02AtanH1_exact : hsum (-q11EdgeS000G009082F02AtanDown ^ 2) 1 5 = q11EdgeS000G009082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G009082F02AtanDown = N3.frac (3739233175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3739233175 : Int) * (3739233175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13981864737020580625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F02AtanDown ^ 2) = (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) := pow_two q11EdgeS000G009082F02AtanDown
  have hBridge8 : (q11EdgeS000G009082F02AtanDown ^ 2) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F02AtanDown ^ 2)) = N3.frac (-13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F02AtanH1 = N3.frac (493409581377024965255527669278432194717867991093163360735972611238536972919841007191021211256274431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e07c2cad74e5b87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F02AtanH2 = N3.frac (1224414900895896815154869929087297827492459874187858263143676304644525907893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ec55d46e8ff9f7d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13981864737020580625 : Int) * (1224414900895896815154869929087297827492459874187858263143676304644525907893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3423920705263777722344846734343755356753571223429121794000168395783735486959864283030826074625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH2) = N3.frac (-3423920705263777722344846734343755356753571223429121794000168395783735486959864283030826074625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3423920705263777722344846734343755356753571223429121794000168395783735486959864283030826074625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493409581377024965255527669278432194717867991093163360735972611238536972919841007191021211256274431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH2)) = N3.frac (493409581377024965255527669278432194717867991093163360735972611238536972919841007191021211256274431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493409581377024965255527669278432194717867991093163360735972611238536972919841007191021211256274431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493409581377024965255527669278432194717867991093163360735972611238536972919841007191021211256274431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH2)) = q11EdgeS000G009082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F02AtanDown ^ 2) 1 4 q11EdgeS000G009082F02AtanH2 q11EdgeS000G009082F02AtanH1 q11EdgeS000G009082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fde2468c53b8c2b3 : q11EdgeS000G009082F02AtanH0 = N3.frac (1789492266728200889119610745558039391439104004611089820445349755185113137100897487058323150821836005433433188626304051410193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F02AtanH0_exact : hsum (-q11EdgeS000G009082F02AtanDown ^ 2) 0 6 = q11EdgeS000G009082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G009082F02AtanDown = N3.frac (3739233175) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3739233175 : Int) * (3739233175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13981864737020580625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082F02AtanDown ^ 2) = (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) := pow_two q11EdgeS000G009082F02AtanDown
  have hBridge8 : (q11EdgeS000G009082F02AtanDown ^ 2) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082F02AtanDown ^ 2)) = N3.frac (-13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082F02AtanH0 = N3.frac (1789492266728200889119610745558039391439104004611089820445349755185113137100897487058323150821836005433433188626304051410193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fde2468c53b8c2b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082F02AtanH1 = N3.frac (493409581377024965255527669278432194717867991093163360735972611238536972919841007191021211256274431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e07c2cad74e5b87
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13981864737020580625 : Int) * (493409581377024965255527669278432194717867991093163360735972611238536972919841007191021211256274431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-6898786026763511941240640047837471382109819562073946297178897555664956773460820021079001299511751647709550809961499375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH1) = N3.frac (-6898786026763511941240640047837471382109819562073946297178897555664956773460820021079001299511751647709550809961499375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-6898786026763511941240640047837471382109819562073946297178897555664956773460820021079001299511751647709550809961499375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789492266728200889119610745558039391439104004611089820445349755185113137100897487058323150821836005433433188626304051410193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH1)) = N3.frac (1789492266728200889119610745558039391439104004611089820445349755185113137100897487058323150821836005433433188626304051410193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789492266728200889119610745558039391439104004611089820445349755185113137100897487058323150821836005433433188626304051410193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789492266728200889119610745558039391439104004611089820445349755185113137100897487058323150821836005433433188626304051410193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082F02AtanDown ^ 2)) * q11EdgeS000G009082F02AtanH1)) = q11EdgeS000G009082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082F02AtanDown ^ 2) 0 5 q11EdgeS000G009082F02AtanH1 q11EdgeS000G009082F02AtanH0 q11EdgeS000G009082F02AtanH1_exact hBridge33
theorem q11EdgeS000G009082F02AtanP0_exact : (q11EdgeS000G009082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G009082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3d960fc47fc94e73 : q11EdgeS000G009082F02AtanP1 = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F02AtanP1_exact : (q11EdgeS000G009082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G009082F02AtanP1 = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3d960fc47fc94e73
  have hBridge2 : q11EdgeS000G009082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082F02AtanDown = N3.frac (3739233175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3739233175 : Int) * (3739233175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13981864737020580625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F02AtanDown ^ 2) = (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) := pow_two q11EdgeS000G009082F02AtanDown
  have hBridge10 : (q11EdgeS000G009082F02AtanDown ^ 2) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13981864737020580625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13981864737020580625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F02AtanP0 * (q11EdgeS000G009082F02AtanDown ^ 2)) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13981864737020580625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13981864737020580625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F02AtanP0 * (q11EdgeS000G009082F02AtanDown ^ 2)) = q11EdgeS000G009082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F02AtanDown ^ 2) 0 q11EdgeS000G009082F02AtanP0 q11EdgeS000G009082F02AtanP1 q11EdgeS000G009082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_81ab0e6c6d2c1953 : q11EdgeS000G009082F02AtanP2 = N3.frac (195492541524339590198906264812125390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F02AtanP2_exact : (q11EdgeS000G009082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G009082F02AtanP2 = N3.frac (195492541524339590198906264812125390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81ab0e6c6d2c1953
  have hBridge2 : q11EdgeS000G009082F02AtanP1 = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3d960fc47fc94e73
  have hBridge3 : q11EdgeS000G009082F02AtanDown = N3.frac (3739233175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3739233175 : Int) * (3739233175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13981864737020580625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F02AtanDown ^ 2) = (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) := pow_two q11EdgeS000G009082F02AtanDown
  have hBridge10 : (q11EdgeS000G009082F02AtanDown ^ 2) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13981864737020580625 : Int) * (13981864737020580625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (195492541524339590198906264812125390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F02AtanP1 * (q11EdgeS000G009082F02AtanDown ^ 2)) = N3.frac (195492541524339590198906264812125390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195492541524339590198906264812125390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (195492541524339590198906264812125390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F02AtanP1 * (q11EdgeS000G009082F02AtanDown ^ 2)) = q11EdgeS000G009082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F02AtanDown ^ 2) 1 q11EdgeS000G009082F02AtanP1 q11EdgeS000G009082F02AtanP2 q11EdgeS000G009082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_826f4946fc913c2d : q11EdgeS000G009082F02AtanP3 = N3.frac (2733350272689695302102527681423577294448286938742431640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F02AtanP3_exact : (q11EdgeS000G009082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G009082F02AtanP3 = N3.frac (2733350272689695302102527681423577294448286938742431640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_826f4946fc913c2d
  have hBridge2 : q11EdgeS000G009082F02AtanP2 = N3.frac (195492541524339590198906264812125390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81ab0e6c6d2c1953
  have hBridge3 : q11EdgeS000G009082F02AtanDown = N3.frac (3739233175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3739233175 : Int) * (3739233175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13981864737020580625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F02AtanDown ^ 2) = (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) := pow_two q11EdgeS000G009082F02AtanDown
  have hBridge10 : (q11EdgeS000G009082F02AtanDown ^ 2) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (195492541524339590198906264812125390625 : Int) * (13981864737020580625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2733350272689695302102527681423577294448286938742431640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F02AtanP2 * (q11EdgeS000G009082F02AtanDown ^ 2)) = N3.frac (2733350272689695302102527681423577294448286938742431640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2733350272689695302102527681423577294448286938742431640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2733350272689695302102527681423577294448286938742431640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F02AtanP2 * (q11EdgeS000G009082F02AtanDown ^ 2)) = q11EdgeS000G009082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F02AtanDown ^ 2) 2 q11EdgeS000G009082F02AtanP2 q11EdgeS000G009082F02AtanP3 q11EdgeS000G009082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d649369497238a63 : q11EdgeS000G009082F02AtanP4 = N3.frac (38217333791645638944697768107839519167403867129316038857066400097808837890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F02AtanP4_exact : (q11EdgeS000G009082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G009082F02AtanP4 = N3.frac (38217333791645638944697768107839519167403867129316038857066400097808837890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d649369497238a63
  have hBridge2 : q11EdgeS000G009082F02AtanP3 = N3.frac (2733350272689695302102527681423577294448286938742431640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_826f4946fc913c2d
  have hBridge3 : q11EdgeS000G009082F02AtanDown = N3.frac (3739233175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3739233175 : Int) * (3739233175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13981864737020580625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F02AtanDown ^ 2) = (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) := pow_two q11EdgeS000G009082F02AtanDown
  have hBridge10 : (q11EdgeS000G009082F02AtanDown ^ 2) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2733350272689695302102527681423577294448286938742431640625 : Int) * (13981864737020580625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (38217333791645638944697768107839519167403867129316038857066400097808837890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F02AtanP3 * (q11EdgeS000G009082F02AtanDown ^ 2)) = N3.frac (38217333791645638944697768107839519167403867129316038857066400097808837890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38217333791645638944697768107839519167403867129316038857066400097808837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (38217333791645638944697768107839519167403867129316038857066400097808837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F02AtanP3 * (q11EdgeS000G009082F02AtanDown ^ 2)) = q11EdgeS000G009082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F02AtanDown ^ 2) 3 q11EdgeS000G009082F02AtanP3 q11EdgeS000G009082F02AtanP4 q11EdgeS000G009082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5c8edcc935ee5a7b : q11EdgeS000G009082F02AtanP5 = N3.frac (534349591684355200975969304057610806805524134356981993837076762697289453650392117404937744140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F02AtanP5_exact : (q11EdgeS000G009082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G009082F02AtanP5 = N3.frac (534349591684355200975969304057610806805524134356981993837076762697289453650392117404937744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c8edcc935ee5a7b
  have hBridge2 : q11EdgeS000G009082F02AtanP4 = N3.frac (38217333791645638944697768107839519167403867129316038857066400097808837890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d649369497238a63
  have hBridge3 : q11EdgeS000G009082F02AtanDown = N3.frac (3739233175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3739233175 : Int) * (3739233175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13981864737020580625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F02AtanDown ^ 2) = (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) := pow_two q11EdgeS000G009082F02AtanDown
  have hBridge10 : (q11EdgeS000G009082F02AtanDown ^ 2) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38217333791645638944697768107839519167403867129316038857066400097808837890625 : Int) * (13981864737020580625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (534349591684355200975969304057610806805524134356981993837076762697289453650392117404937744140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F02AtanP4 * (q11EdgeS000G009082F02AtanDown ^ 2)) = N3.frac (534349591684355200975969304057610806805524134356981993837076762697289453650392117404937744140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (534349591684355200975969304057610806805524134356981993837076762697289453650392117404937744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (534349591684355200975969304057610806805524134356981993837076762697289453650392117404937744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F02AtanP4 * (q11EdgeS000G009082F02AtanDown ^ 2)) = q11EdgeS000G009082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F02AtanDown ^ 2) 4 q11EdgeS000G009082F02AtanP4 q11EdgeS000G009082F02AtanP5 q11EdgeS000G009082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_27b8f71a996e28a2 : q11EdgeS000G009082F02AtanP6 = N3.frac (7471203713212831667673812029555625614402598177379148649512225574066261605425700375328896595751400053501129150390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F02AtanP6_exact : (q11EdgeS000G009082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G009082F02AtanP6 = N3.frac (7471203713212831667673812029555625614402598177379148649512225574066261605425700375328896595751400053501129150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_27b8f71a996e28a2
  have hBridge2 : q11EdgeS000G009082F02AtanP5 = N3.frac (534349591684355200975969304057610806805524134356981993837076762697289453650392117404937744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c8edcc935ee5a7b
  have hBridge3 : q11EdgeS000G009082F02AtanDown = N3.frac (3739233175) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3739233175 : Int) * (3739233175 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13981864737020580625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082F02AtanDown ^ 2) = (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanDown) := pow_two q11EdgeS000G009082F02AtanDown
  have hBridge10 : (q11EdgeS000G009082F02AtanDown ^ 2) = N3.frac (13981864737020580625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (534349591684355200975969304057610806805524134356981993837076762697289453650392117404937744140625 : Int) * (13981864737020580625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7471203713212831667673812029555625614402598177379148649512225574066261605425700375328896595751400053501129150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082F02AtanP5 * (q11EdgeS000G009082F02AtanDown ^ 2)) = N3.frac (7471203713212831667673812029555625614402598177379148649512225574066261605425700375328896595751400053501129150390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7471203713212831667673812029555625614402598177379148649512225574066261605425700375328896595751400053501129150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7471203713212831667673812029555625614402598177379148649512225574066261605425700375328896595751400053501129150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082F02AtanP5 * (q11EdgeS000G009082F02AtanDown ^ 2)) = q11EdgeS000G009082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082F02AtanDown ^ 2) 5 q11EdgeS000G009082F02AtanP5 q11EdgeS000G009082F02AtanP6 q11EdgeS000G009082F02AtanP5_exact hBridge19
def q11EdgeS000G009082F02AtanSeries : QI := ⟨((105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325 : Rat) / (9009 * 2 ^ 520)), ((105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G009082F02AtanShifted : QI := ⟨((105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325 : Rat) / (9009 * 2 ^ 520)), ((105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G009082F02AtanPositive : QI := ⟨((4622245645685953855656538583183579041021725885277962104154225378984782416542760439871847489524294245544244361762629655875571294042829683909600643670423348204969280851946780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4622245645688635953362800139743413253023408341603848461852908620515490140457010479301658014772810895367213729220764323476836920971443127993682699811255451805433405393437968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G009082F02AtanValue : QI := ⟨((861684803709 : Rat) / 549755813888), ((430842401855 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_fe35cccba0cdd22a : q11EdgeS000G009082F02AtanSeries.lo = N3.frac (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a6c05d0deb5c730 : q11EdgeS000G009082F02AtanSeries.hi = N3.frac (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F02AtanSeries_exact : atser q11EdgeS000G009082F02AtanRatio = q11EdgeS000G009082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082F02AtanRatio q11EdgeS000G009082F02AtanDown q11EdgeS000G009082F02AtanUp q11EdgeS000G009082F02AtanH0 q11EdgeS000G009082F02AtanP6 q11EdgeS000G009082F02AtanSeries
    q11EdgeS000G009082F02AtanDown_exact q11EdgeS000G009082F02AtanUp_exact q11EdgeS000G009082F02AtanH0_exact q11EdgeS000G009082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F02AtanDown = N3.frac (3739233175) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G009082F02AtanUp = N3.frac (467404147) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G009082F02AtanH0 = N3.frac (1789492266728200889119610745558039391439104004611089820445349755185113137100897487058323150821836005433433188626304051410193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fde2468c53b8c2b3
  have hBridge7 : q11EdgeS000G009082F02AtanP6 = N3.frac (7471203713212831667673812029555625614402598177379148649512225574066261605425700375328896595751400053501129150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_27b8f71a996e28a2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (3739233175 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3739233175 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (3739233175 : Int) * (1789492266728200889119610745558039391439104004611089820445349755185113137100897487058323150821836005433433188626304051410193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (6691328850156037472660545042877104780425908686317140029514045079066303308375999205882615085423537705926173633057508786669899198752775 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanH0) = N3.frac (6691328850156037472660545042877104780425908686317140029514045079066303308375999205882615085423537705926173633057508786669899198752775) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3739233175 : Int) * (7471203713212831667673812029555625614402598177379148649512225574066261605425700375328896595751400053501129150390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (27936572781628606007456493019628475805253952911050647183512561434631985043236538841039761686978199132748197019100189208984375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanP6) = N3.frac (27936572781628606007456493019628475805253952911050647183512561434631985043236538841039761686978199132748197019100189208984375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (27936572781628606007456493019628475805253952911050647183512561434631985043236538841039761686978199132748197019100189208984375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (27936572781628606007456493019628475805253952911050647183512561434631985043236538841039761686978199132748197019100189208984375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanP6) / (13 : Rat)) = N3.frac (27936572781628606007456493019628475805253952911050647183512561434631985043236538841039761686978199132748197019100189208984375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((6691328850156037472660545042877104780425908686317140029514045079066303308375999205882615085423537705926173633057508786669899198752775 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (27936572781628606007456493019628475805253952911050647183512561434631985043236538841039761686978199132748197019100189208984375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanH0) - ((q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanP6) / (13 : Rat))) = N3.frac (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((6691328850156037472660545042877104780425908686317140029514045079066303308375999205882615085423537705926173633057508786669899198752775 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (27936572781628606007456493019628475805253952911050647183512561434631985043236538841039761686978199132748197019100189208984375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (105161162788316723507768315849613530119294830542234610803999446904570192996074756185792380204786693104472521030759191432297815171601206182369736076593591471075 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanH0) + ((q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanP6) / (13 : Rat))) = N3.frac (105161162788316723507768315849613530119294830542234610803999446904570192996074756185792380204786693104472521030759191432297815171601206182369736076593591471075) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((467404147 : Int) * 1099511627776 - (3739233175 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G009082F02AtanUp - q11EdgeS000G009082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((105161162788316723507768315849613530119294830542234610803999446904570192996074756185792380204786693104472521030759191432297815171601206182369736076593591471075 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanH0) + ((q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G009082F02AtanUp - q11EdgeS000G009082F02AtanDown)) = N3.frac (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082F02AtanSeries.lo = N3.frac (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe35cccba0cdd22a
  have hBridge52 : q11EdgeS000G009082F02AtanSeries.hi = N3.frac (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a6c05d0deb5c730
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanH0) - ((q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanP6) / (13 : Rat))) = q11EdgeS000G009082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanH0) + ((q11EdgeS000G009082F02AtanDown * q11EdgeS000G009082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G009082F02AtanUp - q11EdgeS000G009082F02AtanDown)) = q11EdgeS000G009082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e03f96fc42b543cc : q11EdgeS000G009082F02AtanShifted.lo = N3.frac (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6264a61a87cb18a : q11EdgeS000G009082F02AtanShifted.hi = N3.frac (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F02AtanShifted_exact : atanS q11EdgeS000G009082F02AtanReduced = q11EdgeS000G009082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082F02AtanReduced q11EdgeS000G009082F02AtanRatio q11EdgeS000G009082F02AtanIndex q11EdgeS000G009082F02AtanSeries q11EdgeS000G009082F02AtanShifted
    q11EdgeS000G009082F02AtanIndex_exact q11EdgeS000G009082F02AtanRatio_exact q11EdgeS000G009082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F02AtanSeries.lo = N3.frac (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe35cccba0cdd22a
  have hBridge5 : q11EdgeS000G009082F02AtanSeries.hi = N3.frac (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a6c05d0deb5c730
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082F02AtanSeries.lo) = N3.frac (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082F02AtanSeries.hi) = N3.frac (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082F02AtanShifted.lo = N3.frac (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e03f96fc42b543cc
  have hBridge17 : q11EdgeS000G009082F02AtanShifted.hi = N3.frac (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6264a61a87cb18a
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082F02AtanSeries.lo) = q11EdgeS000G009082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082F02AtanSeries.hi) = q11EdgeS000G009082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0928c4f81a96d700 : q11EdgeS000G009082F02AtanPositive.lo = N3.frac (4622245645685953855656538583183579041021725885277962104154225378984782416542760439871847489524294245544244361762629655875571294042829683909600643670423348204969280851946780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96e536778fe3ca57 : q11EdgeS000G009082F02AtanPositive.hi = N3.frac (4622245645688635953362800139743413253023408341603848461852908620515490140457010479301658014772810895367213729220764323476836920971443127993682699811255451805433405393437968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082F02AtanPositive_exact : atanP q11EdgeS000G009082F02AtanMagnitude = q11EdgeS000G009082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082F02AtanMagnitude q11EdgeS000G009082F02AtanReduced q11EdgeS000G009082F02AtanShifted q11EdgeS000G009082F02AtanPositive
    q11EdgeS000G009082F02AtanReduced_exact q11EdgeS000G009082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F02AtanMagnitude = N3.frac (6133155949282415735389) (20857715025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt7 : (1 : Int) * 20857715025000000000 < (6133155949282415735389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6112298234257415735388 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082F02AtanShifted.lo = N3.frac (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e03f96fc42b543cc
  have hBridge24 : q11EdgeS000G009082F02AtanShifted.hi = N3.frac (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6264a61a87cb18a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (105161162816440556197565089862130339562501465790723731471268172002660338045339730180819648676450530786971520198938072254770567437266296995264444238917959666659 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4622245645685953855656538583183579041021725885277962104154225378984782416542760439871847489524294245544244361762629655875571294042829683909600643670423348204969280851946780557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082F02AtanShifted.hi) = N3.frac (4622245645685953855656538583183579041021725885277962104154225378984782416542760439871847489524294245544244361762629655875571294042829683909600643670423348204969280851946780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (105161162788316723507768315849574810029419493294308276104674241837104111017340039988796031794638293173202595187925510322599663387603217181301263214349939127325 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4622245645688635953362800139743413253023408341603848461852908620515490140457010479301658014772810895367213729220764323476836920971443127993682699811255451805433405393437968499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082F02AtanShifted.lo) = N3.frac (4622245645688635953362800139743413253023408341603848461852908620515490140457010479301658014772810895367213729220764323476836920971443127993682699811255451805433405393437968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082F02AtanPositive.lo = N3.frac (4622245645685953855656538583183579041021725885277962104154225378984782416542760439871847489524294245544244361762629655875571294042829683909600643670423348204969280851946780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0928c4f81a96d700
  have hBridge46 : q11EdgeS000G009082F02AtanPositive.hi = N3.frac (4622245645688635953362800139743413253023408341603848461852908620515490140457010479301658014772810895367213729220764323476836920971443127993682699811255451805433405393437968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96e536778fe3ca57
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4622245645685953855656538583183579041021725885277962104154225378984782416542760439871847489524294245544244361762629655875571294042829683909600643670423348204969280851946780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4622245645685953855656538583183579041021725885277962104154225378984782416542760439871847489524294245544244361762629655875571294042829683909600643670423348204969280851946780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082F02AtanShifted.hi) = q11EdgeS000G009082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4622245645688635953362800139743413253023408341603848461852908620515490140457010479301658014772810895367213729220764323476836920971443127993682699811255451805433405393437968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4622245645688635953362800139743413253023408341603848461852908620515490140457010479301658014772810895367213729220764323476836920971443127993682699811255451805433405393437968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082F02AtanShifted.lo) = q11EdgeS000G009082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082F02AtanValue_exact : atanI q11EdgeS000G009082F02AtanArgument = q11EdgeS000G009082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082F02AtanArgument q11EdgeS000G009082F02AtanMagnitude q11EdgeS000G009082F02AtanPositive q11EdgeS000G009082F02AtanValue
    q11EdgeS000G009082F02AtanMagnitude_exact q11EdgeS000G009082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F02AtanArgument = N3.frac (6133155949282415735389) (20857715025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20857715025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20857715024999999999 rfl
  have hInt7 : (0 : Int) * 20857715025000000000 ≤ (6133155949282415735389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133155949282415735389 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082F02AtanPositive.lo = N3.frac (4622245645685953855656538583183579041021725885277962104154225378984782416542760439871847489524294245544244361762629655875571294042829683909600643670423348204969280851946780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0928c4f81a96d700
  have hBridge10 : q11EdgeS000G009082F02AtanPositive.hi = N3.frac (4622245645688635953362800139743413253023408341603848461852908620515490140457010479301658014772810895367213729220764323476836920971443127993682699811255451805433405393437968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96e536778fe3ca57
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1723369607418 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4622245645685953855656538583183579041021725885277962104154225378984782416542760439871847489524294245544244361762629655875571294042829683909600643670423348204969280851946780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 352960887929963097684611950712524040286863480715581306124901424225893458842928031852239521387051249579905915301433949486588989518109451233023117924938430400112748749737951232 rfl
  have hInt13 : (4622245645685953855656538583183579041021725885277962104154225378984782416542760439871847489524294245544244361762629655875571294042829683909600643670423348204969280851946780557 : Int) * 1099511627776 < ((1723369607418 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2596036710723671113010270647159460035945109338564615762720595769291913478338043274642098504789355805597327898429084918485614836904078699368720552580330407999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G009082F02AtanPositive.lo) = N3.frac (1723369607418) 1099511627776 := root129_rdn_cert (1723369607418 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1723369607420 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4622245645688635953362800139743413253023408341603848461852908620515490140457010479301658014772810895367213729220764323476836920971443127993682699811255451805433405393437968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 352960904142248847704534531504692769592228140706384464520019640961149617405110240611990071501875642081404008455173863551292418662540258790602376284249515705878453218101428223 rfl
  have hInt17 : (4622245645688635953362800139743413253023408341603848461852908620515490140457010479301658014772810895367213729220764323476836920971443127993682699811255451805433405393437968499 : Int) * 1099511627776 ≤ (1723369607420 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2596036694511385362990348066367291306639744678573812604325477552556657319775861065882347954674531413095829805275345004420911407759647891811141294221019322694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G009082F02AtanPositive.hi) = N3.frac (1723369607420) 1099511627776 := root129_rup_cert (1723369607420 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082F02AtanValue.lo = N3.frac (861684803709) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G009082F02AtanValue.hi = N3.frac (430842401855) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723369607418 : Int) * 549755813888 = (861684803709 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082F02AtanPositive.lo) = q11EdgeS000G009082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723369607420 : Int) * 274877906944 = (430842401855 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082F02AtanPositive.hi) = q11EdgeS000G009082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082F02 : EV := ⟨⟨((3214304285163 : Rat) / 1099511627776), ((1607152142635 : Rat) / 549755813888)⟩, ⟨((3497587375267 : Rat) / 2199023255552), ((1748793687655 : Rat) / 1099511627776)⟩, ⟨((861684803709 : Rat) / 549755813888), ((430842401855 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G009082F02AtU_exact : edge q11EdgeS000G009082F02U q11EdgeS000G009082Y = q11EdgeS000G009082F02 := by
  refine q11Edge082_exact q11EdgeS000G009082F02U q11EdgeS000G009082Y q11EdgeS000G009082F02LogArgument q11EdgeS000G009082F02AtanArgument q11EdgeS000G009082F02LogValue q11EdgeS000G009082F02AtanValue q11EdgeS000G009082F02
    q11EdgeS000G009082F02LogArgument_exact q11EdgeS000G009082F02AtanArgument_exact q11EdgeS000G009082F02LogValue_exact q11EdgeS000G009082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082F02U = N3.frac (6133155949282415735389) (1250066367045031805000) := rfl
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
  have hInt18 : (0 : Int) * 1250066367045031805000 ≤ (6133155949282415735389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133155949282415735389 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082F02LogValue.lo = N3.frac (3497587375267) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G009082F02LogValue.hi = N3.frac (1748793687655) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497587375267 : Int) * (2199023255552 : Int) = (3497587375267 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F02LogValue.lo) = N3.frac (3497587375267) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1748793687655 : Int) * (1099511627776 : Int) = (1748793687655 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F02LogValue.hi) = N3.frac (1748793687655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082F02AtanValue.lo = N3.frac (861684803709) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G009082F02AtanValue.hi = N3.frac (430842401855) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497587375267 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298564119715 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298564119715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (549785002423085441203696566272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6133155949282415735389 : Int) * (1298564119715 : Int) * (549785002423085441203696566272000 : Int) = (1592859251270947075070816231618827 : Int) * 1250066367045031805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F02LogValue.lo) - (1 : Rat))) = N3.frac (1592859251270947075070816231618827) (549785002423085441203696566272000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147597665715177504701939712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (861684803709 : Int) * (2147597665715177504701939712 : Int) = (56164925241048078211640625 : Int) * 250013273409006361 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082F02AtanValue.lo) = N3.frac (56164925241048078211640625) (2147597665715177504701939712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (549785002423085441203696566272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147597665715177504701939712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (549785002423085441203696566272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1592859251270947075070816231618827 : Int) * 2147597665715177504701939712 + (56164925241048078211640625 : Int) * 549785002423085441203696566272000) * (549785002423085441203696566272000 : Int) = (1607237472132655383092996231618827 : Int) * 549785002423085441203696566272000 * 2147597665715177504701939712 := rfl
  have hBridge57 : ((q11EdgeS000G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F02AtanValue.lo)) = N3.frac (1607237472132655383092996231618827) (549785002423085441203696566272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1748793687655 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (649282059879 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F02LogValue.hi) - (1 : Rat)) = N3.frac (649282059879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6133155949282415735389 : Int) * (649282059879 : Int) * (1374462506057713603009241415680000 : Int) = (3982148128309230540586612517357931 : Int) * 1250066367045031805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F02LogValue.hi) - (1 : Rat))) = N3.frac (3982148128309230540586612517357931) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073798832857588752350969856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (430842401855 : Int) * (1073798832857588752350969856 : Int) = (28082462620556629285546875 : Int) * 250013273409006361 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082F02AtanValue.hi) = N3.frac (28082462620556629285546875) (1073798832857588752350969856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073798832857588752350969856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3982148128309230540586612517357931 : Int) * 1073798832857588752350969856 + (28082462620556629285546875 : Int) * 1374462506057713603009241415680000) * (1374462506057713603009241415680000 : Int) = (4018093680463543026072112517357931 : Int) * 1374462506057713603009241415680000 * 1073798832857588752350969856 := rfl
  have hBridge77 : ((q11EdgeS000G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F02AtanValue.hi)) = N3.frac (4018093680463543026072112517357931) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (549785002423085441203696566272000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3214304285163 : Int) * 549785002423085441203696566272000 ≤ (1607237472132655383092996231618827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285486492708798488171778515402752 rfl
  have hInt80 : (1607237472132655383092996231618827 : Int) * 1099511627776 < ((3214304285163 : Int)+1) * 549785002423085441203696566272000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264298509714286953031918050869247 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F02AtanValue.lo))) = N3.frac (3214304285163) 1099511627776 := root129_rdn_cert (3214304285163 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374462506057713603009241415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3214304285270 : Int)-1) * 1374462506057713603009241415680000 < (4018093680463543026072112517357931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51297235842705290067639015571455 rfl
  have hInt84 : (4018093680463543026072112517357931 : Int) * 1099511627776 ≤ (3214304285270 : Int) * 1374462506057713603009241415680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1323165270215008312941602400108544 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F02AtanValue.hi))) = N3.frac (3214304285270) 1099511627776 := root129_rup_cert (3214304285270 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082F02.g.lo = N3.frac (3214304285163) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3214304285163 : Int) * 1099511627776 = (3214304285163 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F02AtanValue.lo))) = q11EdgeS000G009082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082F02.g.hi = N3.frac (1607152142635) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3214304285270 : Int) * 549755813888 = (1607152142635 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082F02AtanValue.hi))) = q11EdgeS000G009082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082F02.l.lo = N3.frac (3497587375267) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497587375267 : Int) * 2199023255552 = (3497587375267 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F02LogValue.lo) = q11EdgeS000G009082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082F02.l.hi = N3.frac (1748793687655) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1748793687655 : Int) * 1099511627776 = (1748793687655 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082F02LogValue.hi) = q11EdgeS000G009082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082F02.a.lo = N3.frac (861684803709) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (861684803709 : Int) * 549755813888 = (861684803709 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G009082F02AtanValue.lo = q11EdgeS000G009082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082F02.a.hi = N3.frac (430842401855) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (430842401855 : Int) * 274877906944 = (430842401855 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G009082F02AtanValue.hi = q11EdgeS000G009082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082F02_exact : edge (q11EdgeS000G009082X + frequencyEdge 2) q11EdgeS000G009082Y = q11EdgeS000G009082F02 := by
  rw [q11EdgeS000G009082F02U_exact]
  exact q11EdgeS000G009082F02AtU_exact

end Li2Lean.P0.Q11Data
end
