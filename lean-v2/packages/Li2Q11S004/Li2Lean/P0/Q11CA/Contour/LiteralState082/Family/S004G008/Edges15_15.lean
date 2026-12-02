/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G008.Coordinates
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
def q11EdgeS004G008082E2U : Rat := ((15948559176242774129 : Rat) / 85473823748375605000)
def q11EdgeS004G008082E2LogArgument : Rat := ((3265135181896282451953138154685711708641 : Rat) / 7305774546168377558641876159116025000000)
def q11EdgeS004G008082E2AtanArgument : Rat := ((15948559176242774129 : Rat) / 54870562618750000000)
theorem q11EdgeS004G008082E2U_exact : q11EdgeS004G008082X - 2 = q11EdgeS004G008082E2U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186896206672993984129 : Int) * 1 - (2 : Int) * 85473823748375605000) * (85473823748375605000 : Int) = (15948559176242774129 : Int) * 85473823748375605000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082X - (2 : Rat)) = N3.frac (15948559176242774129) (85473823748375605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082E2U = N3.frac (15948559176242774129) (85473823748375605000) := rfl
  have hInt9 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15948559176242774129 : Int) * 85473823748375605000 = (15948559176242774129 : Int) * 85473823748375605000 := rfl
  have hBridge12 : (q11EdgeS004G008082X - (2 : Rat)) = q11EdgeS004G008082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G008082E2LogArgument_exact : q11EdgeS004G008082E2U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082E2LogArgument := by
  have hBridge1 : q11EdgeS004G008082E2U = N3.frac (15948559176242774129) (85473823748375605000) := rfl
  have hInt2 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15948559176242774129 : Int) * (15948559176242774129 : Int) * (7305774546168377558641876159116025000000 : Int) = (254356539798117594101575654685711708641 : Int) * 85473823748375605000 * 85473823748375605000 := rfl
  have hBridge6 : (q11EdgeS004G008082E2U * q11EdgeS004G008082E2U) = N3.frac (254356539798117594101575654685711708641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E2U ^ 2) = (q11EdgeS004G008082E2U * q11EdgeS004G008082E2U) := pow_two q11EdgeS004G008082E2U
  have hBridge8 : (q11EdgeS004G008082E2U ^ 2) = N3.frac (254356539798117594101575654685711708641) (7305774546168377558641876159116025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt10 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10974112523750000 : Int) * (10974112523750000 : Int) * (292230981846735102345675046364641 : Int) = (120431145683926594314062500000000 : Int) * 17094764749675121 * 17094764749675121 := rfl
  have hBridge14 : (q11EdgeS004G008082Y * q11EdgeS004G008082Y) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G008082Y ^ 2) = (q11EdgeS004G008082Y * q11EdgeS004G008082Y) := pow_two q11EdgeS004G008082Y
  have hBridge16 : (q11EdgeS004G008082Y ^ 2) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := hBridge15.trans hBridge14
  have hInt17 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((254356539798117594101575654685711708641 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 7305774546168377558641876159116025000000) * (7305774546168377558641876159116025000000 : Int) = (3265135181896282451953138154685711708641 : Int) * 7305774546168377558641876159116025000000 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082E2U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (3265135181896282451953138154685711708641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082E2LogArgument = N3.frac (3265135181896282451953138154685711708641) (7305774546168377558641876159116025000000) := rfl
  have hInt23 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3265135181896282451953138154685711708641 : Int) * 7305774546168377558641876159116025000000 = (3265135181896282451953138154685711708641 : Int) * 7305774546168377558641876159116025000000 := rfl
  have hBridge26 : ((q11EdgeS004G008082E2U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082E2AtanArgument_exact : q11EdgeS004G008082E2U / q11EdgeS004G008082Y = q11EdgeS004G008082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G008082E2U = N3.frac (15948559176242774129) (85473823748375605000) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15948559176242774129 : Int) * 17094764749675121 * (54870562618750000000 : Int) = (15948559176242774129 : Int) * 85473823748375605000 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082E2U / q11EdgeS004G008082Y) = N3.frac (15948559176242774129) (54870562618750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082E2AtanArgument = N3.frac (15948559176242774129) (54870562618750000000) := rfl
  have hInt10 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15948559176242774129 : Int) * 54870562618750000000 = (15948559176242774129 : Int) * 54870562618750000000 := rfl
  have hBridge13 : (q11EdgeS004G008082E2U / q11EdgeS004G008082Y) = q11EdgeS004G008082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082E2LogK : Int := -1
def q11EdgeS004G008082E2LogDown : Rat := ((982799038231 : Rat) / 1099511627776)
def q11EdgeS004G008082E2LogUp : Rat := ((122849879779 : Rat) / 137438953472)
def q11EdgeS004G008082E2LogY : Rat := ((-116712589545 : Rat) / 2082310666007)
theorem q11EdgeS004G008082E2LogK_exact : logRed q11EdgeS004G008082E2LogArgument = q11EdgeS004G008082E2LogK := by
  have hBridge1 : q11EdgeS004G008082E2LogArgument = N3.frac (3265135181896282451953138154685711708641) (7305774546168377558641876159116025000000) := rfl
  have hInt2 : (7305774546168377558641876159116025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (967156090749600057159425548333375156961 : Int) * 3265135181896282451953138154685711708641 + (-432246486438319969562239140186612560355 : Int) * 7305774546168377558641876159116025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082E2LogArgument.num = (3265135181896282451953138154685711708641 : Int) ∧ q11EdgeS004G008082E2LogArgument.den = (7305774546168377558641876159116025000000 : Nat) := N3.canonical hInt2 (967156090749600057159425548333375156961) (-432246486438319969562239140186612560355) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3265135181896282451953138154685711708641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3265135181896282451953138154685711708641 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3265135181896282451953138154685711708641 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7305774546168377558641876159116025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7305774546168377558641876159116025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7305774546168377558641876159116025000000 = 132 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3652887273084188779320938079558012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3265135181896282451953138154685711708641 : Int) * 2 * (3652887273084188779320938079558012500000 : Int) = (3265135181896282451953138154685711708641 : Int) * 7305774546168377558641876159116025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G008082E2LogArgument / pow2z (-1 : Int)) = N3.frac (3265135181896282451953138154685711708641) (3652887273084188779320938079558012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3652887273084188779320938079558012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3652887273084188779320938079558012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (3265135181896282451953138154685711708641 : Int) * 3 ≤ (4 : Int) * 3652887273084188779320938079558012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4816143546647907761424337854174914874077 rfl
  have hBridge43 : (q11EdgeS004G008082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (3652887273084188779320938079558012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3652887273084188779320938079558012499999 rfl
  have hInt46 : (2 : Int) * 3652887273084188779320938079558012500000 ≤ (3265135181896282451953138154685711708641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2489630999520469797217538304941110125923 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G008082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (131 : Int) - 132 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G008082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3265135181896282451953138154685711708641 : Int) - (Nat.log2 7305774546168377558641876159116025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G008082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G008082E2LogDown_exact : rdn (q11EdgeS004G008082E2LogArgument / pow2z q11EdgeS004G008082E2LogK) = q11EdgeS004G008082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G008082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G008082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G008082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G008082E2LogArgument = N3.frac (3265135181896282451953138154685711708641) (7305774546168377558641876159116025000000) := rfl
  have hInt11 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3652887273084188779320938079558012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3265135181896282451953138154685711708641 : Int) * 2 * (3652887273084188779320938079558012500000 : Int) = (3265135181896282451953138154685711708641 : Int) * 7305774546168377558641876159116025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082E2LogArgument / pow2z q11EdgeS004G008082E2LogK) = N3.frac (3265135181896282451953138154685711708641) (3652887273084188779320938079558012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3652887273084188779320938079558012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (982799038231 : Int) * 3652887273084188779320938079558012500000 ≤ (3265135181896282451953138154685711708641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2066379740599597059580915887052267312416 rfl
  have hInt19 : (3265135181896282451953138154685711708641 : Int) * 1099511627776 < ((982799038231 : Int)+1) * 3652887273084188779320938079558012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1586507532484591719740022192505745187583 rfl
  have hBridge20 : (rdn (q11EdgeS004G008082E2LogArgument / pow2z q11EdgeS004G008082E2LogK)) = N3.frac (982799038231) 1099511627776 := root129_rdn_cert (982799038231 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G008082E2LogDown = N3.frac (982799038231) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (982799038231 : Int) * 1099511627776 = (982799038231 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G008082E2LogArgument / pow2z q11EdgeS004G008082E2LogK)) = q11EdgeS004G008082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G008082E2LogUp_exact : rup (q11EdgeS004G008082E2LogArgument / pow2z q11EdgeS004G008082E2LogK) = q11EdgeS004G008082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G008082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G008082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G008082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G008082E2LogArgument = N3.frac (3265135181896282451953138154685711708641) (7305774546168377558641876159116025000000) := rfl
  have hInt18 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3652887273084188779320938079558012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3265135181896282451953138154685711708641 : Int) * 2 * (3652887273084188779320938079558012500000 : Int) = (3265135181896282451953138154685711708641 : Int) * 7305774546168377558641876159116025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G008082E2LogArgument / pow2z q11EdgeS004G008082E2LogK) = N3.frac (3265135181896282451953138154685711708641) (3652887273084188779320938079558012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3652887273084188779320938079558012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((982799038232 : Int)-1) * 3652887273084188779320938079558012500000 < (3265135181896282451953138154685711708641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2066379740599597059580915887052267312415 rfl
  have hInt26 : (3265135181896282451953138154685711708641 : Int) * 1099511627776 ≤ (982799038232 : Int) * 3652887273084188779320938079558012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1586507532484591719740022192505745187584 rfl
  have hBridge27 : (rup (q11EdgeS004G008082E2LogArgument / pow2z q11EdgeS004G008082E2LogK)) = N3.frac (982799038232) 1099511627776 := root129_rup_cert (982799038232 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G008082E2LogUp = N3.frac (122849879779) (137438953472) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (982799038232 : Int) * 137438953472 = (122849879779 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G008082E2LogArgument / pow2z q11EdgeS004G008082E2LogK)) = q11EdgeS004G008082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G008082E2LogY_exact : logCoordinate q11EdgeS004G008082E2LogDown = q11EdgeS004G008082E2LogY := by
  have hBridge1 : q11EdgeS004G008082E2LogDown = N3.frac (982799038231) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((982799038231 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-116712589545 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082E2LogDown - (1 : Rat)) = N3.frac (-116712589545) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((982799038231 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2082310666007 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082E2LogDown + (1 : Rat)) = N3.frac (2082310666007) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-116712589545 : Int) * 1099511627776 * (2082310666007 : Int) = (-116712589545 : Int) * 1099511627776 * (2082310666007 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082E2LogDown - (1 : Rat)) / (q11EdgeS004G008082E2LogDown + (1 : Rat))) = N3.frac (-116712589545) (2082310666007) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082E2LogDown = ((q11EdgeS004G008082E2LogDown - (1 : Rat)) / (q11EdgeS004G008082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082E2LogDown = N3.frac (-116712589545) (2082310666007) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082E2LogY = N3.frac (-116712589545) (2082310666007) := rfl
  have hInt23 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-116712589545 : Int) * 2082310666007 = (-116712589545 : Int) * 2082310666007 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082E2LogDown = q11EdgeS004G008082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082E2LogH0 : Rat := ((118141197473815170252946632091611712166265718971739158768403929358190582355328486826997659855799366336312498397402834452877148 : Rat) / 118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173)
def q11EdgeS004G008082E2LogH1 : Rat := ((27269338150801555827156313592882919172845432358966783775649798351023260400448679921278926647487101997 : Rat) / 81653756481387121813523694362703919673458504548533306167694400736167322838220220602509764136534693031)
def q11EdgeS004G008082E2LogH2 : Rat := ((6291289926366743820951182275274448140785207087709480546062733041702073226848 : Rat) / 31385848316328325006383364271459570313674077884673515208523154309585542514865)
def q11EdgeS004G008082E2LogH3 : Rat := ((207318173777418233727915265154524835414421795986711 : Rat) / 1447680817614482355598388643277731590657984727088877)
def q11EdgeS004G008082E2LogH4 : Rat := ((47818791264456371748327764 : Rat) / 429265753266885074627080851)
def q11EdgeS004G008082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082E2LogP1 : Rat := ((13621828558299643307025 : Rat) / 4336017709766515905324049)
def q11EdgeS004G008082E2LogP2 : Rat := ((185554213271707738877783200151344878414350625 : Rat) / 18801049579408861761018034328282228450103697754401)
def q11EdgeS004G008082E2LogP3 : Rat := ((2527587681457371168972150719300843707285975560519521309492875640625 : Rat) / 81521683938515129886710037068726156658893708791359779762397803401520889649)
def q11EdgeS004G008082E2LogP4 : Rat := ((34430366062882400380778225143486179917060731867498703494497007291254573751383940437890625 : Rat) / 353479465287390137720881793777939046205448071638672321072270133057001397568052903041167810114868801)
def q11EdgeS004G008082E2LogP5 : Rat := ((469004543708082334051638313077860199897648152860806729203857845395536783528436009719450984988753923490244140625 : Rat) / 1532693221524922043897916960666939550163426432334137047963948155118546204708632827425492696641828416752251109654693025095249)
def q11EdgeS004G008082E2LogP6 : Rat := ((6388699487455049225886343566567154619747214622283245361830778245029289373789423453263475109479468839443378527226353553371504150390625 : Rat) / 6645784952171155699467052135938097350464655520780481249177092087837454241700813387000239942805520958708898129653306608496152557225107118524435343201)
theorem q11EdgeS004G008082E2LogH6_exact : hsum (q11EdgeS004G008082E2LogY ^ 2) 6 0 = q11EdgeS004G008082E2LogH6 := by
  have hBridge1 : q11EdgeS004G008082E2LogY = N3.frac (-116712589545) (2082310666007) := rfl
  have hInt2 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116712589545 : Int) * (-116712589545 : Int) * (4336017709766515905324049 : Int) = (13621828558299643307025 : Int) * 2082310666007 * 2082310666007 := rfl
  have hBridge6 : (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) = N3.frac (13621828558299643307025) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E2LogY ^ 2) = (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) := pow_two q11EdgeS004G008082E2LogY
  have hBridge8 : (q11EdgeS004G008082E2LogY ^ 2) = N3.frac (13621828558299643307025) (4336017709766515905324049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082E2LogH5_exact : hsum (q11EdgeS004G008082E2LogY ^ 2) 5 1 = q11EdgeS004G008082E2LogH5 := by
  have hBridge1 : q11EdgeS004G008082E2LogY = N3.frac (-116712589545) (2082310666007) := rfl
  have hInt2 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116712589545 : Int) * (-116712589545 : Int) * (4336017709766515905324049 : Int) = (13621828558299643307025 : Int) * 2082310666007 * 2082310666007 := rfl
  have hBridge6 : (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) = N3.frac (13621828558299643307025) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E2LogY ^ 2) = (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) := pow_two q11EdgeS004G008082E2LogY
  have hBridge8 : (q11EdgeS004G008082E2LogY ^ 2) = N3.frac (13621828558299643307025) (4336017709766515905324049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13621828558299643307025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4336017709766515905324049 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH6)) = q11EdgeS004G008082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082E2LogY ^ 2) 5 0 q11EdgeS004G008082E2LogH6 q11EdgeS004G008082E2LogH5 q11EdgeS004G008082E2LogH6_exact hBridge32
theorem q11EdgeS004G008082E2LogH4_exact : hsum (q11EdgeS004G008082E2LogY ^ 2) 4 2 = q11EdgeS004G008082E2LogH4 := by
  have hBridge1 : q11EdgeS004G008082E2LogY = N3.frac (-116712589545) (2082310666007) := rfl
  have hInt2 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116712589545 : Int) * (-116712589545 : Int) * (4336017709766515905324049 : Int) = (13621828558299643307025 : Int) * 2082310666007 * 2082310666007 := rfl
  have hBridge6 : (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) = N3.frac (13621828558299643307025) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E2LogY ^ 2) = (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) := pow_two q11EdgeS004G008082E2LogY
  have hBridge8 : (q11EdgeS004G008082E2LogY ^ 2) = N3.frac (13621828558299643307025) (4336017709766515905324049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E2LogH4 = N3.frac (47818791264456371748327764) (429265753266885074627080851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47696194807431674958564539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13621828558299643307025 : Int) * (1 : Int) * (47696194807431674958564539 : Int) = (13621828558299643307025 : Int) * 4336017709766515905324049 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH5) = N3.frac (13621828558299643307025) (47696194807431674958564539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47696194807431674958564539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (429265753266885074627080851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47696194807431674958564539 + (13621828558299643307025 : Int) * 9) * (429265753266885074627080851 : Int) = (47818791264456371748327764 : Int) * 9 * 47696194807431674958564539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH5)) = N3.frac (47818791264456371748327764) (429265753266885074627080851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429265753266885074627080851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (429265753266885074627080851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47818791264456371748327764 : Int) * 429265753266885074627080851 = (47818791264456371748327764 : Int) * 429265753266885074627080851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH5)) = q11EdgeS004G008082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082E2LogY ^ 2) 4 1 q11EdgeS004G008082E2LogH5 q11EdgeS004G008082E2LogH4 q11EdgeS004G008082E2LogH5_exact hBridge32
theorem q11EdgeS004G008082E2LogH3_exact : hsum (q11EdgeS004G008082E2LogY ^ 2) 3 3 = q11EdgeS004G008082E2LogH3 := by
  have hBridge1 : q11EdgeS004G008082E2LogY = N3.frac (-116712589545) (2082310666007) := rfl
  have hInt2 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116712589545 : Int) * (-116712589545 : Int) * (4336017709766515905324049 : Int) = (13621828558299643307025 : Int) * 2082310666007 * 2082310666007 := rfl
  have hBridge6 : (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) = N3.frac (13621828558299643307025) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E2LogY ^ 2) = (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) := pow_two q11EdgeS004G008082E2LogY
  have hBridge8 : (q11EdgeS004G008082E2LogY ^ 2) = N3.frac (13621828558299643307025) (4336017709766515905324049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E2LogH3 = N3.frac (207318173777418233727915265154524835414421795986711) (1447680817614482355598388643277731590657984727088877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082E2LogH4 = N3.frac (47818791264456371748327764) (429265753266885074627080851) := rfl
  have hInt19 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429265753266885074627080851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (206811545373497479371198377611104512951140675298411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13621828558299643307025 : Int) * (47818791264456371748327764 : Int) * (206811545373497479371198377611104512951140675298411 : Int) = (72375486274393479530983934774331780468731526900 : Int) * 4336017709766515905324049 * 429265753266885074627080851 := rfl
  have hBridge23 : ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH4) = N3.frac (72375486274393479530983934774331780468731526900) (206811545373497479371198377611104512951140675298411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (206811545373497479371198377611104512951140675298411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1447680817614482355598388643277731590657984727088877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 206811545373497479371198377611104512951140675298411 + (72375486274393479530983934774331780468731526900 : Int) * 7) * (1447680817614482355598388643277731590657984727088877 : Int) = (207318173777418233727915265154524835414421795986711 : Int) * 7 * 206811545373497479371198377611104512951140675298411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH4)) = N3.frac (207318173777418233727915265154524835414421795986711) (1447680817614482355598388643277731590657984727088877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1447680817614482355598388643277731590657984727088877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1447680817614482355598388643277731590657984727088877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (207318173777418233727915265154524835414421795986711 : Int) * 1447680817614482355598388643277731590657984727088877 = (207318173777418233727915265154524835414421795986711 : Int) * 1447680817614482355598388643277731590657984727088877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH4)) = q11EdgeS004G008082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082E2LogY ^ 2) 3 2 q11EdgeS004G008082E2LogH4 q11EdgeS004G008082E2LogH3 q11EdgeS004G008082E2LogH4_exact hBridge32
theorem q11EdgeS004G008082E2LogH2_exact : hsum (q11EdgeS004G008082E2LogY ^ 2) 2 4 = q11EdgeS004G008082E2LogH2 := by
  have hBridge1 : q11EdgeS004G008082E2LogY = N3.frac (-116712589545) (2082310666007) := rfl
  have hInt2 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116712589545 : Int) * (-116712589545 : Int) * (4336017709766515905324049 : Int) = (13621828558299643307025 : Int) * 2082310666007 * 2082310666007 := rfl
  have hBridge6 : (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) = N3.frac (13621828558299643307025) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E2LogY ^ 2) = (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) := pow_two q11EdgeS004G008082E2LogY
  have hBridge8 : (q11EdgeS004G008082E2LogY ^ 2) = N3.frac (13621828558299643307025) (4336017709766515905324049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E2LogH2 = N3.frac (6291289926366743820951182275274448140785207087709480546062733041702073226848) (31385848316328325006383364271459570313674077884673515208523154309585542514865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082E2LogH3 = N3.frac (207318173777418233727915265154524835414421795986711) (1447680817614482355598388643277731590657984727088877) := rfl
  have hInt19 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1447680817614482355598388643277731590657984727088877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6277169663265665001276672854291914062734815576934703041704630861917108502973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13621828558299643307025 : Int) * (207318173777418233727915265154524835414421795986711 : Int) * (6277169663265665001276672854291914062734815576934703041704630861917108502973 : Int) = (2824052620215763934901884196506815610078302154955500871620435956992944775 : Int) * 4336017709766515905324049 * 1447680817614482355598388643277731590657984727088877 := rfl
  have hBridge23 : ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH3) = N3.frac (2824052620215763934901884196506815610078302154955500871620435956992944775) (6277169663265665001276672854291914062734815576934703041704630861917108502973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6277169663265665001276672854291914062734815576934703041704630861917108502973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31385848316328325006383364271459570313674077884673515208523154309585542514865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6277169663265665001276672854291914062734815576934703041704630861917108502973 + (2824052620215763934901884196506815610078302154955500871620435956992944775 : Int) * 5) * (31385848316328325006383364271459570313674077884673515208523154309585542514865 : Int) = (6291289926366743820951182275274448140785207087709480546062733041702073226848 : Int) * 5 * 6277169663265665001276672854291914062734815576934703041704630861917108502973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH3)) = N3.frac (6291289926366743820951182275274448140785207087709480546062733041702073226848) (31385848316328325006383364271459570313674077884673515208523154309585542514865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31385848316328325006383364271459570313674077884673515208523154309585542514865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31385848316328325006383364271459570313674077884673515208523154309585542514865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6291289926366743820951182275274448140785207087709480546062733041702073226848 : Int) * 31385848316328325006383364271459570313674077884673515208523154309585542514865 = (6291289926366743820951182275274448140785207087709480546062733041702073226848 : Int) * 31385848316328325006383364271459570313674077884673515208523154309585542514865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH3)) = q11EdgeS004G008082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082E2LogY ^ 2) 2 3 q11EdgeS004G008082E2LogH3 q11EdgeS004G008082E2LogH2 q11EdgeS004G008082E2LogH3_exact hBridge32
theorem q11EdgeS004G008082E2LogH1_exact : hsum (q11EdgeS004G008082E2LogY ^ 2) 1 5 = q11EdgeS004G008082E2LogH1 := by
  have hBridge1 : q11EdgeS004G008082E2LogY = N3.frac (-116712589545) (2082310666007) := rfl
  have hInt2 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116712589545 : Int) * (-116712589545 : Int) * (4336017709766515905324049 : Int) = (13621828558299643307025 : Int) * 2082310666007 * 2082310666007 := rfl
  have hBridge6 : (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) = N3.frac (13621828558299643307025) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E2LogY ^ 2) = (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) := pow_two q11EdgeS004G008082E2LogY
  have hBridge8 : (q11EdgeS004G008082E2LogY ^ 2) = N3.frac (13621828558299643307025) (4336017709766515905324049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E2LogH1 = N3.frac (27269338150801555827156313592882919172845432358966783775649798351023260400448679921278926647487101997) (81653756481387121813523694362703919673458504548533306167694400736167322838220220602509764136534693031) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082E2LogH2 = N3.frac (6291289926366743820951182275274448140785207087709480546062733041702073226848) (31385848316328325006383364271459570313674077884673515208523154309585542514865) := rfl
  have hInt19 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31385848316328325006383364271459570313674077884673515208523154309585542514865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27217918827129040604507898120901306557819501516177768722564800245389107612740073534169921378844897677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13621828558299643307025 : Int) * (6291289926366743820951182275274448140785207087709480546062733041702073226848 : Int) * (27217918827129040604507898120901306557819501516177768722564800245389107612740073534169921378844897677 : Int) = (17139774557505074216138490660537538341976947596338351028332701878050929236202129036335089547401440 : Int) * 4336017709766515905324049 * 31385848316328325006383364271459570313674077884673515208523154309585542514865 := rfl
  have hBridge23 : ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH2) = N3.frac (17139774557505074216138490660537538341976947596338351028332701878050929236202129036335089547401440) (27217918827129040604507898120901306557819501516177768722564800245389107612740073534169921378844897677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27217918827129040604507898120901306557819501516177768722564800245389107612740073534169921378844897677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81653756481387121813523694362703919673458504548533306167694400736167322838220220602509764136534693031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27217918827129040604507898120901306557819501516177768722564800245389107612740073534169921378844897677 + (17139774557505074216138490660537538341976947596338351028332701878050929236202129036335089547401440 : Int) * 3) * (81653756481387121813523694362703919673458504548533306167694400736167322838220220602509764136534693031 : Int) = (27269338150801555827156313592882919172845432358966783775649798351023260400448679921278926647487101997 : Int) * 3 * 27217918827129040604507898120901306557819501516177768722564800245389107612740073534169921378844897677 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH2)) = N3.frac (27269338150801555827156313592882919172845432358966783775649798351023260400448679921278926647487101997) (81653756481387121813523694362703919673458504548533306167694400736167322838220220602509764136534693031) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81653756481387121813523694362703919673458504548533306167694400736167322838220220602509764136534693031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81653756481387121813523694362703919673458504548533306167694400736167322838220220602509764136534693031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27269338150801555827156313592882919172845432358966783775649798351023260400448679921278926647487101997 : Int) * 81653756481387121813523694362703919673458504548533306167694400736167322838220220602509764136534693031 = (27269338150801555827156313592882919172845432358966783775649798351023260400448679921278926647487101997 : Int) * 81653756481387121813523694362703919673458504548533306167694400736167322838220220602509764136534693031 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH2)) = q11EdgeS004G008082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082E2LogY ^ 2) 1 4 q11EdgeS004G008082E2LogH2 q11EdgeS004G008082E2LogH1 q11EdgeS004G008082E2LogH2_exact hBridge32
theorem q11EdgeS004G008082E2LogH0_exact : hsum (q11EdgeS004G008082E2LogY ^ 2) 0 6 = q11EdgeS004G008082E2LogH0 := by
  have hBridge1 : q11EdgeS004G008082E2LogY = N3.frac (-116712589545) (2082310666007) := rfl
  have hInt2 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116712589545 : Int) * (-116712589545 : Int) * (4336017709766515905324049 : Int) = (13621828558299643307025 : Int) * 2082310666007 * 2082310666007 := rfl
  have hBridge6 : (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) = N3.frac (13621828558299643307025) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E2LogY ^ 2) = (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) := pow_two q11EdgeS004G008082E2LogY
  have hBridge8 : (q11EdgeS004G008082E2LogY ^ 2) = N3.frac (13621828558299643307025) (4336017709766515905324049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082E2LogH0 = N3.frac (118141197473815170252946632091611712166265718971739158768403929358190582355328486826997659855799366336312498397402834452877148) (118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082E2LogH1 = N3.frac (27269338150801555827156313592882919172845432358966783775649798351023260400448679921278926647487101997) (81653756481387121813523694362703919673458504548533306167694400736167322838220220602509764136534693031) := rfl
  have hInt19 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81653756481387121813523694362703919673458504548533306167694400736167322838220220602509764136534693031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13621828558299643307025 : Int) * (27269338150801555827156313592882919172845432358966783775649798351023260400448679921278926647487101997 : Int) * (118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173 : Int) = (123819416396172872807026120257366803681883682010606075179921414062524592763759115234722214378578246389162953991471520542975 : Int) * 4336017709766515905324049 * 81653756481387121813523694362703919673458504548533306167694400736167322838220220602509764136534693031 := rfl
  have hBridge23 : ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH1) = N3.frac (123819416396172872807026120257366803681883682010606075179921414062524592763759115234722214378578246389162953991471520542975) (118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173 + (123819416396172872807026120257366803681883682010606075179921414062524592763759115234722214378578246389162953991471520542975 : Int) * 1) * (118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173 : Int) = (118141197473815170252946632091611712166265718971739158768403929358190582355328486826997659855799366336312498397402834452877148 : Int) * 1 * 118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH1)) = N3.frac (118141197473815170252946632091611712166265718971739158768403929358190582355328486826997659855799366336312498397402834452877148) (118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118141197473815170252946632091611712166265718971739158768403929358190582355328486826997659855799366336312498397402834452877148 : Int) * 118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173 = (118141197473815170252946632091611712166265718971739158768403929358190582355328486826997659855799366336312498397402834452877148 : Int) * 118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082E2LogY ^ 2) * q11EdgeS004G008082E2LogH1)) = q11EdgeS004G008082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082E2LogY ^ 2) 0 5 q11EdgeS004G008082E2LogH1 q11EdgeS004G008082E2LogH0 q11EdgeS004G008082E2LogH1_exact hBridge32
theorem q11EdgeS004G008082E2LogP0_exact : (q11EdgeS004G008082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082E2LogP0 := by
  have hBridge1 : q11EdgeS004G008082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082E2LogP1_exact : (q11EdgeS004G008082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082E2LogP1 := by
  have hBridge1 : q11EdgeS004G008082E2LogP1 = N3.frac (13621828558299643307025) (4336017709766515905324049) := rfl
  have hBridge2 : q11EdgeS004G008082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082E2LogY = N3.frac (-116712589545) (2082310666007) := rfl
  have hInt4 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116712589545 : Int) * (-116712589545 : Int) * (4336017709766515905324049 : Int) = (13621828558299643307025 : Int) * 2082310666007 * 2082310666007 := rfl
  have hBridge8 : (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) = N3.frac (13621828558299643307025) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E2LogY ^ 2) = (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) := pow_two q11EdgeS004G008082E2LogY
  have hBridge10 : (q11EdgeS004G008082E2LogY ^ 2) = N3.frac (13621828558299643307025) (4336017709766515905324049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13621828558299643307025 : Int) * (4336017709766515905324049 : Int) = (13621828558299643307025 : Int) * 1 * 4336017709766515905324049 := rfl
  have hBridge15 : (q11EdgeS004G008082E2LogP0 * (q11EdgeS004G008082E2LogY ^ 2)) = N3.frac (13621828558299643307025) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13621828558299643307025 : Int) * 4336017709766515905324049 = (13621828558299643307025 : Int) * 4336017709766515905324049 := rfl
  have hBridge19 : (q11EdgeS004G008082E2LogP0 * (q11EdgeS004G008082E2LogY ^ 2)) = q11EdgeS004G008082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E2LogY ^ 2) 0 q11EdgeS004G008082E2LogP0 q11EdgeS004G008082E2LogP1 q11EdgeS004G008082E2LogP0_exact hBridge19
theorem q11EdgeS004G008082E2LogP2_exact : (q11EdgeS004G008082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082E2LogP2 := by
  have hBridge1 : q11EdgeS004G008082E2LogP2 = N3.frac (185554213271707738877783200151344878414350625) (18801049579408861761018034328282228450103697754401) := rfl
  have hBridge2 : q11EdgeS004G008082E2LogP1 = N3.frac (13621828558299643307025) (4336017709766515905324049) := rfl
  have hBridge3 : q11EdgeS004G008082E2LogY = N3.frac (-116712589545) (2082310666007) := rfl
  have hInt4 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116712589545 : Int) * (-116712589545 : Int) * (4336017709766515905324049 : Int) = (13621828558299643307025 : Int) * 2082310666007 * 2082310666007 := rfl
  have hBridge8 : (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) = N3.frac (13621828558299643307025) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E2LogY ^ 2) = (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) := pow_two q11EdgeS004G008082E2LogY
  have hBridge10 : (q11EdgeS004G008082E2LogY ^ 2) = N3.frac (13621828558299643307025) (4336017709766515905324049) := hBridge9.trans hBridge8
  have hInt11 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18801049579408861761018034328282228450103697754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13621828558299643307025 : Int) * (13621828558299643307025 : Int) * (18801049579408861761018034328282228450103697754401 : Int) = (185554213271707738877783200151344878414350625 : Int) * 4336017709766515905324049 * 4336017709766515905324049 := rfl
  have hBridge15 : (q11EdgeS004G008082E2LogP1 * (q11EdgeS004G008082E2LogY ^ 2)) = N3.frac (185554213271707738877783200151344878414350625) (18801049579408861761018034328282228450103697754401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18801049579408861761018034328282228450103697754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18801049579408861761018034328282228450103697754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185554213271707738877783200151344878414350625 : Int) * 18801049579408861761018034328282228450103697754401 = (185554213271707738877783200151344878414350625 : Int) * 18801049579408861761018034328282228450103697754401 := rfl
  have hBridge19 : (q11EdgeS004G008082E2LogP1 * (q11EdgeS004G008082E2LogY ^ 2)) = q11EdgeS004G008082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E2LogY ^ 2) 1 q11EdgeS004G008082E2LogP1 q11EdgeS004G008082E2LogP2 q11EdgeS004G008082E2LogP1_exact hBridge19
theorem q11EdgeS004G008082E2LogP3_exact : (q11EdgeS004G008082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082E2LogP3 := by
  have hBridge1 : q11EdgeS004G008082E2LogP3 = N3.frac (2527587681457371168972150719300843707285975560519521309492875640625) (81521683938515129886710037068726156658893708791359779762397803401520889649) := rfl
  have hBridge2 : q11EdgeS004G008082E2LogP2 = N3.frac (185554213271707738877783200151344878414350625) (18801049579408861761018034328282228450103697754401) := rfl
  have hBridge3 : q11EdgeS004G008082E2LogY = N3.frac (-116712589545) (2082310666007) := rfl
  have hInt4 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116712589545 : Int) * (-116712589545 : Int) * (4336017709766515905324049 : Int) = (13621828558299643307025 : Int) * 2082310666007 * 2082310666007 := rfl
  have hBridge8 : (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) = N3.frac (13621828558299643307025) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E2LogY ^ 2) = (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) := pow_two q11EdgeS004G008082E2LogY
  have hBridge10 : (q11EdgeS004G008082E2LogY ^ 2) = N3.frac (13621828558299643307025) (4336017709766515905324049) := hBridge9.trans hBridge8
  have hInt11 : (18801049579408861761018034328282228450103697754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81521683938515129886710037068726156658893708791359779762397803401520889649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185554213271707738877783200151344878414350625 : Int) * (13621828558299643307025 : Int) * (81521683938515129886710037068726156658893708791359779762397803401520889649 : Int) = (2527587681457371168972150719300843707285975560519521309492875640625 : Int) * 18801049579408861761018034328282228450103697754401 * 4336017709766515905324049 := rfl
  have hBridge15 : (q11EdgeS004G008082E2LogP2 * (q11EdgeS004G008082E2LogY ^ 2)) = N3.frac (2527587681457371168972150719300843707285975560519521309492875640625) (81521683938515129886710037068726156658893708791359779762397803401520889649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81521683938515129886710037068726156658893708791359779762397803401520889649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81521683938515129886710037068726156658893708791359779762397803401520889649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2527587681457371168972150719300843707285975560519521309492875640625 : Int) * 81521683938515129886710037068726156658893708791359779762397803401520889649 = (2527587681457371168972150719300843707285975560519521309492875640625 : Int) * 81521683938515129886710037068726156658893708791359779762397803401520889649 := rfl
  have hBridge19 : (q11EdgeS004G008082E2LogP2 * (q11EdgeS004G008082E2LogY ^ 2)) = q11EdgeS004G008082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E2LogY ^ 2) 2 q11EdgeS004G008082E2LogP2 q11EdgeS004G008082E2LogP3 q11EdgeS004G008082E2LogP2_exact hBridge19
theorem q11EdgeS004G008082E2LogP4_exact : (q11EdgeS004G008082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082E2LogP4 := by
  have hBridge1 : q11EdgeS004G008082E2LogP4 = N3.frac (34430366062882400380778225143486179917060731867498703494497007291254573751383940437890625) (353479465287390137720881793777939046205448071638672321072270133057001397568052903041167810114868801) := rfl
  have hBridge2 : q11EdgeS004G008082E2LogP3 = N3.frac (2527587681457371168972150719300843707285975560519521309492875640625) (81521683938515129886710037068726156658893708791359779762397803401520889649) := rfl
  have hBridge3 : q11EdgeS004G008082E2LogY = N3.frac (-116712589545) (2082310666007) := rfl
  have hInt4 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116712589545 : Int) * (-116712589545 : Int) * (4336017709766515905324049 : Int) = (13621828558299643307025 : Int) * 2082310666007 * 2082310666007 := rfl
  have hBridge8 : (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) = N3.frac (13621828558299643307025) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E2LogY ^ 2) = (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) := pow_two q11EdgeS004G008082E2LogY
  have hBridge10 : (q11EdgeS004G008082E2LogY ^ 2) = N3.frac (13621828558299643307025) (4336017709766515905324049) := hBridge9.trans hBridge8
  have hInt11 : (81521683938515129886710037068726156658893708791359779762397803401520889649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353479465287390137720881793777939046205448071638672321072270133057001397568052903041167810114868801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2527587681457371168972150719300843707285975560519521309492875640625 : Int) * (13621828558299643307025 : Int) * (353479465287390137720881793777939046205448071638672321072270133057001397568052903041167810114868801 : Int) = (34430366062882400380778225143486179917060731867498703494497007291254573751383940437890625 : Int) * 81521683938515129886710037068726156658893708791359779762397803401520889649 * 4336017709766515905324049 := rfl
  have hBridge15 : (q11EdgeS004G008082E2LogP3 * (q11EdgeS004G008082E2LogY ^ 2)) = N3.frac (34430366062882400380778225143486179917060731867498703494497007291254573751383940437890625) (353479465287390137720881793777939046205448071638672321072270133057001397568052903041167810114868801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353479465287390137720881793777939046205448071638672321072270133057001397568052903041167810114868801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353479465287390137720881793777939046205448071638672321072270133057001397568052903041167810114868801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34430366062882400380778225143486179917060731867498703494497007291254573751383940437890625 : Int) * 353479465287390137720881793777939046205448071638672321072270133057001397568052903041167810114868801 = (34430366062882400380778225143486179917060731867498703494497007291254573751383940437890625 : Int) * 353479465287390137720881793777939046205448071638672321072270133057001397568052903041167810114868801 := rfl
  have hBridge19 : (q11EdgeS004G008082E2LogP3 * (q11EdgeS004G008082E2LogY ^ 2)) = q11EdgeS004G008082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E2LogY ^ 2) 3 q11EdgeS004G008082E2LogP3 q11EdgeS004G008082E2LogP4 q11EdgeS004G008082E2LogP3_exact hBridge19
theorem q11EdgeS004G008082E2LogP5_exact : (q11EdgeS004G008082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082E2LogP5 := by
  have hBridge1 : q11EdgeS004G008082E2LogP5 = N3.frac (469004543708082334051638313077860199897648152860806729203857845395536783528436009719450984988753923490244140625) (1532693221524922043897916960666939550163426432334137047963948155118546204708632827425492696641828416752251109654693025095249) := rfl
  have hBridge2 : q11EdgeS004G008082E2LogP4 = N3.frac (34430366062882400380778225143486179917060731867498703494497007291254573751383940437890625) (353479465287390137720881793777939046205448071638672321072270133057001397568052903041167810114868801) := rfl
  have hBridge3 : q11EdgeS004G008082E2LogY = N3.frac (-116712589545) (2082310666007) := rfl
  have hInt4 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116712589545 : Int) * (-116712589545 : Int) * (4336017709766515905324049 : Int) = (13621828558299643307025 : Int) * 2082310666007 * 2082310666007 := rfl
  have hBridge8 : (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) = N3.frac (13621828558299643307025) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E2LogY ^ 2) = (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) := pow_two q11EdgeS004G008082E2LogY
  have hBridge10 : (q11EdgeS004G008082E2LogY ^ 2) = N3.frac (13621828558299643307025) (4336017709766515905324049) := hBridge9.trans hBridge8
  have hInt11 : (353479465287390137720881793777939046205448071638672321072270133057001397568052903041167810114868801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1532693221524922043897916960666939550163426432334137047963948155118546204708632827425492696641828416752251109654693025095249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34430366062882400380778225143486179917060731867498703494497007291254573751383940437890625 : Int) * (13621828558299643307025 : Int) * (1532693221524922043897916960666939550163426432334137047963948155118546204708632827425492696641828416752251109654693025095249 : Int) = (469004543708082334051638313077860199897648152860806729203857845395536783528436009719450984988753923490244140625 : Int) * 353479465287390137720881793777939046205448071638672321072270133057001397568052903041167810114868801 * 4336017709766515905324049 := rfl
  have hBridge15 : (q11EdgeS004G008082E2LogP4 * (q11EdgeS004G008082E2LogY ^ 2)) = N3.frac (469004543708082334051638313077860199897648152860806729203857845395536783528436009719450984988753923490244140625) (1532693221524922043897916960666939550163426432334137047963948155118546204708632827425492696641828416752251109654693025095249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1532693221524922043897916960666939550163426432334137047963948155118546204708632827425492696641828416752251109654693025095249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1532693221524922043897916960666939550163426432334137047963948155118546204708632827425492696641828416752251109654693025095249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (469004543708082334051638313077860199897648152860806729203857845395536783528436009719450984988753923490244140625 : Int) * 1532693221524922043897916960666939550163426432334137047963948155118546204708632827425492696641828416752251109654693025095249 = (469004543708082334051638313077860199897648152860806729203857845395536783528436009719450984988753923490244140625 : Int) * 1532693221524922043897916960666939550163426432334137047963948155118546204708632827425492696641828416752251109654693025095249 := rfl
  have hBridge19 : (q11EdgeS004G008082E2LogP4 * (q11EdgeS004G008082E2LogY ^ 2)) = q11EdgeS004G008082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E2LogY ^ 2) 4 q11EdgeS004G008082E2LogP4 q11EdgeS004G008082E2LogP5 q11EdgeS004G008082E2LogP4_exact hBridge19
theorem q11EdgeS004G008082E2LogP6_exact : (q11EdgeS004G008082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082E2LogP6 := by
  have hBridge1 : q11EdgeS004G008082E2LogP6 = N3.frac (6388699487455049225886343566567154619747214622283245361830778245029289373789423453263475109479468839443378527226353553371504150390625) (6645784952171155699467052135938097350464655520780481249177092087837454241700813387000239942805520958708898129653306608496152557225107118524435343201) := rfl
  have hBridge2 : q11EdgeS004G008082E2LogP5 = N3.frac (469004543708082334051638313077860199897648152860806729203857845395536783528436009719450984988753923490244140625) (1532693221524922043897916960666939550163426432334137047963948155118546204708632827425492696641828416752251109654693025095249) := rfl
  have hBridge3 : q11EdgeS004G008082E2LogY = N3.frac (-116712589545) (2082310666007) := rfl
  have hInt4 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116712589545 : Int) * (-116712589545 : Int) * (4336017709766515905324049 : Int) = (13621828558299643307025 : Int) * 2082310666007 * 2082310666007 := rfl
  have hBridge8 : (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) = N3.frac (13621828558299643307025) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E2LogY ^ 2) = (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) := pow_two q11EdgeS004G008082E2LogY
  have hBridge10 : (q11EdgeS004G008082E2LogY ^ 2) = N3.frac (13621828558299643307025) (4336017709766515905324049) := hBridge9.trans hBridge8
  have hInt11 : (1532693221524922043897916960666939550163426432334137047963948155118546204708632827425492696641828416752251109654693025095249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6645784952171155699467052135938097350464655520780481249177092087837454241700813387000239942805520958708898129653306608496152557225107118524435343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (469004543708082334051638313077860199897648152860806729203857845395536783528436009719450984988753923490244140625 : Int) * (13621828558299643307025 : Int) * (6645784952171155699467052135938097350464655520780481249177092087837454241700813387000239942805520958708898129653306608496152557225107118524435343201 : Int) = (6388699487455049225886343566567154619747214622283245361830778245029289373789423453263475109479468839443378527226353553371504150390625 : Int) * 1532693221524922043897916960666939550163426432334137047963948155118546204708632827425492696641828416752251109654693025095249 * 4336017709766515905324049 := rfl
  have hBridge15 : (q11EdgeS004G008082E2LogP5 * (q11EdgeS004G008082E2LogY ^ 2)) = N3.frac (6388699487455049225886343566567154619747214622283245361830778245029289373789423453263475109479468839443378527226353553371504150390625) (6645784952171155699467052135938097350464655520780481249177092087837454241700813387000239942805520958708898129653306608496152557225107118524435343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6645784952171155699467052135938097350464655520780481249177092087837454241700813387000239942805520958708898129653306608496152557225107118524435343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6645784952171155699467052135938097350464655520780481249177092087837454241700813387000239942805520958708898129653306608496152557225107118524435343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6388699487455049225886343566567154619747214622283245361830778245029289373789423453263475109479468839443378527226353553371504150390625 : Int) * 6645784952171155699467052135938097350464655520780481249177092087837454241700813387000239942805520958708898129653306608496152557225107118524435343201 = (6388699487455049225886343566567154619747214622283245361830778245029289373789423453263475109479468839443378527226353553371504150390625 : Int) * 6645784952171155699467052135938097350464655520780481249177092087837454241700813387000239942805520958708898129653306608496152557225107118524435343201 := rfl
  have hBridge19 : (q11EdgeS004G008082E2LogP5 * (q11EdgeS004G008082E2LogY ^ 2)) = q11EdgeS004G008082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E2LogY ^ 2) 5 q11EdgeS004G008082E2LogP5 q11EdgeS004G008082E2LogP6 q11EdgeS004G008082E2LogP5_exact hBridge19
def q11EdgeS004G008082E2LogPositive : QI := ⟨((-442753488501 : Rat) / 549755813888), ((-110688372125 : Rat) / 137438953472)⟩
theorem q11EdgeS004G008082E2LogPositive_exact : logPos q11EdgeS004G008082E2LogArgument q11EdgeS004G008082E2LogK = q11EdgeS004G008082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082E2LogArgument q11EdgeS004G008082E2LogK q11EdgeS004G008082E2LogDown q11EdgeS004G008082E2LogUp q11EdgeS004G008082E2LogY q11EdgeS004G008082E2LogH0 q11EdgeS004G008082E2LogP6 q11EdgeS004G008082E2LogPositive
    q11EdgeS004G008082E2LogDown_exact q11EdgeS004G008082E2LogUp_exact q11EdgeS004G008082E2LogY_exact q11EdgeS004G008082E2LogH0_exact q11EdgeS004G008082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082E2LogDown = N3.frac (982799038231) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082E2LogUp = N3.frac (122849879779) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G008082E2LogY = N3.frac (-116712589545) (2082310666007) := rfl
  have hBridge7 : q11EdgeS004G008082E2LogH0 = N3.frac (118141197473815170252946632091611712166265718971739158768403929358190582355328486826997659855799366336312498397402834452877148) (118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173) := rfl
  have hBridge8 : q11EdgeS004G008082E2LogP6 = N3.frac (6388699487455049225886343566567154619747214622283245361830778245029289373789423453263475109479468839443378527226353553371504150390625) (6645784952171155699467052135938097350464655520780481249177092087837454241700813387000239942805520958708898129653306608496152557225107118524435343201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (982799038231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 982799038230 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2082310666007 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2082310666006 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-116712589545 : Int) * 1 < (0 : Int) * 2082310666007 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116712589544 rfl
  have hBridge16 : q11EdgeS004G008082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G008082E2LogY) = N3.frac (116712589545) (2082310666007) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-116712589545) (2082310666007))
  have hInt18 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (245748845103144060322092691064849421055755437960527052364871477538179154804461524433927691808205730997263074032740783807700364254715557211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-116712589545 : Int) * (118141197473815170252946632091611712166265718971739158768403929358190582355328486826997659855799366336312498397402834452877148 : Int) * (245748845103144060322092691064849421055755437960527052364871477538179154804461524433927691808205730997263074032740783807700364254715557211 : Int) = (-13788565089116180850926454098098402599576053653752911892140315521947672722321973026685317299425435331081131054309547311518235218834217660 : Int) * 2082310666007 * 118017378057418997380139605971354345362583835289728552693224007944128057762564727711762937641420788089923335443411362932334173 := rfl
  have hBridge22 : (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogH0) = N3.frac (-13788565089116180850926454098098402599576053653752911892140315521947672722321973026685317299425435331081131054309547311518235218834217660) (245748845103144060322092691064849421055755437960527052364871477538179154804461524433927691808205730997263074032740783807700364254715557211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (245748845103144060322092691064849421055755437960527052364871477538179154804461524433927691808205730997263074032740783807700364254715557211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245748845103144060322092691064849421055755437960527052364871477538179154804461524433927691808205730997263074032740783807700364254715557211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13788565089116180850926454098098402599576053653752911892140315521947672722321973026685317299425435331081131054309547311518235218834217660 : Int) * (245748845103144060322092691064849421055755437960527052364871477538179154804461524433927691808205730997263074032740783807700364254715557211 : Int) = (-27577130178232361701852908196196805199152107307505823784280631043895345444643946053370634598850870662162262108619094623036470437668435320 : Int) * 1 * 245748845103144060322092691064849421055755437960527052364871477538179154804461524433927691808205730997263074032740783807700364254715557211 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogH0)) = N3.frac (-27577130178232361701852908196196805199152107307505823784280631043895345444643946053370634598850870662162262108619094623036470437668435320) (245748845103144060322092691064849421055755437960527052364871477538179154804461524433927691808205730997263074032740783807700364254715557211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6645784952171155699467052135938097350464655520780481249177092087837454241700813387000239942805520958708898129653306608496152557225107118524435343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13838588889894817865212131268138251393570458928390233338419925946112379486395407876318091071172167935605722811195493519947397836132488983796533646604483929268407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116712589545 : Int) * (6388699487455049225886343566567154619747214622283245361830778245029289373789423453263475109479468839443378527226353553371504150390625 : Int) * (13838588889894817865212131268138251393570458928390233338419925946112379486395407876318091071172167935605722811195493519947397836132488983796533646604483929268407 : Int) = (745641661005693036938642805505603701813107211867566626645880631060018887186115060762936461193001185262572544316236009581700614803804967041015625 : Int) * 2082310666007 * 6645784952171155699467052135938097350464655520780481249177092087837454241700813387000239942805520958708898129653306608496152557225107118524435343201 := rfl
  have hBridge32 : ((-q11EdgeS004G008082E2LogY) * q11EdgeS004G008082E2LogP6) = N3.frac (745641661005693036938642805505603701813107211867566626645880631060018887186115060762936461193001185262572544316236009581700614803804967041015625) (13838588889894817865212131268138251393570458928390233338419925946112379486395407876318091071172167935605722811195493519947397836132488983796533646604483929268407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2082310666007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-116712589545 : Int) * (-116712589545 : Int) * (4336017709766515905324049 : Int) = (13621828558299643307025 : Int) * 2082310666007 * 2082310666007 := rfl
  have hBridge37 : (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) = N3.frac (13621828558299643307025) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G008082E2LogY ^ 2) = (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogY) := pow_two q11EdgeS004G008082E2LogY
  have hBridge39 : (q11EdgeS004G008082E2LogY ^ 2) = N3.frac (13621828558299643307025) (4336017709766515905324049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4336017709766515905324049 - (13621828558299643307025 : Int) * 1) * (4336017709766515905324049 : Int) = (4322395881208216262017024 : Int) * 1 * 4336017709766515905324049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G008082E2LogY ^ 2)) = N3.frac (4322395881208216262017024) (4336017709766515905324049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13838588889894817865212131268138251393570458928390233338419925946112379486395407876318091071172167935605722811195493519947397836132488983796533646604483929268407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4336017709766515905324049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13795114232279296265041639872541756131046740628593696872121542994474563774931714955448106405135988787295061516014121648588824788681883572469400364776543414648832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4322395881208216262017024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (745641661005693036938642805505603701813107211867566626645880631060018887186115060762936461193001185262572544316236009581700614803804967041015625 : Int) * 4336017709766515905324049 * (13795114232279296265041639872541756131046740628593696872121542994474563774931714955448106405135988787295061516014121648588824788681883572469400364776543414648832 : Int) = (745641661005693036938642805505603701813107211867566626645880631060018887186115060762936461193001185262572544316236009581700614803804967041015625 : Int) * 13838588889894817865212131268138251393570458928390233338419925946112379486395407876318091071172167935605722811195493519947397836132488983796533646604483929268407 * (4322395881208216262017024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G008082E2LogY) * q11EdgeS004G008082E2LogP6) / ((1 : Rat) - (q11EdgeS004G008082E2LogY ^ 2))) = N3.frac (745641661005693036938642805505603701813107211867566626645880631060018887186115060762936461193001185262572544316236009581700614803804967041015625) (13795114232279296265041639872541756131046740628593696872121542994474563774931714955448106405135988787295061516014121648588824788681883572469400364776543414648832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13795114232279296265041639872541756131046740628593696872121542994474563774931714955448106405135988787295061516014121648588824788681883572469400364776543414648832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6897557116139648132520819936270878065523370314296848436060771497237281887465857477724053202567994393647530758007060824294412394340941786234700182388271707324416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (745641661005693036938642805505603701813107211867566626645880631060018887186115060762936461193001185262572544316236009581700614803804967041015625 : Int) * (6897557116139648132520819936270878065523370314296848436060771497237281887465857477724053202567994393647530758007060824294412394340941786234700182388271707324416 : Int) = (745641661005693036938642805505603701813107211867566626645880631060018887186115060762936461193001185262572544316236009581700614803804967041015625 : Int) * 1 * 13795114232279296265041639872541756131046740628593696872121542994474563774931714955448106405135988787295061516014121648588824788681883572469400364776543414648832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G008082E2LogY) * q11EdgeS004G008082E2LogP6) / ((1 : Rat) - (q11EdgeS004G008082E2LogY ^ 2)))) = N3.frac (745641661005693036938642805505603701813107211867566626645880631060018887186115060762936461193001185262572544316236009581700614803804967041015625) (6897557116139648132520819936270878065523370314296848436060771497237281887465857477724053202567994393647530758007060824294412394340941786234700182388271707324416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS004G008082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G008082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS004G008082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS004G008082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((122849879779 : Int) * 1099511627776 - (982799038231 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G008082E2LogUp - q11EdgeS004G008082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (982799038231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (982799038231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (982799038231 : Int) = (1 : Int) * 1099511627776 * (982799038231 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G008082E2LogUp - q11EdgeS004G008082E2LogDown) / q11EdgeS004G008082E2LogDown) = N3.frac (1) (982799038231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (245748845103144060322092691064849421055755437960527052364871477538179154804461524433927691808205730997263074032740783807700364254715557211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6897557116139648132520819936270878065523370314296848436060771497237281887465857477724053202567994393647530758007060824294412394340941786234700182388271707324416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-27577130178232361701852908196196805199152107307505823784280631043895345444643946053370634598850870662162262108619094623036470437668435320 : Int) * 6897557116139648132520819936270878065523370314296848436060771497237281887465857477724053202567994393647530758007060824294412394340941786234700182388271707324416 - (745641661005693036938642805505603701813107211867566626645880631060018887186115060762936461193001185262572544316236009581700614803804967041015625 : Int) * 245748845103144060322092691064849421055755437960527052364871477538179154804461524433927691808205730997263074032740783807700364254715557211) * (531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032 : Int) = (-59599636948967238936337682258492948976610053242722462045949586211935530654841464693078914273580276374981053741125903954303734223635936041922497588207482799646965 : Int) * 245748845103144060322092691064849421055755437960527052364871477538179154804461524433927691808205730997263074032740783807700364254715557211 * 6897557116139648132520819936270878065523370314296848436060771497237281887465857477724053202567994393647530758007060824294412394340941786234700182388271707324416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082E2LogY) * q11EdgeS004G008082E2LogP6) / ((1 : Rat) - (q11EdgeS004G008082E2LogY ^ 2))))) = N3.frac (-59599636948967238936337682258492948976610053242722462045949586211935530654841464693078914273580276374981053741125903954303734223635936041922497588207482799646965) (531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G008082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (253253888102890446760226790949276738665246731853893914020862295764575340907512200252891586588733467250280317481300203070959927732588061113391835233639202816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-59599636948967238936337682258492948976610053242722462045949586211935530654841464693078914273580276374981053741125903954303734223635936041922497588207482799646965 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032) * (253253888102890446760226790949276738665246731853893914020862295764575340907512200252891586588733467250280317481300203070959927732588061113391835233639202816000000000000000000000 : Int) = (-203961540017045895260645050283642531421160828087326624163646532135759001972621580197786606248643087831112958312289890814282484175065941389994293984030757067855623760583736686713 : Int) * 531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082E2LogY) * q11EdgeS004G008082E2LogP6) / ((1 : Rat) - (q11EdgeS004G008082E2LogY ^ 2))))) + ((q11EdgeS004G008082E2LogK : Rat) * L2.hi)) = N3.frac (-203961540017045895260645050283642531421160828087326624163646532135759001972621580197786606248643087831112958312289890814282484175065941389994293984030757067855623760583736686713) (253253888102890446760226790949276738665246731853893914020862295764575340907512200252891586588733467250280317481300203070959927732588061113391835233639202816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (245748845103144060322092691064849421055755437960527052364871477538179154804461524433927691808205730997263074032740783807700364254715557211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6897557116139648132520819936270878065523370314296848436060771497237281887465857477724053202567994393647530758007060824294412394340941786234700182388271707324416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-27577130178232361701852908196196805199152107307505823784280631043895345444643946053370634598850870662162262108619094623036470437668435320 : Int) * 6897557116139648132520819936270878065523370314296848436060771497237281887465857477724053202567994393647530758007060824294412394340941786234700182388271707324416 + (745641661005693036938642805505603701813107211867566626645880631060018887186115060762936461193001185262572544316236009581700614803804967041015625 : Int) * 245748845103144060322092691064849421055755437960527052364871477538179154804461524433927691808205730997263074032740783807700364254715557211) * (531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032 : Int) = (-59599636948967124107521887381765260425618005379752382827438958606675027189224281450170287611860918882766030018943373518131909523290460460027817802242558483240715 : Int) * 245748845103144060322092691064849421055755437960527052364871477538179154804461524433927691808205730997263074032740783807700364254715557211 * 6897557116139648132520819936270878065523370314296848436060771497237281887465857477724053202567994393647530758007060824294412394340941786234700182388271707324416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082E2LogY) * q11EdgeS004G008082E2LogP6) / ((1 : Rat) - (q11EdgeS004G008082E2LogY ^ 2))))) = N3.frac (-59599636948967124107521887381765260425618005379752382827438958606675027189224281450170287611860918882766030018943373518131909523290460460027817802242558483240715) (531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (982799038231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-59599636948967124107521887381765260425618005379752382827438958606675027189224281450170287611860918882766030018943373518131909523290460460027817802242558483240715 : Int) * 982799038231 + (1 : Int) * 531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032) * (531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032 : Int) = (-59599636948426716682115027357004920286403075624309693087348272844713861132126206282797956848425898416003784530777988113470636691444326998297876947456683553855243 : Int) * 531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032 * 982799038231 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082E2LogY) * q11EdgeS004G008082E2LogP6) / ((1 : Rat) - (q11EdgeS004G008082E2LogY ^ 2))))) + ((q11EdgeS004G008082E2LogUp - q11EdgeS004G008082E2LogDown) / q11EdgeS004G008082E2LogDown)) = N3.frac (-59599636948426716682115027357004920286403075624309693087348272844713861132126206282797956848425898416003784530777988113470636691444326998297876947456683553855243) (531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G008082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (253253888102890446760226790949276738665246731853893914020862295764575340907512200252891586588733467250280317481300203070959927732588061113391835233639202816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-59599636948426716682115027357004920286403075624309693087348272844713861132126206282797956848425898416003784530777988113470636691444326998297876947456683553855243 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032) * (253253888102890446760226790949276738665246731853893914020862295764575340907512200252891586588733467250280317481300203070959927732588061113391835233639202816000000000000000000000 : Int) = (-203961540016788154164742718550210342625875087829345501875111121788095825029657056016626524323017644856659022065920695157914248872828357882887851344148167840497857650142577952647 : Int) * 531111897942752906204103135092857611045299514200857329576679405287270705334871025784752096597735568310859868366543683470669754364252517540071914043896921463980032 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082E2LogY) * q11EdgeS004G008082E2LogP6) / ((1 : Rat) - (q11EdgeS004G008082E2LogY ^ 2))))) + ((q11EdgeS004G008082E2LogUp - q11EdgeS004G008082E2LogDown) / q11EdgeS004G008082E2LogDown)) + ((q11EdgeS004G008082E2LogK : Rat) * L2.lo)) = N3.frac (-203961540016788154164742718550210342625875087829345501875111121788095825029657056016626524323017644856659022065920695157914248872828357882887851344148167840497857650142577952647) (253253888102890446760226790949276738665246731853893914020862295764575340907512200252891586588733467250280317481300203070959927732588061113391835233639202816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (253253888102890446760226790949276738665246731853893914020862295764575340907512200252891586588733467250280317481300203070959927732588061113391835233639202816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-885506977002 : Int) * 253253888102890446760226790949276738665246731853893914020862295764575340907512200252891586588733467250280317481300203070959927732588061113391835233639202816000000000000000000000 ≤ (-203961540017045895260645050283642531421160828087326624163646532135759001972621580197786606248643087831112958312289890814282484175065941389994293984030757067855623760583736686713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151397164102607352300288544394433258617101736665501131324864331122367089038009280692563524263747098294269890613398215952724468425596138715181011425771870876753167639620419059712 rfl
  have hInt115 : (-203961540017045895260645050283642531421160828087326624163646532135759001972621580197786606248643087831112958312289890814282484175065941389994293984030757067855623760583736686713 : Int) * 1099511627776 < ((-885506977002 : Int)+1) * 253253888102890446760226790949276738665246731853893914020862295764575340907512200252891586588733467250280317481300203070959927732588061113391835233639202816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101856724000283094459938246554843480048144995188392782695997964642208251869502919560328062324986368956010426867901987118235459306991922398210823807867331939246832360379580940287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082E2LogY) * q11EdgeS004G008082E2LogP6) / ((1 : Rat) - (q11EdgeS004G008082E2LogY ^ 2))))) + ((q11EdgeS004G008082E2LogK : Rat) * L2.hi))) = N3.frac (-885506977002) 1099511627776 := root129_rdn_cert (-885506977002 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (253253888102890446760226790949276738665246731853893914020862295764575340907512200252891586588733467250280317481300203070959927732588061113391835233639202816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-885506977000 : Int)-1) * 253253888102890446760226790949276738665246731853893914020862295764575340907512200252891586588733467250280317481300203070959927732588061113391835233639202816000000000000000000000 < (-203961540016788154164742718550210342625875087829345501875111121788095825029657056016626524323017644856659022065920695157914248872828357882887851344148167840497857650142577952647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181532607900059793280027375064329226045812947758490591679255793692227241579132270517619309397924258019911259129365150505597317676343688275869435085832235666999796800127582076927 rfl
  have hInt119 : (-203961540016788154164742718550210342625875087829345501875111121788095825029657056016626524323017644856659022065920695157914248872828357882887851344148167840497857650142577952647 : Int) * 1099511627776 ≤ (-885506977000 : Int) * 253253888102890446760226790949276738665246731853893914020862295764575340907512200252891586588733467250280317481300203070959927732588061113391835233639202816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71721280202830653480199415884947512619433784095403322341606502072348099328379929735272277190809209230369058351935052565362610056244372837522400147806967149000203199872417923072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082E2LogY) * q11EdgeS004G008082E2LogP6) / ((1 : Rat) - (q11EdgeS004G008082E2LogY ^ 2))))) + ((q11EdgeS004G008082E2LogUp - q11EdgeS004G008082E2LogDown) / q11EdgeS004G008082E2LogDown)) + ((q11EdgeS004G008082E2LogK : Rat) * L2.lo))) = N3.frac (-885506977000) 1099511627776 := root129_rup_cert (-885506977000 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G008082E2LogPositive.lo = N3.frac (-442753488501) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G008082E2LogPositive.hi = N3.frac (-110688372125) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-885506977002 : Int) * 549755813888 = (-442753488501 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082E2LogY) * q11EdgeS004G008082E2LogP6) / ((1 : Rat) - (q11EdgeS004G008082E2LogY ^ 2))))) + ((q11EdgeS004G008082E2LogK : Rat) * L2.hi))) = q11EdgeS004G008082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-885506977000 : Int) * 137438953472 = (-110688372125 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G008082E2LogY * q11EdgeS004G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082E2LogY) * q11EdgeS004G008082E2LogP6) / ((1 : Rat) - (q11EdgeS004G008082E2LogY ^ 2))))) + ((q11EdgeS004G008082E2LogUp - q11EdgeS004G008082E2LogDown) / q11EdgeS004G008082E2LogDown)) + ((q11EdgeS004G008082E2LogK : Rat) * L2.lo))) = q11EdgeS004G008082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G008082E2LogValue : QI := ⟨((-442753488501 : Rat) / 549755813888), ((-110688372125 : Rat) / 137438953472)⟩
theorem q11EdgeS004G008082E2LogValue_exact : logI q11EdgeS004G008082E2LogArgument = q11EdgeS004G008082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082E2LogArgument q11EdgeS004G008082E2LogK q11EdgeS004G008082E2LogPositive q11EdgeS004G008082E2LogValue q11EdgeS004G008082E2LogK_exact q11EdgeS004G008082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082E2LogArgument = N3.frac (3265135181896282451953138154685711708641) (7305774546168377558641876159116025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt7 : (0 : Int) * 7305774546168377558641876159116025000000 < (3265135181896282451953138154685711708641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3265135181896282451953138154685711708640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082E2LogPositive.lo = N3.frac (-442753488501) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G008082E2LogPositive.hi = N3.frac (-110688372125) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G008082E2LogValue.lo = N3.frac (-442753488501) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G008082E2LogValue.hi = N3.frac (-110688372125) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-442753488501 : Int) * 549755813888 = (-442753488501 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G008082E2LogPositive.lo = q11EdgeS004G008082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-110688372125 : Int) * 137438953472 = (-110688372125 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G008082E2LogPositive.hi = q11EdgeS004G008082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082E2AtanMagnitude : Rat := ((15948559176242774129 : Rat) / 54870562618750000000)
def q11EdgeS004G008082E2AtanReduced : Rat := ((15948559176242774129 : Rat) / 54870562618750000000)
def q11EdgeS004G008082E2AtanRatio : Rat := ((8923674086221096516 : Rat) / 235430809651242774129)
def q11EdgeS004G008082E2AtanDown : Rat := ((41675443561 : Rat) / 1099511627776)
def q11EdgeS004G008082E2AtanUp : Rat := ((20837721781 : Rat) / 549755813888)
def q11EdgeS004G008082E2AtanIndex : Nat := 1
theorem q11EdgeS004G008082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082E2AtanArgument = q11EdgeS004G008082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082E2AtanArgument = N3.frac (15948559176242774129) (54870562618750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (0 : Int) * 54870562618750000000 ≤ (15948559176242774129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15948559176242774129 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082E2AtanMagnitude = N3.frac (15948559176242774129) (54870562618750000000) := rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15948559176242774129 : Int) * 54870562618750000000 = (15948559176242774129 : Int) * 54870562618750000000 := rfl
  have hBridge11 : q11EdgeS004G008082E2AtanArgument = q11EdgeS004G008082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082E2AtanMagnitude = q11EdgeS004G008082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G008082E2AtanMagnitude = N3.frac (15948559176242774129) (54870562618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (15948559176242774129 : Int) * 1 ≤ (1 : Int) * 54870562618750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38922003442507225871 rfl
  have hBridge6 : q11EdgeS004G008082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082E2AtanReduced = N3.frac (15948559176242774129) (54870562618750000000) := rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15948559176242774129 : Int) * 54870562618750000000 = (15948559176242774129 : Int) * 54870562618750000000 := rfl
  have hBridge11 : q11EdgeS004G008082E2AtanMagnitude = q11EdgeS004G008082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082E2AtanIndex_exact : atIdx q11EdgeS004G008082E2AtanReduced = q11EdgeS004G008082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G008082E2AtanReduced = N3.frac (15948559176242774129) (54870562618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt12 : (1 : Int) * 54870562618750000000 ≤ (15948559176242774129 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72717910791192193032 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (15948559176242774129 : Int) * 8 < (3 : Int) * 54870562618750000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37023214446307806967 rfl
  have hBridge25 : q11EdgeS004G008082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G008082E2AtanIndex]
theorem q11EdgeS004G008082E2AtanRatio_exact : (q11EdgeS004G008082E2AtanReduced - (q11EdgeS004G008082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082E2AtanReduced * ((q11EdgeS004G008082E2AtanIndex : Rat) / 4)) = q11EdgeS004G008082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G008082E2AtanReduced = N3.frac (15948559176242774129) (54870562618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G008082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G008082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G008082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15948559176242774129 : Int) * 4 - (1 : Int) * 54870562618750000000) * (54870562618750000000 : Int) = (2230918521555274129 : Int) * 54870562618750000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G008082E2AtanReduced - ((q11EdgeS004G008082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (2230918521555274129) (54870562618750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (219482250475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15948559176242774129 : Int) * (1 : Int) * (219482250475000000000 : Int) = (15948559176242774129 : Int) * 54870562618750000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G008082E2AtanReduced * ((q11EdgeS004G008082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (15948559176242774129) (219482250475000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (219482250475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (219482250475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 219482250475000000000 + (15948559176242774129 : Int) * 1) * (219482250475000000000 : Int) = (235430809651242774129 : Int) * 1 * 219482250475000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082E2AtanReduced * ((q11EdgeS004G008082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (235430809651242774129) (219482250475000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (219482250475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235430809651242774129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235430809651242774129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2230918521555274129 : Int) * 219482250475000000000 * (235430809651242774129 : Int) = (8923674086221096516 : Int) * 54870562618750000000 * (235430809651242774129 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082E2AtanReduced - ((q11EdgeS004G008082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082E2AtanReduced * ((q11EdgeS004G008082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8923674086221096516) (235430809651242774129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082E2AtanRatio = N3.frac (8923674086221096516) (235430809651242774129) := rfl
  have hInt35 : (235430809651242774129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (235430809651242774129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8923674086221096516 : Int) * 235430809651242774129 = (8923674086221096516 : Int) * 235430809651242774129 := rfl
  have hBridge38 : ((q11EdgeS004G008082E2AtanReduced - ((q11EdgeS004G008082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082E2AtanReduced * ((q11EdgeS004G008082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082E2AtanDown_exact : rdn q11EdgeS004G008082E2AtanRatio = q11EdgeS004G008082E2AtanDown := by
  have hBridge1 : q11EdgeS004G008082E2AtanRatio = N3.frac (8923674086221096516) (235430809651242774129) := rfl
  have hInt2 : 0 < (235430809651242774129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41675443561 : Int) * 235430809651242774129 ≤ (8923674086221096516 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142564876216551995047 rfl
  have hInt4 : (8923674086221096516 : Int) * 1099511627776 < ((41675443561 : Int)+1) * 235430809651242774129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92865933434690779081 rfl
  have hBridge5 : (rdn q11EdgeS004G008082E2AtanRatio) = N3.frac (41675443561) 1099511627776 := root129_rdn_cert (41675443561 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082E2AtanDown = N3.frac (41675443561) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41675443561 : Int) * 1099511627776 = (41675443561 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082E2AtanRatio) = q11EdgeS004G008082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082E2AtanUp_exact : rup q11EdgeS004G008082E2AtanRatio = q11EdgeS004G008082E2AtanUp := by
  have hBridge1 : q11EdgeS004G008082E2AtanRatio = N3.frac (8923674086221096516) (235430809651242774129) := rfl
  have hInt2 : 0 < (235430809651242774129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41675443562 : Int)-1) * 235430809651242774129 < (8923674086221096516 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142564876216551995046 rfl
  have hInt4 : (8923674086221096516 : Int) * 1099511627776 ≤ (41675443562 : Int) * 235430809651242774129 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92865933434690779082 rfl
  have hBridge5 : (rup q11EdgeS004G008082E2AtanRatio) = N3.frac (41675443562) 1099511627776 := root129_rup_cert (41675443562 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082E2AtanUp = N3.frac (20837721781) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41675443562 : Int) * 549755813888 = (20837721781 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082E2AtanRatio) = q11EdgeS004G008082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082E2AtanH0 : Rat := ((8943214613787528188546615220578950079676925284361919797904246852147135321427976918283699842261596365544483197891834141522773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G008082E2AtanH1 : Rat := ((2464940572884848480683263933234621623720610475858876553258284490191198183997081090491898851461893627 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G008082E2AtanH2 : Rat := ((1223169911129475545166108187590873618888364689501851600357436416945412832693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G008082E2AtanH3 : Rat := ((144527174175821490064165538875261236082379721571615 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G008082E2AtanH4 : Rat := ((13282552432396866054521447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G008082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082E2AtanP1 : Rat := ((1736842596006096360721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G008082E2AtanP2 : Rat := ((3016622203301196053961665309046040551639841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G008082E2AtanP3 : Rat := ((5239397938751279541378036748002359448061230107066826298811085361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G008082E2AtanP4 : Rat := ((9100009517449762616764210427168363755338410225465788257135782036347038865794178505281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G008082E2AtanP5 : Rat := ((15805284153967629943467411255120985342461041118562830123871141581959262970148860078865739769786057579467601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G008082E2AtanP6 : Rat := ((27451290760591156804479763781236768652797256570372005885999327456231436655325702898811261503323380669093115722733106618828500321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G008082E2AtanH6_exact : hsum (-q11EdgeS004G008082E2AtanDown ^ 2) 6 0 = q11EdgeS004G008082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G008082E2AtanDown = N3.frac (41675443561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41675443561 : Int) * (41675443561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736842596006096360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E2AtanDown ^ 2) = (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) := pow_two q11EdgeS004G008082E2AtanDown
  have hBridge8 : (q11EdgeS004G008082E2AtanDown ^ 2) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082E2AtanDown ^ 2)) = N3.frac (-1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082E2AtanH5_exact : hsum (-q11EdgeS004G008082E2AtanDown ^ 2) 5 1 = q11EdgeS004G008082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G008082E2AtanDown = N3.frac (41675443561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41675443561 : Int) * (41675443561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736842596006096360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E2AtanDown ^ 2) = (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) := pow_two q11EdgeS004G008082E2AtanDown
  have hBridge8 : (q11EdgeS004G008082E2AtanDown ^ 2) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082E2AtanDown ^ 2)) = N3.frac (-1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1736842596006096360721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH6)) = q11EdgeS004G008082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082E2AtanDown ^ 2) 5 0 q11EdgeS004G008082E2AtanH6 q11EdgeS004G008082E2AtanH5 q11EdgeS004G008082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ef9b28175e8cc06e : q11EdgeS004G008082E2AtanH4 = N3.frac (13282552432396866054521447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E2AtanH4_exact : hsum (-q11EdgeS004G008082E2AtanDown ^ 2) 4 2 = q11EdgeS004G008082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G008082E2AtanDown = N3.frac (41675443561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41675443561 : Int) * (41675443561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736842596006096360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E2AtanDown ^ 2) = (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) := pow_two q11EdgeS004G008082E2AtanDown
  have hBridge8 : (q11EdgeS004G008082E2AtanDown ^ 2) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082E2AtanDown ^ 2)) = N3.frac (-1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082E2AtanH4 = N3.frac (13282552432396866054521447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ef9b28175e8cc06e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1736842596006096360721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1736842596006096360721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH5) = N3.frac (-1736842596006096360721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1736842596006096360721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282552432396866054521447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH5)) = N3.frac (13282552432396866054521447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282552432396866054521447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282552432396866054521447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH5)) = q11EdgeS004G008082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082E2AtanDown ^ 2) 4 1 q11EdgeS004G008082E2AtanH5 q11EdgeS004G008082E2AtanH4 q11EdgeS004G008082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1531b588afbd52cb : q11EdgeS004G008082E2AtanH3 = N3.frac (144527174175821490064165538875261236082379721571615) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E2AtanH3_exact : hsum (-q11EdgeS004G008082E2AtanDown ^ 2) 3 3 = q11EdgeS004G008082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G008082E2AtanDown = N3.frac (41675443561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41675443561 : Int) * (41675443561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736842596006096360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E2AtanDown ^ 2) = (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) := pow_two q11EdgeS004G008082E2AtanDown
  have hBridge8 : (q11EdgeS004G008082E2AtanDown ^ 2) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082E2AtanDown ^ 2)) = N3.frac (-1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082E2AtanH3 = N3.frac (144527174175821490064165538875261236082379721571615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1531b588afbd52cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082E2AtanH4 = N3.frac (13282552432396866054521447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ef9b28175e8cc06e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1736842596006096360721 : Int) * (13282552432396866054521447 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-23069702848271262571322794807254694793942883287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH4) = N3.frac (-23069702848271262571322794807254694793942883287) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-23069702848271262571322794807254694793942883287 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144527174175821490064165538875261236082379721571615 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH4)) = N3.frac (144527174175821490064165538875261236082379721571615) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144527174175821490064165538875261236082379721571615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144527174175821490064165538875261236082379721571615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH4)) = q11EdgeS004G008082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082E2AtanDown ^ 2) 3 2 q11EdgeS004G008082E2AtanH4 q11EdgeS004G008082E2AtanH3 q11EdgeS004G008082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ddbb9b1f012c34d9 : q11EdgeS004G008082E2AtanH2 = N3.frac (1223169911129475545166108187590873618888364689501851600357436416945412832693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E2AtanH2_exact : hsum (-q11EdgeS004G008082E2AtanDown ^ 2) 2 4 = q11EdgeS004G008082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G008082E2AtanDown = N3.frac (41675443561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41675443561 : Int) * (41675443561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736842596006096360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E2AtanDown ^ 2) = (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) := pow_two q11EdgeS004G008082E2AtanDown
  have hBridge8 : (q11EdgeS004G008082E2AtanDown ^ 2) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082E2AtanDown ^ 2)) = N3.frac (-1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082E2AtanH2 = N3.frac (1223169911129475545166108187590873618888364689501851600357436416945412832693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddbb9b1f012c34d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082E2AtanH3 = N3.frac (144527174175821490064165538875261236082379721571615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1531b588afbd52cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1736842596006096360721 : Int) * (144527174175821490064165538875261236082379721571615 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-251020952388959047023396084793782516016330206590467524167336110074534415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH3) = N3.frac (-251020952388959047023396084793782516016330206590467524167336110074534415) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-251020952388959047023396084793782516016330206590467524167336110074534415 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223169911129475545166108187590873618888364689501851600357436416945412832693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH3)) = N3.frac (1223169911129475545166108187590873618888364689501851600357436416945412832693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223169911129475545166108187590873618888364689501851600357436416945412832693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223169911129475545166108187590873618888364689501851600357436416945412832693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH3)) = q11EdgeS004G008082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082E2AtanDown ^ 2) 2 3 q11EdgeS004G008082E2AtanH3 q11EdgeS004G008082E2AtanH2 q11EdgeS004G008082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c5b750ea2e1b233d : q11EdgeS004G008082E2AtanH1 = N3.frac (2464940572884848480683263933234621623720610475858876553258284490191198183997081090491898851461893627) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E2AtanH1_exact : hsum (-q11EdgeS004G008082E2AtanDown ^ 2) 1 5 = q11EdgeS004G008082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G008082E2AtanDown = N3.frac (41675443561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41675443561 : Int) * (41675443561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736842596006096360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E2AtanDown ^ 2) = (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) := pow_two q11EdgeS004G008082E2AtanDown
  have hBridge8 : (q11EdgeS004G008082E2AtanDown ^ 2) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082E2AtanDown ^ 2)) = N3.frac (-1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082E2AtanH1 = N3.frac (2464940572884848480683263933234621623720610475858876553258284490191198183997081090491898851461893627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5b750ea2e1b233d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082E2AtanH2 = N3.frac (1223169911129475545166108187590873618888364689501851600357436416945412832693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddbb9b1f012c34d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1736842596006096360721 : Int) * (1223169911129475545166108187590873618888364689501851600357436416945412832693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2124453603802664482986137391211068645513247463057396030548566843465599279558744784622358949851653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH2) = N3.frac (-2124453603802664482986137391211068645513247463057396030548566843465599279558744784622358949851653) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2124453603802664482986137391211068645513247463057396030548566843465599279558744784622358949851653 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464940572884848480683263933234621623720610475858876553258284490191198183997081090491898851461893627 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH2)) = N3.frac (2464940572884848480683263933234621623720610475858876553258284490191198183997081090491898851461893627) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464940572884848480683263933234621623720610475858876553258284490191198183997081090491898851461893627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464940572884848480683263933234621623720610475858876553258284490191198183997081090491898851461893627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH2)) = q11EdgeS004G008082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082E2AtanDown ^ 2) 1 4 q11EdgeS004G008082E2AtanH2 q11EdgeS004G008082E2AtanH1 q11EdgeS004G008082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c85c86b991f4c842 : q11EdgeS004G008082E2AtanH0 = N3.frac (8943214613787528188546615220578950079676925284361919797904246852147135321427976918283699842261596365544483197891834141522773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E2AtanH0_exact : hsum (-q11EdgeS004G008082E2AtanDown ^ 2) 0 6 = q11EdgeS004G008082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G008082E2AtanDown = N3.frac (41675443561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41675443561 : Int) * (41675443561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736842596006096360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082E2AtanDown ^ 2) = (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) := pow_two q11EdgeS004G008082E2AtanDown
  have hBridge8 : (q11EdgeS004G008082E2AtanDown ^ 2) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082E2AtanDown ^ 2)) = N3.frac (-1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082E2AtanH0 = N3.frac (8943214613787528188546615220578950079676925284361919797904246852147135321427976918283699842261596365544483197891834141522773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c85c86b991f4c842
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082E2AtanH1 = N3.frac (2464940572884848480683263933234621623720610475858876553258284490191198183997081090491898851461893627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5b750ea2e1b233d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1736842596006096360721 : Int) * (2464940572884848480683263933234621623720610475858876553258284490191198183997081090491898851461893627 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4281213783610074611144710411486064875505287791339674053987818266208688860377821108021306854081220380921292993735923025067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH1) = N3.frac (-4281213783610074611144710411486064875505287791339674053987818266208688860377821108021306854081220380921292993735923025067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4281213783610074611144710411486064875505287791339674053987818266208688860377821108021306854081220380921292993735923025067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943214613787528188546615220578950079676925284361919797904246852147135321427976918283699842261596365544483197891834141522773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH1)) = N3.frac (8943214613787528188546615220578950079676925284361919797904246852147135321427976918283699842261596365544483197891834141522773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943214613787528188546615220578950079676925284361919797904246852147135321427976918283699842261596365544483197891834141522773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943214613787528188546615220578950079676925284361919797904246852147135321427976918283699842261596365544483197891834141522773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082E2AtanDown ^ 2)) * q11EdgeS004G008082E2AtanH1)) = q11EdgeS004G008082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082E2AtanDown ^ 2) 0 5 q11EdgeS004G008082E2AtanH1 q11EdgeS004G008082E2AtanH0 q11EdgeS004G008082E2AtanH1_exact hBridge33
theorem q11EdgeS004G008082E2AtanP0_exact : (q11EdgeS004G008082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G008082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9e724fa9771152d4 : q11EdgeS004G008082E2AtanP1 = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E2AtanP1_exact : (q11EdgeS004G008082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G008082E2AtanP1 = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e724fa9771152d4
  have hBridge2 : q11EdgeS004G008082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082E2AtanDown = N3.frac (41675443561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41675443561 : Int) * (41675443561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736842596006096360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E2AtanDown ^ 2) = (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) := pow_two q11EdgeS004G008082E2AtanDown
  have hBridge10 : (q11EdgeS004G008082E2AtanDown ^ 2) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1736842596006096360721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736842596006096360721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082E2AtanP0 * (q11EdgeS004G008082E2AtanDown ^ 2)) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1736842596006096360721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1736842596006096360721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082E2AtanP0 * (q11EdgeS004G008082E2AtanDown ^ 2)) = q11EdgeS004G008082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E2AtanDown ^ 2) 0 q11EdgeS004G008082E2AtanP0 q11EdgeS004G008082E2AtanP1 q11EdgeS004G008082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3f1c61cb6975860b : q11EdgeS004G008082E2AtanP2 = N3.frac (3016622203301196053961665309046040551639841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E2AtanP2_exact : (q11EdgeS004G008082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G008082E2AtanP2 = N3.frac (3016622203301196053961665309046040551639841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f1c61cb6975860b
  have hBridge2 : q11EdgeS004G008082E2AtanP1 = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e724fa9771152d4
  have hBridge3 : q11EdgeS004G008082E2AtanDown = N3.frac (41675443561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41675443561 : Int) * (41675443561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736842596006096360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E2AtanDown ^ 2) = (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) := pow_two q11EdgeS004G008082E2AtanDown
  have hBridge10 : (q11EdgeS004G008082E2AtanDown ^ 2) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1736842596006096360721 : Int) * (1736842596006096360721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3016622203301196053961665309046040551639841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082E2AtanP1 * (q11EdgeS004G008082E2AtanDown ^ 2)) = N3.frac (3016622203301196053961665309046040551639841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3016622203301196053961665309046040551639841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3016622203301196053961665309046040551639841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082E2AtanP1 * (q11EdgeS004G008082E2AtanDown ^ 2)) = q11EdgeS004G008082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E2AtanDown ^ 2) 1 q11EdgeS004G008082E2AtanP1 q11EdgeS004G008082E2AtanP2 q11EdgeS004G008082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b73eb0233f7a97bf : q11EdgeS004G008082E2AtanP3 = N3.frac (5239397938751279541378036748002359448061230107066826298811085361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E2AtanP3_exact : (q11EdgeS004G008082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G008082E2AtanP3 = N3.frac (5239397938751279541378036748002359448061230107066826298811085361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b73eb0233f7a97bf
  have hBridge2 : q11EdgeS004G008082E2AtanP2 = N3.frac (3016622203301196053961665309046040551639841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f1c61cb6975860b
  have hBridge3 : q11EdgeS004G008082E2AtanDown = N3.frac (41675443561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41675443561 : Int) * (41675443561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736842596006096360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E2AtanDown ^ 2) = (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) := pow_two q11EdgeS004G008082E2AtanDown
  have hBridge10 : (q11EdgeS004G008082E2AtanDown ^ 2) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3016622203301196053961665309046040551639841 : Int) * (1736842596006096360721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5239397938751279541378036748002359448061230107066826298811085361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082E2AtanP2 * (q11EdgeS004G008082E2AtanDown ^ 2)) = N3.frac (5239397938751279541378036748002359448061230107066826298811085361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5239397938751279541378036748002359448061230107066826298811085361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5239397938751279541378036748002359448061230107066826298811085361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082E2AtanP2 * (q11EdgeS004G008082E2AtanDown ^ 2)) = q11EdgeS004G008082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E2AtanDown ^ 2) 2 q11EdgeS004G008082E2AtanP2 q11EdgeS004G008082E2AtanP3 q11EdgeS004G008082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_732b3da4ac2afb0c : q11EdgeS004G008082E2AtanP4 = N3.frac (9100009517449762616764210427168363755338410225465788257135782036347038865794178505281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E2AtanP4_exact : (q11EdgeS004G008082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G008082E2AtanP4 = N3.frac (9100009517449762616764210427168363755338410225465788257135782036347038865794178505281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_732b3da4ac2afb0c
  have hBridge2 : q11EdgeS004G008082E2AtanP3 = N3.frac (5239397938751279541378036748002359448061230107066826298811085361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b73eb0233f7a97bf
  have hBridge3 : q11EdgeS004G008082E2AtanDown = N3.frac (41675443561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41675443561 : Int) * (41675443561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736842596006096360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E2AtanDown ^ 2) = (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) := pow_two q11EdgeS004G008082E2AtanDown
  have hBridge10 : (q11EdgeS004G008082E2AtanDown ^ 2) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5239397938751279541378036748002359448061230107066826298811085361 : Int) * (1736842596006096360721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9100009517449762616764210427168363755338410225465788257135782036347038865794178505281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082E2AtanP3 * (q11EdgeS004G008082E2AtanDown ^ 2)) = N3.frac (9100009517449762616764210427168363755338410225465788257135782036347038865794178505281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9100009517449762616764210427168363755338410225465788257135782036347038865794178505281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9100009517449762616764210427168363755338410225465788257135782036347038865794178505281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082E2AtanP3 * (q11EdgeS004G008082E2AtanDown ^ 2)) = q11EdgeS004G008082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E2AtanDown ^ 2) 3 q11EdgeS004G008082E2AtanP3 q11EdgeS004G008082E2AtanP4 q11EdgeS004G008082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5ff587376a879b40 : q11EdgeS004G008082E2AtanP5 = N3.frac (15805284153967629943467411255120985342461041118562830123871141581959262970148860078865739769786057579467601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E2AtanP5_exact : (q11EdgeS004G008082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G008082E2AtanP5 = N3.frac (15805284153967629943467411255120985342461041118562830123871141581959262970148860078865739769786057579467601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ff587376a879b40
  have hBridge2 : q11EdgeS004G008082E2AtanP4 = N3.frac (9100009517449762616764210427168363755338410225465788257135782036347038865794178505281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_732b3da4ac2afb0c
  have hBridge3 : q11EdgeS004G008082E2AtanDown = N3.frac (41675443561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41675443561 : Int) * (41675443561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736842596006096360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E2AtanDown ^ 2) = (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) := pow_two q11EdgeS004G008082E2AtanDown
  have hBridge10 : (q11EdgeS004G008082E2AtanDown ^ 2) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9100009517449762616764210427168363755338410225465788257135782036347038865794178505281 : Int) * (1736842596006096360721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15805284153967629943467411255120985342461041118562830123871141581959262970148860078865739769786057579467601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082E2AtanP4 * (q11EdgeS004G008082E2AtanDown ^ 2)) = N3.frac (15805284153967629943467411255120985342461041118562830123871141581959262970148860078865739769786057579467601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15805284153967629943467411255120985342461041118562830123871141581959262970148860078865739769786057579467601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15805284153967629943467411255120985342461041118562830123871141581959262970148860078865739769786057579467601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082E2AtanP4 * (q11EdgeS004G008082E2AtanDown ^ 2)) = q11EdgeS004G008082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E2AtanDown ^ 2) 4 q11EdgeS004G008082E2AtanP4 q11EdgeS004G008082E2AtanP5 q11EdgeS004G008082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2660fd73d1831649 : q11EdgeS004G008082E2AtanP6 = N3.frac (27451290760591156804479763781236768652797256570372005885999327456231436655325702898811261503323380669093115722733106618828500321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E2AtanP6_exact : (q11EdgeS004G008082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G008082E2AtanP6 = N3.frac (27451290760591156804479763781236768652797256570372005885999327456231436655325702898811261503323380669093115722733106618828500321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2660fd73d1831649
  have hBridge2 : q11EdgeS004G008082E2AtanP5 = N3.frac (15805284153967629943467411255120985342461041118562830123871141581959262970148860078865739769786057579467601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ff587376a879b40
  have hBridge3 : q11EdgeS004G008082E2AtanDown = N3.frac (41675443561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41675443561 : Int) * (41675443561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1736842596006096360721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082E2AtanDown ^ 2) = (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanDown) := pow_two q11EdgeS004G008082E2AtanDown
  have hBridge10 : (q11EdgeS004G008082E2AtanDown ^ 2) = N3.frac (1736842596006096360721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15805284153967629943467411255120985342461041118562830123871141581959262970148860078865739769786057579467601 : Int) * (1736842596006096360721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (27451290760591156804479763781236768652797256570372005885999327456231436655325702898811261503323380669093115722733106618828500321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082E2AtanP5 * (q11EdgeS004G008082E2AtanDown ^ 2)) = N3.frac (27451290760591156804479763781236768652797256570372005885999327456231436655325702898811261503323380669093115722733106618828500321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27451290760591156804479763781236768652797256570372005885999327456231436655325702898811261503323380669093115722733106618828500321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (27451290760591156804479763781236768652797256570372005885999327456231436655325702898811261503323380669093115722733106618828500321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082E2AtanP5 * (q11EdgeS004G008082E2AtanDown ^ 2)) = q11EdgeS004G008082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082E2AtanDown ^ 2) 5 q11EdgeS004G008082E2AtanP5 q11EdgeS004G008082E2AtanP6 q11EdgeS004G008082E2AtanP5_exact hBridge19
def q11EdgeS004G008082E2AtanSeries : QI := ⟨((5857561931518251308331279113785695272391469941000381109715761957989821646223662333408730725674460046221210580104265497164898343681106763463957689877163937484399 : Rat) / (45045 * 2 ^ 520)), ((5857561931658870479708492884921728722125029843743432889232031455331304817078917869782754455087781717371900937761811266772366435209321012773567376796899548213649 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G008082E2AtanShifted : QI := ⟨((4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G008082E2AtanPositive : QI := ⟨((4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G008082E2AtanValue : QI := ⟨((311012391285 : Rat) / 1099511627776), ((311012391287 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c9a6d45a01e58221 : q11EdgeS004G008082E2AtanSeries.lo = N3.frac (5857561931518251308331279113785695272391469941000381109715761957989821646223662333408730725674460046221210580104265497164898343681106763463957689877163937484399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4db070b26dac9f3 : q11EdgeS004G008082E2AtanSeries.hi = N3.frac (5857561931658870479708492884921728722125029843743432889232031455331304817078917869782754455087781717371900937761811266772366435209321012773567376796899548213649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E2AtanSeries_exact : atser q11EdgeS004G008082E2AtanRatio = q11EdgeS004G008082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082E2AtanRatio q11EdgeS004G008082E2AtanDown q11EdgeS004G008082E2AtanUp q11EdgeS004G008082E2AtanH0 q11EdgeS004G008082E2AtanP6 q11EdgeS004G008082E2AtanSeries
    q11EdgeS004G008082E2AtanDown_exact q11EdgeS004G008082E2AtanUp_exact q11EdgeS004G008082E2AtanH0_exact q11EdgeS004G008082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082E2AtanDown = N3.frac (41675443561) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082E2AtanUp = N3.frac (20837721781) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G008082E2AtanH0 = N3.frac (8943214613787528188546615220578950079676925284361919797904246852147135321427976918283699842261596365544483197891834141522773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c85c86b991f4c842
  have hBridge7 : q11EdgeS004G008082E2AtanP6 = N3.frac (27451290760591156804479763781236768652797256570372005885999327456231436655325702898811261503323380669093115722733106618828500321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2660fd73d1831649
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (41675443561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41675443561 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G008082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (41675443561 : Int) * (8943214613787528188546615220578950079676925284361919797904246852147135321427976918283699842261596365544483197891834141522773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (372712435890812543467471029242821599790212152802439064435166965768869849756001245984343041762437761930011834548653927947805212757714653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanH0) = N3.frac (372712435890812543467471029242821599790212152802439064435166965768869849756001245984343041762437761930011834548653927947805212757714653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41675443561 : Int) * (27451290760591156804479763781236768652797256570372005885999327456231436655325702898811261503323380669093115722733106618828500321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1144044718769617518400797507431544902767666070974174956076324771486130936082972941232062822772965565006508561356405309559182705066105883081 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanP6) = N3.frac (1144044718769617518400797507431544902767666070974174956076324771486130936082972941232062822772965565006508561356405309559182705066105883081) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1144044718769617518400797507431544902767666070974174956076324771486130936082972941232062822772965565006508561356405309559182705066105883081 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1144044718769617518400797507431544902767666070974174956076324771486130936082972941232062822772965565006508561356405309559182705066105883081 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanP6) / (13 : Rat)) = N3.frac (1144044718769617518400797507431544902767666070974174956076324771486130936082972941232062822772965565006508561356405309559182705066105883081) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((372712435890812543467471029242821599790212152802439064435166965768869849756001245984343041762437761930011834548653927947805212757714653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1144044718769617518400797507431544902767666070974174956076324771486130936082972941232062822772965565006508561356405309559182705066105883081 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5857561931518251308331279113785695272391469941000381109715761957989821646223662333408730725674460046221210580104265497164898343681106763463957689877163937484399 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanH0) - ((q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanP6) / (13 : Rat))) = N3.frac (5857561931518251308331279113785695272391469941000381109715761957989821646223662333408730725674460046221210580104265497164898343681106763463957689877163937484399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((372712435890812543467471029242821599790212152802439064435166965768869849756001245984343041762437761930011834548653927947805212757714653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1144044718769617518400797507431544902767666070974174956076324771486130936082972941232062822772965565006508561356405309559182705066105883081 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5857561931518251316259509014859144674908996667500987285895687829840854091832592999807618112729462528959405941920916862660002673880995558709093835985277707235729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanH0) + ((q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanP6) / (13 : Rat))) = N3.frac (5857561931518251316259509014859144674908996667500987285895687829840854091832592999807618112729462528959405941920916862660002673880995558709093835985277707235729) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20837721781 : Int) * 1099511627776 - (41675443561 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G008082E2AtanUp - q11EdgeS004G008082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5857561931518251316259509014859144674908996667500987285895687829840854091832592999807618112729462528959405941920916862660002673880995558709093835985277707235729 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5857561931658870479708492884921728722125029843743432889232031455331304817078917869782754455087781717371900937761811266772366435209321012773567376796899548213649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanH0) + ((q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G008082E2AtanUp - q11EdgeS004G008082E2AtanDown)) = N3.frac (5857561931658870479708492884921728722125029843743432889232031455331304817078917869782754455087781717371900937761811266772366435209321012773567376796899548213649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G008082E2AtanSeries.lo = N3.frac (5857561931518251308331279113785695272391469941000381109715761957989821646223662333408730725674460046221210580104265497164898343681106763463957689877163937484399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9a6d45a01e58221
  have hBridge52 : q11EdgeS004G008082E2AtanSeries.hi = N3.frac (5857561931658870479708492884921728722125029843743432889232031455331304817078917869782754455087781717371900937761811266772366435209321012773567376796899548213649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4db070b26dac9f3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5857561931518251308331279113785695272391469941000381109715761957989821646223662333408730725674460046221210580104265497164898343681106763463957689877163937484399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5857561931518251308331279113785695272391469941000381109715761957989821646223662333408730725674460046221210580104265497164898343681106763463957689877163937484399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanH0) - ((q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanP6) / (13 : Rat))) = q11EdgeS004G008082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5857561931658870479708492884921728722125029843743432889232031455331304817078917869782754455087781717371900937761811266772366435209321012773567376796899548213649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5857561931658870479708492884921728722125029843743432889232031455331304817078917869782754455087781717371900937761811266772366435209321012773567376796899548213649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanH0) + ((q11EdgeS004G008082E2AtanDown * q11EdgeS004G008082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G008082E2AtanUp - q11EdgeS004G008082E2AtanDown)) = q11EdgeS004G008082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5d06a7cbfdc85a84 : q11EdgeS004G008082E2AtanShifted.lo = N3.frac (4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f18feec19d37f0c7 : q11EdgeS004G008082E2AtanShifted.hi = N3.frac (4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E2AtanShifted_exact : atanS q11EdgeS004G008082E2AtanReduced = q11EdgeS004G008082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082E2AtanReduced q11EdgeS004G008082E2AtanRatio q11EdgeS004G008082E2AtanIndex q11EdgeS004G008082E2AtanSeries q11EdgeS004G008082E2AtanShifted
    q11EdgeS004G008082E2AtanIndex_exact q11EdgeS004G008082E2AtanRatio_exact q11EdgeS004G008082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G008082E2AtanSeries.lo = N3.frac (5857561931518251308331279113785695272391469941000381109715761957989821646223662333408730725674460046221210580104265497164898343681106763463957689877163937484399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9a6d45a01e58221
  have hBridge9 : q11EdgeS004G008082E2AtanSeries.hi = N3.frac (5857561931658870479708492884921728722125029843743432889232031455331304817078917869782754455087781717371900937761811266772366435209321012773567376796899548213649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4db070b26dac9f3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5857561931518251308331279113785695272391469941000381109715761957989821646223662333408730725674460046221210580104265497164898343681106763463957689877163937484399 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G008082E2AtanSeries.lo) = N3.frac (4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5857561931658870479708492884921728722125029843743432889232031455331304817078917869782754455087781717371900937761811266772366435209321012773567376796899548213649 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G008082E2AtanSeries.hi) = N3.frac (4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G008082E2AtanShifted.lo = N3.frac (4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d06a7cbfdc85a84
  have hBridge21 : q11EdgeS004G008082E2AtanShifted.hi = N3.frac (4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f18feec19d37f0c7
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G008082E2AtanSeries.lo) = q11EdgeS004G008082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G008082E2AtanSeries.hi) = q11EdgeS004G008082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G008082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_21941c9558d125e4 : q11EdgeS004G008082E2AtanPositive.lo = N3.frac (4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0645fb64502c2905 : q11EdgeS004G008082E2AtanPositive.hi = N3.frac (4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082E2AtanPositive_exact : atanP q11EdgeS004G008082E2AtanMagnitude = q11EdgeS004G008082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082E2AtanMagnitude q11EdgeS004G008082E2AtanReduced q11EdgeS004G008082E2AtanShifted q11EdgeS004G008082E2AtanPositive
    q11EdgeS004G008082E2AtanReduced_exact q11EdgeS004G008082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082E2AtanMagnitude = N3.frac (15948559176242774129) (54870562618750000000) := rfl
  have hInt5 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (15948559176242774129 : Int) * 1 ≤ (1 : Int) * 54870562618750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38922003442507225871 rfl
  have hBridge8 : q11EdgeS004G008082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082E2AtanShifted.lo = N3.frac (4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d06a7cbfdc85a84
  have hBridge10 : q11EdgeS004G008082E2AtanShifted.hi = N3.frac (4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f18feec19d37f0c7
  have hBridge11 : q11EdgeS004G008082E2AtanPositive.lo = N3.frac (4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21941c9558d125e4
  have hBridge12 : q11EdgeS004G008082E2AtanPositive.hi = N3.frac (4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0645fb64502c2905
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G008082E2AtanShifted.lo = q11EdgeS004G008082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G008082E2AtanShifted.hi = q11EdgeS004G008082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G008082E2AtanValue_exact : atanI q11EdgeS004G008082E2AtanArgument = q11EdgeS004G008082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082E2AtanArgument q11EdgeS004G008082E2AtanMagnitude q11EdgeS004G008082E2AtanPositive q11EdgeS004G008082E2AtanValue
    q11EdgeS004G008082E2AtanMagnitude_exact q11EdgeS004G008082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082E2AtanArgument = N3.frac (15948559176242774129) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (0 : Int) * 54870562618750000000 ≤ (15948559176242774129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15948559176242774129 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082E2AtanPositive.lo = N3.frac (4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21941c9558d125e4
  have hBridge10 : q11EdgeS004G008082E2AtanPositive.hi = N3.frac (4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0645fb64502c2905
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (311012391285 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5016966030203535357837945844551739829131941239324287101974843224137799948848091992826358197255220275304524111376998752667799217298787668670266948125064346116075137647062810624 rfl
  have hInt13 : (4170828083497294144444548079937096231448130978893839851823716861786690539731549610321709852691112951650518298060659819994369675976146766262444399163500015730293153925336878399 : Int) * 1099511627776 < ((311012391285 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9728021963064635695636467144808180552027922857076698242252642743451234737056764539645331933626815000581644957275595587193219914812153084338451404401279845883924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS004G008082E2AtanPositive.lo) = N3.frac (311012391285) 1099511627776 := root129_rdn_cert (311012391285 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((311012391287 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5016966893963266532668998884165663438436311871974163273207236550904573756764101881100533910187204279418188519567360554153570348927162237931575887920747124727606546583789764607 rfl
  have hInt17 : (4170828083510704633687715821878225607320258476017336206593249180897221236888592031938553698259719241325139027189606218732889383071754858051679690345940091313730825310565348033 : Int) * 1099511627776 ≤ (311012391287 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9728021099304904520805414105194256942723552224426822071020249416684460929140754651371156220694830996467980549085233785707448783183778515077142464605597067272393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS004G008082E2AtanPositive.hi) = N3.frac (311012391287) 1099511627776 := root129_rup_cert (311012391287 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082E2AtanValue.lo = N3.frac (311012391285) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G008082E2AtanValue.hi = N3.frac (311012391287) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (311012391285 : Int) * 1099511627776 = (311012391285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082E2AtanPositive.lo) = q11EdgeS004G008082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (311012391287 : Int) * 1099511627776 = (311012391287 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082E2AtanPositive.hi) = q11EdgeS004G008082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082E2 : EV := ⟨⟨((-44057240281 : Rat) / 549755813888), ((-88114480559 : Rat) / 1099511627776)⟩, ⟨((-442753488501 : Rat) / 1099511627776), ((-110688372125 : Rat) / 274877906944)⟩, ⟨((311012391285 : Rat) / 1099511627776), ((311012391287 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G008082E2AtU_exact : edge q11EdgeS004G008082E2U q11EdgeS004G008082Y = q11EdgeS004G008082E2 := by
  refine q11Edge082_exact q11EdgeS004G008082E2U q11EdgeS004G008082Y q11EdgeS004G008082E2LogArgument q11EdgeS004G008082E2AtanArgument q11EdgeS004G008082E2LogValue q11EdgeS004G008082E2AtanValue q11EdgeS004G008082E2
    q11EdgeS004G008082E2LogArgument_exact q11EdgeS004G008082E2AtanArgument_exact q11EdgeS004G008082E2LogValue_exact q11EdgeS004G008082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082E2U = N3.frac (15948559176242774129) (85473823748375605000) := rfl
  have hBridge5 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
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
  have hInt17 : 0 < (85473823748375605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85473823748375604999 rfl
  have hInt18 : (0 : Int) * 85473823748375605000 ≤ (15948559176242774129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15948559176242774129 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082E2LogValue.lo = N3.frac (-442753488501) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G008082E2LogValue.hi = N3.frac (-110688372125) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-442753488501 : Int) * (1099511627776 : Int) = (-442753488501 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E2LogValue.lo) = N3.frac (-442753488501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-110688372125 : Int) * (274877906944 : Int) = (-110688372125 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E2LogValue.hi) = N3.frac (-110688372125) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082E2AtanValue.lo = N3.frac (311012391285) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G008082E2AtanValue.hi = N3.frac (311012391287) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-442753488501 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1542265116277 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1542265116277) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (93979463081815387289398804480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15948559176242774129 : Int) * (-1542265116277 : Int) * (93979463081815387289398804480000 : Int) = (-24596906472398677378043232397733 : Int) * 85473823748375605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E2LogValue.lo) - (1 : Rat))) = N3.frac (-24596906472398677378043232397733) (93979463081815387289398804480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (311012391285 : Int) * (1174743288522692341117485056 : Int) = (213317811140134615969921875 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082E2AtanValue.lo) = N3.frac (213317811140134615969921875) (1174743288522692341117485056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (93979463081815387289398804480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (93979463081815387289398804480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-24596906472398677378043232397733 : Int) * 1174743288522692341117485056 + (213317811140134615969921875 : Int) * 93979463081815387289398804480000) * (93979463081815387289398804480000 : Int) = (-7531481581187908100449482397733 : Int) * 93979463081815387289398804480000 * 1174743288522692341117485056 := rfl
  have hBridge57 : ((q11EdgeS004G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082E2AtanValue.lo)) = N3.frac (-7531481581187908100449482397733) (93979463081815387289398804480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-110688372125 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-385566279069 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E2LogValue.hi) - (1 : Rat)) = N3.frac (-385566279069) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1382050927673755695432335360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (15948559176242774129 : Int) * (-385566279069 : Int) * (1382050927673755695432335360000 : Int) = (-361719212829157776748043965053 : Int) * 85473823748375605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E2LogValue.hi) - (1 : Rat))) = N3.frac (-361719212829157776748043965053) (1382050927673755695432335360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (311012391287 : Int) * (1174743288522692341117485056 : Int) = (213317811141506380035390625 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082E2AtanValue.hi) = N3.frac (213317811141506380035390625) (1174743288522692341117485056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1382050927673755695432335360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23494865770453846822349701120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-361719212829157776748043965053 : Int) * 1174743288522692341117485056 + (213317811141506380035390625 : Int) * 1382050927673755695432335360000) * (23494865770453846822349701120000 : Int) = (-1882870395265554604008934905901 : Int) * 1382050927673755695432335360000 * 1174743288522692341117485056 := rfl
  have hBridge77 : ((q11EdgeS004G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082E2AtanValue.hi)) = N3.frac (-1882870395265554604008934905901) (23494865770453846822349701120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (93979463081815387289398804480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-88114480562 : Int) * 93979463081815387289398804480000 ≤ (-7531481581187908100449482397733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52939423730726317630928235528192 rfl
  have hInt80 : (-7531481581187908100449482397733 : Int) * 1099511627776 < ((-88114480562 : Int)+1) * 93979463081815387289398804480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41040039351089069658470568951807 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082E2AtanValue.lo))) = N3.frac (-88114480562) 1099511627776 := root129_rdn_cert (-88114480562 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (23494865770453846822349701120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-88114480559 : Int)-1) * 23494865770453846822349701120000 < (-1882870395265554604008934905901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794441767875399224816329293823 rfl
  have hInt84 : (-1882870395265554604008934905901 : Int) * 1099511627776 ≤ (-88114480559 : Int) * 23494865770453846822349701120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22700424002578447597533371826176 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082E2AtanValue.hi))) = N3.frac (-88114480559) 1099511627776 := root129_rup_cert (-88114480559 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082E2.g.lo = N3.frac (-44057240281) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-88114480562 : Int) * 549755813888 = (-44057240281 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082E2AtanValue.lo))) = q11EdgeS004G008082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082E2.g.hi = N3.frac (-88114480559) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-88114480559 : Int) * 1099511627776 = (-88114480559 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082E2AtanValue.hi))) = q11EdgeS004G008082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082E2.l.lo = N3.frac (-442753488501) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-442753488501 : Int) * 1099511627776 = (-442753488501 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E2LogValue.lo) = q11EdgeS004G008082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082E2.l.hi = N3.frac (-110688372125) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-110688372125 : Int) * 274877906944 = (-110688372125 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082E2LogValue.hi) = q11EdgeS004G008082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082E2.a.lo = N3.frac (311012391285) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (311012391285 : Int) * 1099511627776 = (311012391285 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G008082E2AtanValue.lo = q11EdgeS004G008082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082E2.a.hi = N3.frac (311012391287) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (311012391287 : Int) * 1099511627776 = (311012391287 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G008082E2AtanValue.hi = q11EdgeS004G008082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082E2_exact : edge (q11EdgeS004G008082X - 2) q11EdgeS004G008082Y = q11EdgeS004G008082E2 := by
  rw [q11EdgeS004G008082E2U_exact]
  exact q11EdgeS004G008082E2AtU_exact

end Li2Lean.P0.Q11Data
end
