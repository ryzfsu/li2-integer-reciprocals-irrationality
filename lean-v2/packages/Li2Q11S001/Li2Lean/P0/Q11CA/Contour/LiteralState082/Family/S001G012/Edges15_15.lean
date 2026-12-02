/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G012.Coordinates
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
def q11EdgeS001G012082E2U : Rat := ((2014549135593930717721 : Rat) / 5008115926149227645000)
def q11EdgeS001G012082E2LogArgument : Rat := ((4271211861318076918344793140122582183433841 : Rat) / 25081225129749536167070217430032246025000000)
def q11EdgeS001G012082E2AtanArgument : Rat := ((2014549135593930717721 : Rat) / 461306450850000000000)
theorem q11EdgeS001G012082E2U_exact : q11EdgeS001G012082X - 2 = q11EdgeS001G012082E2U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030780987892386007721 : Int) * 1 - (2 : Int) * 5008115926149227645000) * (5008115926149227645000 : Int) = (2014549135593930717721 : Int) * 5008115926149227645000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082X - (2 : Rat)) = N3.frac (2014549135593930717721) (5008115926149227645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082E2U = N3.frac (2014549135593930717721) (5008115926149227645000) := rfl
  have hInt9 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2014549135593930717721 : Int) * 5008115926149227645000 = (2014549135593930717721 : Int) * 5008115926149227645000 := rfl
  have hBridge12 : (q11EdgeS001G012082X - (2 : Rat)) = q11EdgeS001G012082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G012082E2LogArgument_exact : q11EdgeS001G012082E2U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082E2LogArgument := by
  have hBridge1 : q11EdgeS001G012082E2U = N3.frac (2014549135593930717721) (5008115926149227645000) := rfl
  have hInt2 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2014549135593930717721 : Int) * (2014549135593930717721 : Int) * (25081225129749536167070217430032246025000000 : Int) = (4058408219722253452622293140122582183433841 : Int) * 5008115926149227645000 * 5008115926149227645000 := rfl
  have hBridge6 : (q11EdgeS001G012082E2U * q11EdgeS001G012082E2U) = N3.frac (4058408219722253452622293140122582183433841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E2U ^ 2) = (q11EdgeS001G012082E2U * q11EdgeS001G012082E2U) := pow_two q11EdgeS001G012082E2U
  have hBridge8 : (q11EdgeS001G012082E2U ^ 2) = N3.frac (4058408219722253452622293140122582183433841) (25081225129749536167070217430032246025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt10 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003249005189981446682808697201289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92261290170000000 : Int) * (92261290170000000 : Int) * (1003249005189981446682808697201289841 : Int) = (8512145663832938628900000000000000 : Int) * 1001623185229845529 * 1001623185229845529 := rfl
  have hBridge14 : (q11EdgeS001G012082Y * q11EdgeS001G012082Y) = N3.frac (8512145663832938628900000000000000) (1003249005189981446682808697201289841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G012082Y ^ 2) = (q11EdgeS001G012082Y * q11EdgeS001G012082Y) := pow_two q11EdgeS001G012082Y
  have hBridge16 : (q11EdgeS001G012082Y ^ 2) = N3.frac (8512145663832938628900000000000000) (1003249005189981446682808697201289841) := hBridge15.trans hBridge14
  have hInt17 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003249005189981446682808697201289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4058408219722253452622293140122582183433841 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 25081225129749536167070217430032246025000000) * (25081225129749536167070217430032246025000000 : Int) = (4271211861318076918344793140122582183433841 : Int) * 25081225129749536167070217430032246025000000 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082E2U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (4271211861318076918344793140122582183433841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082E2LogArgument = N3.frac (4271211861318076918344793140122582183433841) (25081225129749536167070217430032246025000000) := rfl
  have hInt23 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4271211861318076918344793140122582183433841 : Int) * 25081225129749536167070217430032246025000000 = (4271211861318076918344793140122582183433841 : Int) * 25081225129749536167070217430032246025000000 := rfl
  have hBridge26 : ((q11EdgeS001G012082E2U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082E2AtanArgument_exact : q11EdgeS001G012082E2U / q11EdgeS001G012082Y = q11EdgeS001G012082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G012082E2U = N3.frac (2014549135593930717721) (5008115926149227645000) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2014549135593930717721 : Int) * 1001623185229845529 * (461306450850000000000 : Int) = (2014549135593930717721 : Int) * 5008115926149227645000 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082E2U / q11EdgeS001G012082Y) = N3.frac (2014549135593930717721) (461306450850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082E2AtanArgument = N3.frac (2014549135593930717721) (461306450850000000000) := rfl
  have hInt10 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2014549135593930717721 : Int) * 461306450850000000000 = (2014549135593930717721 : Int) * 461306450850000000000 := rfl
  have hBridge13 : (q11EdgeS001G012082E2U / q11EdgeS001G012082Y) = q11EdgeS001G012082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082E2LogK : Int := -2
def q11EdgeS001G012082E2LogDown : Rat := ((748966142111 : Rat) / 1099511627776)
def q11EdgeS001G012082E2LogUp : Rat := ((23405191941 : Rat) / 34359738368)
def q11EdgeS001G012082E2LogY : Rat := ((-350545485665 : Rat) / 1848477769887)
theorem q11EdgeS001G012082E2LogK_exact : logRed q11EdgeS001G012082E2LogArgument = q11EdgeS001G012082E2LogK := by
  have hBridge1 : q11EdgeS001G012082E2LogArgument = N3.frac (4271211861318076918344793140122582183433841) (25081225129749536167070217430032246025000000) := rfl
  have hInt2 : (25081225129749536167070217430032246025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7729431907273106420281814859908689740432239 : Int) * 4271211861318076918344793140122582183433841 + (1316285032840617861189687867562932226507704 : Int) * 25081225129749536167070217430032246025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082E2LogArgument.num = (4271211861318076918344793140122582183433841 : Int) ∧ q11EdgeS001G012082E2LogArgument.den = (25081225129749536167070217430032246025000000 : Nat) := N3.canonical hInt2 (-7729431907273106420281814859908689740432239) (1316285032840617861189687867562932226507704) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4271211861318076918344793140122582183433841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4271211861318076918344793140122582183433841 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4271211861318076918344793140122582183433841 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25081225129749536167070217430032246025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25081225129749536167070217430032246025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25081225129749536167070217430032246025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3135153141218692020883777178754030753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4271211861318076918344793140122582183433841 : Int) * 8 * (3135153141218692020883777178754030753125000 : Int) = (4271211861318076918344793140122582183433841 : Int) * 25081225129749536167070217430032246025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G012082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4271211861318076918344793140122582183433841) (3135153141218692020883777178754030753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3135153141218692020883777178754030753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3135153141218692020883777178754030753124999 rfl
  have hInt42 : (4 : Int) * 3135153141218692020883777178754030753125000 < (4271211861318076918344793140122582183433841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273023019079462671499270705351623537801522 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G012082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G012082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4271211861318076918344793140122582183433841 : Int) - (Nat.log2 25081225129749536167070217430032246025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G012082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G012082E2LogDown_exact : rdn (q11EdgeS001G012082E2LogArgument / pow2z q11EdgeS001G012082E2LogK) = q11EdgeS001G012082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G012082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G012082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G012082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G012082E2LogArgument = N3.frac (4271211861318076918344793140122582183433841) (25081225129749536167070217430032246025000000) := rfl
  have hInt11 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4271211861318076918344793140122582183433841 : Int) * 4 * (6270306282437384041767554357508061506250000 : Int) = (4271211861318076918344793140122582183433841 : Int) * 25081225129749536167070217430032246025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082E2LogArgument / pow2z q11EdgeS001G012082E2LogK) = N3.frac (4271211861318076918344793140122582183433841) (6270306282437384041767554357508061506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6270306282437384041767554357508061506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (748966142111 : Int) * 6270306282437384041767554357508061506250000 ≤ (4271211861318076918344793140122582183433841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2503641697695664555878698765512524420217616 rfl
  have hInt19 : (4271211861318076918344793140122582183433841 : Int) * 1099511627776 < ((748966142111 : Int)+1) * 6270306282437384041767554357508061506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3766664584741719485888855591995537086032383 rfl
  have hBridge20 : (rdn (q11EdgeS001G012082E2LogArgument / pow2z q11EdgeS001G012082E2LogK)) = N3.frac (748966142111) 1099511627776 := root129_rdn_cert (748966142111 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G012082E2LogDown = N3.frac (748966142111) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (748966142111 : Int) * 1099511627776 = (748966142111 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G012082E2LogArgument / pow2z q11EdgeS001G012082E2LogK)) = q11EdgeS001G012082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G012082E2LogUp_exact : rup (q11EdgeS001G012082E2LogArgument / pow2z q11EdgeS001G012082E2LogK) = q11EdgeS001G012082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G012082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G012082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G012082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G012082E2LogArgument = N3.frac (4271211861318076918344793140122582183433841) (25081225129749536167070217430032246025000000) := rfl
  have hInt18 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4271211861318076918344793140122582183433841 : Int) * 4 * (6270306282437384041767554357508061506250000 : Int) = (4271211861318076918344793140122582183433841 : Int) * 25081225129749536167070217430032246025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G012082E2LogArgument / pow2z q11EdgeS001G012082E2LogK) = N3.frac (4271211861318076918344793140122582183433841) (6270306282437384041767554357508061506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6270306282437384041767554357508061506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((748966142112 : Int)-1) * 6270306282437384041767554357508061506250000 < (4271211861318076918344793140122582183433841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503641697695664555878698765512524420217615 rfl
  have hInt26 : (4271211861318076918344793140122582183433841 : Int) * 1099511627776 ≤ (748966142112 : Int) * 6270306282437384041767554357508061506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3766664584741719485888855591995537086032384 rfl
  have hBridge27 : (rup (q11EdgeS001G012082E2LogArgument / pow2z q11EdgeS001G012082E2LogK)) = N3.frac (748966142112) 1099511627776 := root129_rup_cert (748966142112 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G012082E2LogUp = N3.frac (23405191941) (34359738368) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (748966142112 : Int) * 34359738368 = (23405191941 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G012082E2LogArgument / pow2z q11EdgeS001G012082E2LogK)) = q11EdgeS001G012082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G012082E2LogY_exact : logCoordinate q11EdgeS001G012082E2LogDown = q11EdgeS001G012082E2LogY := by
  have hBridge1 : q11EdgeS001G012082E2LogDown = N3.frac (748966142111) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748966142111 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-350545485665 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082E2LogDown - (1 : Rat)) = N3.frac (-350545485665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((748966142111 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1848477769887 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082E2LogDown + (1 : Rat)) = N3.frac (1848477769887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-350545485665 : Int) * 1099511627776 * (1848477769887 : Int) = (-350545485665 : Int) * 1099511627776 * (1848477769887 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082E2LogDown - (1 : Rat)) / (q11EdgeS001G012082E2LogDown + (1 : Rat))) = N3.frac (-350545485665) (1848477769887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082E2LogDown = ((q11EdgeS001G012082E2LogDown - (1 : Rat)) / (q11EdgeS001G012082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082E2LogDown = N3.frac (-350545485665) (1848477769887) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082E2LogY = N3.frac (-350545485665) (1848477769887) := rfl
  have hInt23 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-350545485665 : Int) * 1848477769887 = (-350545485665 : Int) * 1848477769887 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082E2LogDown = q11EdgeS001G012082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082E2LogH0 : Rat := ((576211200397725687265602502514683821800920520584908375165809347360096144883627369350462095429674153441313065750023266877796 : Rat) / 569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371)
def q11EdgeS001G012082E2LogH1 : Rat := ((56761867847581029474037622964732173089375453576725550056516554204908043210579630907993902921285873 : Rat) / 166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059)
def q11EdgeS001G012082E2LogH2 : Rat := ((50045377725414673679919725484528469748052921373572816709899187254174149536 : Rat) / 243784209734991553631236069256910908667838982981243954551998413255901677055)
def q11EdgeS001G012082E2LogH3 : Rat := ((2097189720850165016370400341430947115154816302217 : Rat) / 14269445723292953496585260301280842933210756351219)
def q11EdgeS001G012082E2LogH4 : Rat := ((477672962482859045041364 : Rat) / 4176174524825620684880051)
def q11EdgeS001G012082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082E2LogP1 : Rat := ((122882137520110720492225 : Rat) / 3416870065766416923992769)
def q11EdgeS001G012082E2LogP2 : Rat := ((15100019721511402891903761340591398546285450625 : Rat) / 11675001046330598315387940246502507854445164287361)
def q11EdgeS001G012082E2LogP3 : Rat := ((1855522699975148194027216645608953667216736034396065824538555933890625 : Rat) / 39891961592998617866929538605676330509282742669658101653963376714602092609)
def q11EdgeS001G012082E2LogP4 : Rat := ((228010595590033305347507987871862561910283809759098266657405247749256219285241064559312890625 : Rat) / 136305649431820565472029375793541898093320342723927138863404737391507564479248602109329626984344321)
def q11EdgeS001G012082E2LogP5 : Rat := ((28018429363336823614468871856840927280293300966129287434294877999050225430396364323505589250835758875957787587890625 : Rat) / 465738693338438905173122408307560799642745051694368140575450990741803180147707593875303643921605211851206873124964810214849)
def q11EdgeS001G012082E2LogP6 : Rat := ((3442964490123063819763627419750646575945250872456647465425971065268625866962818392951186284744582465108396680305502326928803245449462890625 : Rat) / 1591368599737276825650273479699993721394004207432065017915572293094894192581088541313872304654855439851447641863118454302721487148726729161812426881)
theorem q11EdgeS001G012082E2LogH6_exact : hsum (q11EdgeS001G012082E2LogY ^ 2) 6 0 = q11EdgeS001G012082E2LogH6 := by
  have hBridge1 : q11EdgeS001G012082E2LogY = N3.frac (-350545485665) (1848477769887) := rfl
  have hInt2 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350545485665 : Int) * (-350545485665 : Int) * (3416870065766416923992769 : Int) = (122882137520110720492225 : Int) * 1848477769887 * 1848477769887 := rfl
  have hBridge6 : (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) = N3.frac (122882137520110720492225) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E2LogY ^ 2) = (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) := pow_two q11EdgeS001G012082E2LogY
  have hBridge8 : (q11EdgeS001G012082E2LogY ^ 2) = N3.frac (122882137520110720492225) (3416870065766416923992769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082E2LogH5_exact : hsum (q11EdgeS001G012082E2LogY ^ 2) 5 1 = q11EdgeS001G012082E2LogH5 := by
  have hBridge1 : q11EdgeS001G012082E2LogY = N3.frac (-350545485665) (1848477769887) := rfl
  have hInt2 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350545485665 : Int) * (-350545485665 : Int) * (3416870065766416923992769 : Int) = (122882137520110720492225 : Int) * 1848477769887 * 1848477769887 := rfl
  have hBridge6 : (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) = N3.frac (122882137520110720492225) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E2LogY ^ 2) = (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) := pow_two q11EdgeS001G012082E2LogY
  have hBridge8 : (q11EdgeS001G012082E2LogY ^ 2) = N3.frac (122882137520110720492225) (3416870065766416923992769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122882137520110720492225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3416870065766416923992769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH6)) = q11EdgeS001G012082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082E2LogY ^ 2) 5 0 q11EdgeS001G012082E2LogH6 q11EdgeS001G012082E2LogH5 q11EdgeS001G012082E2LogH6_exact hBridge32
theorem q11EdgeS001G012082E2LogH4_exact : hsum (q11EdgeS001G012082E2LogY ^ 2) 4 2 = q11EdgeS001G012082E2LogH4 := by
  have hBridge1 : q11EdgeS001G012082E2LogY = N3.frac (-350545485665) (1848477769887) := rfl
  have hInt2 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350545485665 : Int) * (-350545485665 : Int) * (3416870065766416923992769 : Int) = (122882137520110720492225 : Int) * 1848477769887 * 1848477769887 := rfl
  have hBridge6 : (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) = N3.frac (122882137520110720492225) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E2LogY ^ 2) = (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) := pow_two q11EdgeS001G012082E2LogY
  have hBridge8 : (q11EdgeS001G012082E2LogY ^ 2) = N3.frac (122882137520110720492225) (3416870065766416923992769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E2LogH4 = N3.frac (477672962482859045041364) (4176174524825620684880051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37585570723430586163920459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122882137520110720492225 : Int) * (1 : Int) * (37585570723430586163920459 : Int) = (122882137520110720492225 : Int) * 3416870065766416923992769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH5) = N3.frac (122882137520110720492225) (37585570723430586163920459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37585570723430586163920459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4176174524825620684880051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37585570723430586163920459 + (122882137520110720492225 : Int) * 9) * (4176174524825620684880051 : Int) = (477672962482859045041364 : Int) * 9 * 37585570723430586163920459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH5)) = N3.frac (477672962482859045041364) (4176174524825620684880051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4176174524825620684880051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4176174524825620684880051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (477672962482859045041364 : Int) * 4176174524825620684880051 = (477672962482859045041364 : Int) * 4176174524825620684880051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH5)) = q11EdgeS001G012082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082E2LogY ^ 2) 4 1 q11EdgeS001G012082E2LogH5 q11EdgeS001G012082E2LogH4 q11EdgeS001G012082E2LogH5_exact hBridge32
theorem q11EdgeS001G012082E2LogH3_exact : hsum (q11EdgeS001G012082E2LogY ^ 2) 3 3 = q11EdgeS001G012082E2LogH3 := by
  have hBridge1 : q11EdgeS001G012082E2LogY = N3.frac (-350545485665) (1848477769887) := rfl
  have hInt2 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350545485665 : Int) * (-350545485665 : Int) * (3416870065766416923992769 : Int) = (122882137520110720492225 : Int) * 1848477769887 * 1848477769887 := rfl
  have hBridge6 : (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) = N3.frac (122882137520110720492225) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E2LogY ^ 2) = (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) := pow_two q11EdgeS001G012082E2LogY
  have hBridge8 : (q11EdgeS001G012082E2LogY ^ 2) = N3.frac (122882137520110720492225) (3416870065766416923992769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E2LogH3 = N3.frac (2097189720850165016370400341430947115154816302217) (14269445723292953496585260301280842933210756351219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082E2LogH4 = N3.frac (477672962482859045041364) (4176174524825620684880051) := rfl
  have hInt19 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4176174524825620684880051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14269445723292953496585260301280842933210756351219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122882137520110720492225 : Int) * (477672962482859045041364 : Int) * (14269445723292953496585260301280842933210756351219 : Int) = (58697474665457374001077441247969553267565394900 : Int) * 3416870065766416923992769 * 4176174524825620684880051 := rfl
  have hBridge23 : ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH4) = N3.frac (58697474665457374001077441247969553267565394900) (14269445723292953496585260301280842933210756351219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14269445723292953496585260301280842933210756351219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14269445723292953496585260301280842933210756351219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14269445723292953496585260301280842933210756351219 + (58697474665457374001077441247969553267565394900 : Int) * 7) * (14269445723292953496585260301280842933210756351219 : Int) = (2097189720850165016370400341430947115154816302217 : Int) * 7 * 14269445723292953496585260301280842933210756351219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH4)) = N3.frac (2097189720850165016370400341430947115154816302217) (14269445723292953496585260301280842933210756351219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14269445723292953496585260301280842933210756351219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14269445723292953496585260301280842933210756351219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2097189720850165016370400341430947115154816302217 : Int) * 14269445723292953496585260301280842933210756351219 = (2097189720850165016370400341430947115154816302217 : Int) * 14269445723292953496585260301280842933210756351219 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH4)) = q11EdgeS001G012082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082E2LogY ^ 2) 3 2 q11EdgeS001G012082E2LogH4 q11EdgeS001G012082E2LogH3 q11EdgeS001G012082E2LogH4_exact hBridge32
theorem q11EdgeS001G012082E2LogH2_exact : hsum (q11EdgeS001G012082E2LogY ^ 2) 2 4 = q11EdgeS001G012082E2LogH2 := by
  have hBridge1 : q11EdgeS001G012082E2LogY = N3.frac (-350545485665) (1848477769887) := rfl
  have hInt2 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350545485665 : Int) * (-350545485665 : Int) * (3416870065766416923992769 : Int) = (122882137520110720492225 : Int) * 1848477769887 * 1848477769887 := rfl
  have hBridge6 : (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) = N3.frac (122882137520110720492225) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E2LogY ^ 2) = (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) := pow_two q11EdgeS001G012082E2LogY
  have hBridge8 : (q11EdgeS001G012082E2LogY ^ 2) = N3.frac (122882137520110720492225) (3416870065766416923992769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E2LogH2 = N3.frac (50045377725414673679919725484528469748052921373572816709899187254174149536) (243784209734991553631236069256910908667838982981243954551998413255901677055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082E2LogH3 = N3.frac (2097189720850165016370400341430947115154816302217) (14269445723292953496585260301280842933210756351219) := rfl
  have hInt19 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14269445723292953496585260301280842933210756351219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48756841946998310726247213851382181733567796596248790910399682651180335411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122882137520110720492225 : Int) * (2097189720850165016370400341430947115154816302217 : Int) * (48756841946998310726247213851382181733567796596248790910399682651180335411 : Int) = (257707155683272590734502326629257602897024955464805159899900920598762825 : Int) * 3416870065766416923992769 * 14269445723292953496585260301280842933210756351219 := rfl
  have hBridge23 : ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH3) = N3.frac (257707155683272590734502326629257602897024955464805159899900920598762825) (48756841946998310726247213851382181733567796596248790910399682651180335411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48756841946998310726247213851382181733567796596248790910399682651180335411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (243784209734991553631236069256910908667838982981243954551998413255901677055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48756841946998310726247213851382181733567796596248790910399682651180335411 + (257707155683272590734502326629257602897024955464805159899900920598762825 : Int) * 5) * (243784209734991553631236069256910908667838982981243954551998413255901677055 : Int) = (50045377725414673679919725484528469748052921373572816709899187254174149536 : Int) * 5 * 48756841946998310726247213851382181733567796596248790910399682651180335411 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH3)) = N3.frac (50045377725414673679919725484528469748052921373572816709899187254174149536) (243784209734991553631236069256910908667838982981243954551998413255901677055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (243784209734991553631236069256910908667838982981243954551998413255901677055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (243784209734991553631236069256910908667838982981243954551998413255901677055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50045377725414673679919725484528469748052921373572816709899187254174149536 : Int) * 243784209734991553631236069256910908667838982981243954551998413255901677055 = (50045377725414673679919725484528469748052921373572816709899187254174149536 : Int) * 243784209734991553631236069256910908667838982981243954551998413255901677055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH3)) = q11EdgeS001G012082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082E2LogY ^ 2) 2 3 q11EdgeS001G012082E2LogH3 q11EdgeS001G012082E2LogH2 q11EdgeS001G012082E2LogH3_exact hBridge32
theorem q11EdgeS001G012082E2LogH1_exact : hsum (q11EdgeS001G012082E2LogY ^ 2) 1 5 = q11EdgeS001G012082E2LogH1 := by
  have hBridge1 : q11EdgeS001G012082E2LogY = N3.frac (-350545485665) (1848477769887) := rfl
  have hInt2 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350545485665 : Int) * (-350545485665 : Int) * (3416870065766416923992769 : Int) = (122882137520110720492225 : Int) * 1848477769887 * 1848477769887 := rfl
  have hBridge6 : (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) = N3.frac (122882137520110720492225) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E2LogY ^ 2) = (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) := pow_two q11EdgeS001G012082E2LogY
  have hBridge8 : (q11EdgeS001G012082E2LogY ^ 2) = N3.frac (122882137520110720492225) (3416870065766416923992769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E2LogH1 = N3.frac (56761867847581029474037622964732173089375453576725550056516554204908043210579630907993902921285873) (166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082E2LogH2 = N3.frac (50045377725414673679919725484528469748052921373572816709899187254174149536) (243784209734991553631236069256910908667838982981243954551998413255901677055) := rfl
  have hInt19 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (243784209734991553631236069256910908667838982981243954551998413255901677055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122882137520110720492225 : Int) * (50045377725414673679919725484528469748052921373572816709899187254174149536 : Int) * (166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059 : Int) = (1229936597580058355803432826622510903207906541051530519573883415775331756070941159748499335071520 : Int) * 3416870065766416923992769 * 243784209734991553631236069256910908667838982981243954551998413255901677055 := rfl
  have hBridge23 : ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH2) = N3.frac (1229936597580058355803432826622510903207906541051530519573883415775331756070941159748499335071520) (166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059 + (1229936597580058355803432826622510903207906541051530519573883415775331756070941159748499335071520 : Int) * 3) * (166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059 : Int) = (56761867847581029474037622964732173089375453576725550056516554204908043210579630907993902921285873 : Int) * 3 * 166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH2)) = N3.frac (56761867847581029474037622964732173089375453576725550056516554204908043210579630907993902921285873) (166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56761867847581029474037622964732173089375453576725550056516554204908043210579630907993902921285873 : Int) * 166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059 = (56761867847581029474037622964732173089375453576725550056516554204908043210579630907993902921285873 : Int) * 166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH2)) = q11EdgeS001G012082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082E2LogY ^ 2) 1 4 q11EdgeS001G012082E2LogH2 q11EdgeS001G012082E2LogH1 q11EdgeS001G012082E2LogH2_exact hBridge32
theorem q11EdgeS001G012082E2LogH0_exact : hsum (q11EdgeS001G012082E2LogY ^ 2) 0 6 = q11EdgeS001G012082E2LogH0 := by
  have hBridge1 : q11EdgeS001G012082E2LogY = N3.frac (-350545485665) (1848477769887) := rfl
  have hInt2 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350545485665 : Int) * (-350545485665 : Int) * (3416870065766416923992769 : Int) = (122882137520110720492225 : Int) * 1848477769887 * 1848477769887 := rfl
  have hBridge6 : (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) = N3.frac (122882137520110720492225) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E2LogY ^ 2) = (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) := pow_two q11EdgeS001G012082E2LogY
  have hBridge8 : (q11EdgeS001G012082E2LogY ^ 2) = N3.frac (122882137520110720492225) (3416870065766416923992769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E2LogH0 = N3.frac (576211200397725687265602502514683821800920520584908375165809347360096144883627369350462095429674153441313065750023266877796) (569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082E2LogH1 = N3.frac (56761867847581029474037622964732173089375453576725550056516554204908043210579630907993902921285873) (166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059) := rfl
  have hInt19 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122882137520110720492225 : Int) * (56761867847581029474037622964732173089375453576725550056516554204908043210579630907993902921285873 : Int) * (569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371 : Int) = (6975019650744803165119559027665066682009901847347314462480358675670035814206976836202086192156672289837998597288498837425 : Int) * 3416870065766416923992769 * 166595793750002913354702570414328986558502641107022058610828012367398134363526069244736210758643059 := rfl
  have hBridge23 : ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH1) = N3.frac (6975019650744803165119559027665066682009901847347314462480358675670035814206976836202086192156672289837998597288498837425) (569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371 + (6975019650744803165119559027665066682009901847347314462480358675670035814206976836202086192156672289837998597288498837425 : Int) * 1) * (569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371 : Int) = (576211200397725687265602502514683821800920520584908375165809347360096144883627369350462095429674153441313065750023266877796 : Int) * 1 * 569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH1)) = N3.frac (576211200397725687265602502514683821800920520584908375165809347360096144883627369350462095429674153441313065750023266877796) (569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (576211200397725687265602502514683821800920520584908375165809347360096144883627369350462095429674153441313065750023266877796 : Int) * 569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371 = (576211200397725687265602502514683821800920520584908375165809347360096144883627369350462095429674153441313065750023266877796 : Int) * 569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082E2LogY ^ 2) * q11EdgeS001G012082E2LogH1)) = q11EdgeS001G012082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082E2LogY ^ 2) 0 5 q11EdgeS001G012082E2LogH1 q11EdgeS001G012082E2LogH0 q11EdgeS001G012082E2LogH1_exact hBridge32
theorem q11EdgeS001G012082E2LogP0_exact : (q11EdgeS001G012082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082E2LogP0 := by
  have hBridge1 : q11EdgeS001G012082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082E2LogP1_exact : (q11EdgeS001G012082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082E2LogP1 := by
  have hBridge1 : q11EdgeS001G012082E2LogP1 = N3.frac (122882137520110720492225) (3416870065766416923992769) := rfl
  have hBridge2 : q11EdgeS001G012082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082E2LogY = N3.frac (-350545485665) (1848477769887) := rfl
  have hInt4 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350545485665 : Int) * (-350545485665 : Int) * (3416870065766416923992769 : Int) = (122882137520110720492225 : Int) * 1848477769887 * 1848477769887 := rfl
  have hBridge8 : (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) = N3.frac (122882137520110720492225) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E2LogY ^ 2) = (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) := pow_two q11EdgeS001G012082E2LogY
  have hBridge10 : (q11EdgeS001G012082E2LogY ^ 2) = N3.frac (122882137520110720492225) (3416870065766416923992769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (122882137520110720492225 : Int) * (3416870065766416923992769 : Int) = (122882137520110720492225 : Int) * 1 * 3416870065766416923992769 := rfl
  have hBridge15 : (q11EdgeS001G012082E2LogP0 * (q11EdgeS001G012082E2LogY ^ 2)) = N3.frac (122882137520110720492225) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122882137520110720492225 : Int) * 3416870065766416923992769 = (122882137520110720492225 : Int) * 3416870065766416923992769 := rfl
  have hBridge19 : (q11EdgeS001G012082E2LogP0 * (q11EdgeS001G012082E2LogY ^ 2)) = q11EdgeS001G012082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E2LogY ^ 2) 0 q11EdgeS001G012082E2LogP0 q11EdgeS001G012082E2LogP1 q11EdgeS001G012082E2LogP0_exact hBridge19
theorem q11EdgeS001G012082E2LogP2_exact : (q11EdgeS001G012082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082E2LogP2 := by
  have hBridge1 : q11EdgeS001G012082E2LogP2 = N3.frac (15100019721511402891903761340591398546285450625) (11675001046330598315387940246502507854445164287361) := rfl
  have hBridge2 : q11EdgeS001G012082E2LogP1 = N3.frac (122882137520110720492225) (3416870065766416923992769) := rfl
  have hBridge3 : q11EdgeS001G012082E2LogY = N3.frac (-350545485665) (1848477769887) := rfl
  have hInt4 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350545485665 : Int) * (-350545485665 : Int) * (3416870065766416923992769 : Int) = (122882137520110720492225 : Int) * 1848477769887 * 1848477769887 := rfl
  have hBridge8 : (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) = N3.frac (122882137520110720492225) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E2LogY ^ 2) = (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) := pow_two q11EdgeS001G012082E2LogY
  have hBridge10 : (q11EdgeS001G012082E2LogY ^ 2) = N3.frac (122882137520110720492225) (3416870065766416923992769) := hBridge9.trans hBridge8
  have hInt11 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11675001046330598315387940246502507854445164287361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122882137520110720492225 : Int) * (122882137520110720492225 : Int) * (11675001046330598315387940246502507854445164287361 : Int) = (15100019721511402891903761340591398546285450625 : Int) * 3416870065766416923992769 * 3416870065766416923992769 := rfl
  have hBridge15 : (q11EdgeS001G012082E2LogP1 * (q11EdgeS001G012082E2LogY ^ 2)) = N3.frac (15100019721511402891903761340591398546285450625) (11675001046330598315387940246502507854445164287361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11675001046330598315387940246502507854445164287361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11675001046330598315387940246502507854445164287361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15100019721511402891903761340591398546285450625 : Int) * 11675001046330598315387940246502507854445164287361 = (15100019721511402891903761340591398546285450625 : Int) * 11675001046330598315387940246502507854445164287361 := rfl
  have hBridge19 : (q11EdgeS001G012082E2LogP1 * (q11EdgeS001G012082E2LogY ^ 2)) = q11EdgeS001G012082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E2LogY ^ 2) 1 q11EdgeS001G012082E2LogP1 q11EdgeS001G012082E2LogP2 q11EdgeS001G012082E2LogP1_exact hBridge19
theorem q11EdgeS001G012082E2LogP3_exact : (q11EdgeS001G012082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082E2LogP3 := by
  have hBridge1 : q11EdgeS001G012082E2LogP3 = N3.frac (1855522699975148194027216645608953667216736034396065824538555933890625) (39891961592998617866929538605676330509282742669658101653963376714602092609) := rfl
  have hBridge2 : q11EdgeS001G012082E2LogP2 = N3.frac (15100019721511402891903761340591398546285450625) (11675001046330598315387940246502507854445164287361) := rfl
  have hBridge3 : q11EdgeS001G012082E2LogY = N3.frac (-350545485665) (1848477769887) := rfl
  have hInt4 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350545485665 : Int) * (-350545485665 : Int) * (3416870065766416923992769 : Int) = (122882137520110720492225 : Int) * 1848477769887 * 1848477769887 := rfl
  have hBridge8 : (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) = N3.frac (122882137520110720492225) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E2LogY ^ 2) = (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) := pow_two q11EdgeS001G012082E2LogY
  have hBridge10 : (q11EdgeS001G012082E2LogY ^ 2) = N3.frac (122882137520110720492225) (3416870065766416923992769) := hBridge9.trans hBridge8
  have hInt11 : (11675001046330598315387940246502507854445164287361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39891961592998617866929538605676330509282742669658101653963376714602092609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15100019721511402891903761340591398546285450625 : Int) * (122882137520110720492225 : Int) * (39891961592998617866929538605676330509282742669658101653963376714602092609 : Int) = (1855522699975148194027216645608953667216736034396065824538555933890625 : Int) * 11675001046330598315387940246502507854445164287361 * 3416870065766416923992769 := rfl
  have hBridge15 : (q11EdgeS001G012082E2LogP2 * (q11EdgeS001G012082E2LogY ^ 2)) = N3.frac (1855522699975148194027216645608953667216736034396065824538555933890625) (39891961592998617866929538605676330509282742669658101653963376714602092609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39891961592998617866929538605676330509282742669658101653963376714602092609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39891961592998617866929538605676330509282742669658101653963376714602092609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1855522699975148194027216645608953667216736034396065824538555933890625 : Int) * 39891961592998617866929538605676330509282742669658101653963376714602092609 = (1855522699975148194027216645608953667216736034396065824538555933890625 : Int) * 39891961592998617866929538605676330509282742669658101653963376714602092609 := rfl
  have hBridge19 : (q11EdgeS001G012082E2LogP2 * (q11EdgeS001G012082E2LogY ^ 2)) = q11EdgeS001G012082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E2LogY ^ 2) 2 q11EdgeS001G012082E2LogP2 q11EdgeS001G012082E2LogP3 q11EdgeS001G012082E2LogP2_exact hBridge19
theorem q11EdgeS001G012082E2LogP4_exact : (q11EdgeS001G012082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082E2LogP4 := by
  have hBridge1 : q11EdgeS001G012082E2LogP4 = N3.frac (228010595590033305347507987871862561910283809759098266657405247749256219285241064559312890625) (136305649431820565472029375793541898093320342723927138863404737391507564479248602109329626984344321) := rfl
  have hBridge2 : q11EdgeS001G012082E2LogP3 = N3.frac (1855522699975148194027216645608953667216736034396065824538555933890625) (39891961592998617866929538605676330509282742669658101653963376714602092609) := rfl
  have hBridge3 : q11EdgeS001G012082E2LogY = N3.frac (-350545485665) (1848477769887) := rfl
  have hInt4 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350545485665 : Int) * (-350545485665 : Int) * (3416870065766416923992769 : Int) = (122882137520110720492225 : Int) * 1848477769887 * 1848477769887 := rfl
  have hBridge8 : (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) = N3.frac (122882137520110720492225) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E2LogY ^ 2) = (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) := pow_two q11EdgeS001G012082E2LogY
  have hBridge10 : (q11EdgeS001G012082E2LogY ^ 2) = N3.frac (122882137520110720492225) (3416870065766416923992769) := hBridge9.trans hBridge8
  have hInt11 : (39891961592998617866929538605676330509282742669658101653963376714602092609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136305649431820565472029375793541898093320342723927138863404737391507564479248602109329626984344321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1855522699975148194027216645608953667216736034396065824538555933890625 : Int) * (122882137520110720492225 : Int) * (136305649431820565472029375793541898093320342723927138863404737391507564479248602109329626984344321 : Int) = (228010595590033305347507987871862561910283809759098266657405247749256219285241064559312890625 : Int) * 39891961592998617866929538605676330509282742669658101653963376714602092609 * 3416870065766416923992769 := rfl
  have hBridge15 : (q11EdgeS001G012082E2LogP3 * (q11EdgeS001G012082E2LogY ^ 2)) = N3.frac (228010595590033305347507987871862561910283809759098266657405247749256219285241064559312890625) (136305649431820565472029375793541898093320342723927138863404737391507564479248602109329626984344321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136305649431820565472029375793541898093320342723927138863404737391507564479248602109329626984344321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136305649431820565472029375793541898093320342723927138863404737391507564479248602109329626984344321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (228010595590033305347507987871862561910283809759098266657405247749256219285241064559312890625 : Int) * 136305649431820565472029375793541898093320342723927138863404737391507564479248602109329626984344321 = (228010595590033305347507987871862561910283809759098266657405247749256219285241064559312890625 : Int) * 136305649431820565472029375793541898093320342723927138863404737391507564479248602109329626984344321 := rfl
  have hBridge19 : (q11EdgeS001G012082E2LogP3 * (q11EdgeS001G012082E2LogY ^ 2)) = q11EdgeS001G012082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E2LogY ^ 2) 3 q11EdgeS001G012082E2LogP3 q11EdgeS001G012082E2LogP4 q11EdgeS001G012082E2LogP3_exact hBridge19
theorem q11EdgeS001G012082E2LogP5_exact : (q11EdgeS001G012082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082E2LogP5 := by
  have hBridge1 : q11EdgeS001G012082E2LogP5 = N3.frac (28018429363336823614468871856840927280293300966129287434294877999050225430396364323505589250835758875957787587890625) (465738693338438905173122408307560799642745051694368140575450990741803180147707593875303643921605211851206873124964810214849) := rfl
  have hBridge2 : q11EdgeS001G012082E2LogP4 = N3.frac (228010595590033305347507987871862561910283809759098266657405247749256219285241064559312890625) (136305649431820565472029375793541898093320342723927138863404737391507564479248602109329626984344321) := rfl
  have hBridge3 : q11EdgeS001G012082E2LogY = N3.frac (-350545485665) (1848477769887) := rfl
  have hInt4 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350545485665 : Int) * (-350545485665 : Int) * (3416870065766416923992769 : Int) = (122882137520110720492225 : Int) * 1848477769887 * 1848477769887 := rfl
  have hBridge8 : (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) = N3.frac (122882137520110720492225) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E2LogY ^ 2) = (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) := pow_two q11EdgeS001G012082E2LogY
  have hBridge10 : (q11EdgeS001G012082E2LogY ^ 2) = N3.frac (122882137520110720492225) (3416870065766416923992769) := hBridge9.trans hBridge8
  have hInt11 : (136305649431820565472029375793541898093320342723927138863404737391507564479248602109329626984344321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (465738693338438905173122408307560799642745051694368140575450990741803180147707593875303643921605211851206873124964810214849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (228010595590033305347507987871862561910283809759098266657405247749256219285241064559312890625 : Int) * (122882137520110720492225 : Int) * (465738693338438905173122408307560799642745051694368140575450990741803180147707593875303643921605211851206873124964810214849 : Int) = (28018429363336823614468871856840927280293300966129287434294877999050225430396364323505589250835758875957787587890625 : Int) * 136305649431820565472029375793541898093320342723927138863404737391507564479248602109329626984344321 * 3416870065766416923992769 := rfl
  have hBridge15 : (q11EdgeS001G012082E2LogP4 * (q11EdgeS001G012082E2LogY ^ 2)) = N3.frac (28018429363336823614468871856840927280293300966129287434294877999050225430396364323505589250835758875957787587890625) (465738693338438905173122408307560799642745051694368140575450990741803180147707593875303643921605211851206873124964810214849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (465738693338438905173122408307560799642745051694368140575450990741803180147707593875303643921605211851206873124964810214849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (465738693338438905173122408307560799642745051694368140575450990741803180147707593875303643921605211851206873124964810214849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28018429363336823614468871856840927280293300966129287434294877999050225430396364323505589250835758875957787587890625 : Int) * 465738693338438905173122408307560799642745051694368140575450990741803180147707593875303643921605211851206873124964810214849 = (28018429363336823614468871856840927280293300966129287434294877999050225430396364323505589250835758875957787587890625 : Int) * 465738693338438905173122408307560799642745051694368140575450990741803180147707593875303643921605211851206873124964810214849 := rfl
  have hBridge19 : (q11EdgeS001G012082E2LogP4 * (q11EdgeS001G012082E2LogY ^ 2)) = q11EdgeS001G012082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E2LogY ^ 2) 4 q11EdgeS001G012082E2LogP4 q11EdgeS001G012082E2LogP5 q11EdgeS001G012082E2LogP4_exact hBridge19
theorem q11EdgeS001G012082E2LogP6_exact : (q11EdgeS001G012082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082E2LogP6 := by
  have hBridge1 : q11EdgeS001G012082E2LogP6 = N3.frac (3442964490123063819763627419750646575945250872456647465425971065268625866962818392951186284744582465108396680305502326928803245449462890625) (1591368599737276825650273479699993721394004207432065017915572293094894192581088541313872304654855439851447641863118454302721487148726729161812426881) := rfl
  have hBridge2 : q11EdgeS001G012082E2LogP5 = N3.frac (28018429363336823614468871856840927280293300966129287434294877999050225430396364323505589250835758875957787587890625) (465738693338438905173122408307560799642745051694368140575450990741803180147707593875303643921605211851206873124964810214849) := rfl
  have hBridge3 : q11EdgeS001G012082E2LogY = N3.frac (-350545485665) (1848477769887) := rfl
  have hInt4 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350545485665 : Int) * (-350545485665 : Int) * (3416870065766416923992769 : Int) = (122882137520110720492225 : Int) * 1848477769887 * 1848477769887 := rfl
  have hBridge8 : (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) = N3.frac (122882137520110720492225) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E2LogY ^ 2) = (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) := pow_two q11EdgeS001G012082E2LogY
  have hBridge10 : (q11EdgeS001G012082E2LogY ^ 2) = N3.frac (122882137520110720492225) (3416870065766416923992769) := hBridge9.trans hBridge8
  have hInt11 : (465738693338438905173122408307560799642745051694368140575450990741803180147707593875303643921605211851206873124964810214849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1591368599737276825650273479699993721394004207432065017915572293094894192581088541313872304654855439851447641863118454302721487148726729161812426881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28018429363336823614468871856840927280293300966129287434294877999050225430396364323505589250835758875957787587890625 : Int) * (122882137520110720492225 : Int) * (1591368599737276825650273479699993721394004207432065017915572293094894192581088541313872304654855439851447641863118454302721487148726729161812426881 : Int) = (3442964490123063819763627419750646575945250872456647465425971065268625866962818392951186284744582465108396680305502326928803245449462890625 : Int) * 465738693338438905173122408307560799642745051694368140575450990741803180147707593875303643921605211851206873124964810214849 * 3416870065766416923992769 := rfl
  have hBridge15 : (q11EdgeS001G012082E2LogP5 * (q11EdgeS001G012082E2LogY ^ 2)) = N3.frac (3442964490123063819763627419750646575945250872456647465425971065268625866962818392951186284744582465108396680305502326928803245449462890625) (1591368599737276825650273479699993721394004207432065017915572293094894192581088541313872304654855439851447641863118454302721487148726729161812426881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1591368599737276825650273479699993721394004207432065017915572293094894192581088541313872304654855439851447641863118454302721487148726729161812426881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1591368599737276825650273479699993721394004207432065017915572293094894192581088541313872304654855439851447641863118454302721487148726729161812426881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3442964490123063819763627419750646575945250872456647465425971065268625866962818392951186284744582465108396680305502326928803245449462890625 : Int) * 1591368599737276825650273479699993721394004207432065017915572293094894192581088541313872304654855439851447641863118454302721487148726729161812426881 = (3442964490123063819763627419750646575945250872456647465425971065268625866962818392951186284744582465108396680305502326928803245449462890625 : Int) * 1591368599737276825650273479699993721394004207432065017915572293094894192581088541313872304654855439851447641863118454302721487148726729161812426881 := rfl
  have hBridge19 : (q11EdgeS001G012082E2LogP5 * (q11EdgeS001G012082E2LogY ^ 2)) = q11EdgeS001G012082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E2LogY ^ 2) 5 q11EdgeS001G012082E2LogP5 q11EdgeS001G012082E2LogP6 q11EdgeS001G012082E2LogP5_exact hBridge19
def q11EdgeS001G012082E2LogPositive : QI := ⟨((-1946379638645 : Rat) / 1099511627776), ((-1946379636771 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G012082E2LogPositive_exact : logPos q11EdgeS001G012082E2LogArgument q11EdgeS001G012082E2LogK = q11EdgeS001G012082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082E2LogArgument q11EdgeS001G012082E2LogK q11EdgeS001G012082E2LogDown q11EdgeS001G012082E2LogUp q11EdgeS001G012082E2LogY q11EdgeS001G012082E2LogH0 q11EdgeS001G012082E2LogP6 q11EdgeS001G012082E2LogPositive
    q11EdgeS001G012082E2LogDown_exact q11EdgeS001G012082E2LogUp_exact q11EdgeS001G012082E2LogY_exact q11EdgeS001G012082E2LogH0_exact q11EdgeS001G012082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082E2LogDown = N3.frac (748966142111) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G012082E2LogUp = N3.frac (23405191941) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G012082E2LogY = N3.frac (-350545485665) (1848477769887) := rfl
  have hBridge7 : q11EdgeS001G012082E2LogH0 = N3.frac (576211200397725687265602502514683821800920520584908375165809347360096144883627369350462095429674153441313065750023266877796) (569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371) := rfl
  have hBridge8 : q11EdgeS001G012082E2LogP6 = N3.frac (3442964490123063819763627419750646575945250872456647465425971065268625866962818392951186284744582465108396680305502326928803245449462890625) (1591368599737276825650273479699993721394004207432065017915572293094894192581088541313872304654855439851447641863118454302721487148726729161812426881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (748966142111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748966142110 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1848477769887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1848477769886 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-350545485665 : Int) * 1 < (0 : Int) * 1848477769887 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350545485664 rfl
  have hBridge16 : q11EdgeS001G012082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G012082E2LogY) = N3.frac (350545485665) (1848477769887) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-350545485665) (1848477769887))
  have hInt18 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1052220425926172470450280327396565879796346866024890184810379800720267032101078832022439530721434332851056188970970730840473227264108077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-350545485665 : Int) * (576211200397725687265602502514683821800920520584908375165809347360096144883627369350462095429674153441313065750023266877796 : Int) * (1052220425926172470450280327396565879796346866024890184810379800720267032101078832022439530721434332851056188970970730840473227264108077 : Int) = (-201988235089033392203966535092849224107121998832501336242024662573141588749325361095844070834568702970782819708651983572726907024794340 : Int) * 1848477769887 * 569236180746980884100482943487018755118910618737561060703328988684426109069420392514260009237517481151475067152734768040371 := rfl
  have hBridge22 : (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogH0) = N3.frac (-201988235089033392203966535092849224107121998832501336242024662573141588749325361095844070834568702970782819708651983572726907024794340) (1052220425926172470450280327396565879796346866024890184810379800720267032101078832022439530721434332851056188970970730840473227264108077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1052220425926172470450280327396565879796346866024890184810379800720267032101078832022439530721434332851056188970970730840473227264108077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1052220425926172470450280327396565879796346866024890184810379800720267032101078832022439530721434332851056188970970730840473227264108077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-201988235089033392203966535092849224107121998832501336242024662573141588749325361095844070834568702970782819708651983572726907024794340 : Int) * (1052220425926172470450280327396565879796346866024890184810379800720267032101078832022439530721434332851056188970970730840473227264108077 : Int) = (-403976470178066784407933070185698448214243997665002672484049325146283177498650722191688141669137405941565639417303967145453814049588680 : Int) * 1 * 1052220425926172470450280327396565879796346866024890184810379800720267032101078832022439530721434332851056188970970730840473227264108077 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogH0)) = N3.frac (-403976470178066784407933070185698448214243997665002672484049325146283177498650722191688141669137405941565639417303967145453814049588680) (1052220425926172470450280327396565879796346866024890184810379800720267032101078832022439530721434332851056188970970730840473227264108077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1591368599737276825650273479699993721394004207432065017915572293094894192581088541313872304654855439851447641863118454302721487148726729161812426881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2941609480310559400780384040347503759930290898207118495371763773589376746368518047258756542604700232702974403599682262124809134159554514612614883603994131132447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350545485665 : Int) * (3442964490123063819763627419750646575945250872456647465425971065268625866962818392951186284744582465108396680305502326928803245449462890625 : Int) * (2941609480310559400780384040347503759930290898207118495371763773589376746368518047258756542604700232702974403599682262124809134159554514612614883603994131132447 : Int) = (1206915659317538502316830799358601217162497273535580457425438323178827868221662852054268408823676640709065831167166053765044941553310170207535400390625 : Int) * 1848477769887 * 1591368599737276825650273479699993721394004207432065017915572293094894192581088541313872304654855439851447641863118454302721487148726729161812426881 := rfl
  have hBridge32 : ((-q11EdgeS001G012082E2LogY) * q11EdgeS001G012082E2LogP6) = N3.frac (1206915659317538502316830799358601217162497273535580457425438323178827868221662852054268408823676640709065831167166053765044941553310170207535400390625) (2941609480310559400780384040347503759930290898207118495371763773589376746368518047258756542604700232702974403599682262124809134159554514612614883603994131132447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1848477769887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-350545485665 : Int) * (-350545485665 : Int) * (3416870065766416923992769 : Int) = (122882137520110720492225 : Int) * 1848477769887 * 1848477769887 := rfl
  have hBridge37 : (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) = N3.frac (122882137520110720492225) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G012082E2LogY ^ 2) = (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogY) := pow_two q11EdgeS001G012082E2LogY
  have hBridge39 : (q11EdgeS001G012082E2LogY ^ 2) = N3.frac (122882137520110720492225) (3416870065766416923992769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3416870065766416923992769 - (122882137520110720492225 : Int) * 1) * (3416870065766416923992769 : Int) = (3293987928246306203500544 : Int) * 1 * 3416870065766416923992769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G012082E2LogY ^ 2)) = N3.frac (3293987928246306203500544) (3416870065766416923992769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2941609480310559400780384040347503759930290898207118495371763773589376746368518047258756542604700232702974403599682262124809134159554514612614883603994131132447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3416870065766416923992769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2835819311608635345216622671590212361575834752388637098256784340871820707765215527206899216315784278168132818183171085345264460240380914125743766477880554422272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3293987928246306203500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1206915659317538502316830799358601217162497273535580457425438323178827868221662852054268408823676640709065831167166053765044941553310170207535400390625 : Int) * 3416870065766416923992769 * (2835819311608635345216622671590212361575834752388637098256784340871820707765215527206899216315784278168132818183171085345264460240380914125743766477880554422272 : Int) = (1206915659317538502316830799358601217162497273535580457425438323178827868221662852054268408823676640709065831167166053765044941553310170207535400390625 : Int) * 2941609480310559400780384040347503759930290898207118495371763773589376746368518047258756542604700232702974403599682262124809134159554514612614883603994131132447 * (3293987928246306203500544 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G012082E2LogY) * q11EdgeS001G012082E2LogP6) / ((1 : Rat) - (q11EdgeS001G012082E2LogY ^ 2))) = N3.frac (1206915659317538502316830799358601217162497273535580457425438323178827868221662852054268408823676640709065831167166053765044941553310170207535400390625) (2835819311608635345216622671590212361575834752388637098256784340871820707765215527206899216315784278168132818183171085345264460240380914125743766477880554422272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2835819311608635345216622671590212361575834752388637098256784340871820707765215527206899216315784278168132818183171085345264460240380914125743766477880554422272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1206915659317538502316830799358601217162497273535580457425438323178827868221662852054268408823676640709065831167166053765044941553310170207535400390625 : Int) * (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 : Int) = (1206915659317538502316830799358601217162497273535580457425438323178827868221662852054268408823676640709065831167166053765044941553310170207535400390625 : Int) * 1 * 2835819311608635345216622671590212361575834752388637098256784340871820707765215527206899216315784278168132818183171085345264460240380914125743766477880554422272 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G012082E2LogY) * q11EdgeS001G012082E2LogP6) / ((1 : Rat) - (q11EdgeS001G012082E2LogY ^ 2)))) = N3.frac (1206915659317538502316830799358601217162497273535580457425438323178827868221662852054268408823676640709065831167166053765044941553310170207535400390625) (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G012082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G012082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G012082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G012082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((23405191941 : Int) * 1099511627776 - (748966142111 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G012082E2LogUp - q11EdgeS001G012082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (748966142111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (748966142111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (748966142111 : Int) = (1 : Int) * 1099511627776 * (748966142111 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G012082E2LogUp - q11EdgeS001G012082E2LogDown) / q11EdgeS001G012082E2LogDown) = N3.frac (1) (748966142111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1052220425926172470450280327396565879796346866024890184810379800720267032101078832022439530721434332851056188970970730840473227264108077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-403976470178066784407933070185698448214243997665002672484049325146283177498650722191688141669137405941565639417303967145453814049588680 : Int) * 1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 - (1206915659317538502316830799358601217162497273535580457425438323178827868221662852054268408823676640709065831167166053765044941553310170207535400390625 : Int) * 1052220425926172470450280327396565879796346866024890184810379800720267032101078832022439530721434332851056188970970730840473227264108077) * (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 : Int) = (-544374662323231712954610534232455225866182264293673011901125468452724749182758557606095658400958227501544058903573216390371785064884642407882071954806955216865 : Int) * 1052220425926172470450280327396565879796346866024890184810379800720267032101078832022439530721434332851056188970970730840473227264108077 * 1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082E2LogY) * q11EdgeS001G012082E2LogP6) / ((1 : Rat) - (q11EdgeS001G012082E2LogY ^ 2))))) = N3.frac (-544374662323231712954610534232455225866182264293673011901125468452724749182758557606095658400958227501544058903573216390371785064884642407882071954806955216865) (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G012082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (676112010862501941970973651788285341638525665375861429752536854951815773907951242257809452132173604528458790345948001228633990345092037707744542712659968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-544374662323231712954610534232455225866182264293673011901125468452724749182758557606095658400958227501544058903573216390371785064884642407882071954806955216865 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136) * (676112010862501941970973651788285341638525665375861429752536854951815773907951242257809452132173604528458790345948001228633990345092037707744542712659968000000000000000000000 : Int) = (-1196868335124112266555822422918000253665040844898588354634805328734824557496543232187454457480325349991991247810786195163668271073728460650588216166424595914526428743259660373 : Int) * 1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082E2LogY) * q11EdgeS001G012082E2LogP6) / ((1 : Rat) - (q11EdgeS001G012082E2LogY ^ 2))))) + ((q11EdgeS001G012082E2LogK : Rat) * L2.hi)) = N3.frac (-1196868335124112266555822422918000253665040844898588354634805328734824557496543232187454457480325349991991247810786195163668271073728460650588216166424595914526428743259660373) (676112010862501941970973651788285341638525665375861429752536854951815773907951242257809452132173604528458790345948001228633990345092037707744542712659968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1052220425926172470450280327396565879796346866024890184810379800720267032101078832022439530721434332851056188970970730840473227264108077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-403976470178066784407933070185698448214243997665002672484049325146283177498650722191688141669137405941565639417303967145453814049588680 : Int) * 1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 + (1206915659317538502316830799358601217162497273535580457425438323178827868221662852054268408823676640709065831167166053765044941553310170207535400390625 : Int) * 1052220425926172470450280327396565879796346866024890184810379800720267032101078832022439530721434332851056188970970730840473227264108077) * (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 : Int) = (-544374659909400394319533529598793627148979829968678464829964553601848102825102821162769954292421409854190777485441554056039677534794759301261731539736154435615 : Int) * 1052220425926172470450280327396565879796346866024890184810379800720267032101078832022439530721434332851056188970970730840473227264108077 * 1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082E2LogY) * q11EdgeS001G012082E2LogP6) / ((1 : Rat) - (q11EdgeS001G012082E2LogY ^ 2))))) = N3.frac (-544374659909400394319533529598793627148979829968678464829964553601848102825102821162769954292421409854190777485441554056039677534794759301261731539736154435615) (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748966142111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-544374659909400394319533529598793627148979829968678464829964553601848102825102821162769954292421409854190777485441554056039677534794759301261731539736154435615 : Int) * 748966142111 + (1 : Int) * 1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136) * (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 : Int) = (-544374659907507238439605679175434542995877689017968332821533264732994910919408897214535479621937009079056507593379914704827532120231968438675955704603875831839 : Int) * 1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 * 748966142111 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082E2LogY) * q11EdgeS001G012082E2LogP6) / ((1 : Rat) - (q11EdgeS001G012082E2LogY ^ 2))))) + ((q11EdgeS001G012082E2LogUp - q11EdgeS001G012082E2LogDown) / q11EdgeS001G012082E2LogDown)) = N3.frac (-544374659907507238439605679175434542995877689017968332821533264732994910919408897214535479621937009079056507593379914704827532120231968438675955704603875831839) (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G012082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (676112010862501941970973651788285341638525665375861429752536854951815773907951242257809452132173604528458790345948001228633990345092037707744542712659968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-544374659907507238439605679175434542995877689017968332821533264732994910919408897214535479621937009079056507593379914704827532120231968438675955704603875831839 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136) * (676112010862501941970973651788285341638525665375861429752536854951815773907951242257809452132173604528458790345948001228633990345092037707744542712659968000000000000000000000 : Int) = (-1196868333972205073124997821568823218230546255118117081479035962245357663651172727458931203330513398378710736657322313688356807830799075916171549796774966178984253561642934187 : Int) * 1417909655804317672608311335795106180787917376194318549128392170435910353882607763603449608157892139084066409091585542672632230120190457062871883238940277211136 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082E2LogY) * q11EdgeS001G012082E2LogP6) / ((1 : Rat) - (q11EdgeS001G012082E2LogY ^ 2))))) + ((q11EdgeS001G012082E2LogUp - q11EdgeS001G012082E2LogDown) / q11EdgeS001G012082E2LogDown)) + ((q11EdgeS001G012082E2LogK : Rat) * L2.lo)) = N3.frac (-1196868333972205073124997821568823218230546255118117081479035962245357663651172727458931203330513398378710736657322313688356807830799075916171549796774966178984253561642934187) (676112010862501941970973651788285341638525665375861429752536854951815773907951242257809452132173604528458790345948001228633990345092037707744542712659968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (676112010862501941970973651788285341638525665375861429752536854951815773907951242257809452132173604528458790345948001228633990345092037707744542712659968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1946379638645 : Int) * 676112010862501941970973651788285341638525665375861429752536854951815773907951242257809452132173604528458790345948001228633990345092037707744542712659968000000000000000000000 ≤ (-1196868335124112266555822422918000253665040844898588354634805328734824557496543232187454457480325349991991247810786195163668271073728460650588216166424595914526428743259660373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237091406313338053528134624513987544854130298263374491054229034766005682449647660225980096737550528337159276634122691285864123519523634008210610653270328326496835045846679552 rfl
  have hInt115 : (-1196868335124112266555822422918000253665040844898588354634805328734824557496543232187454457480325349991991247810786195163668271073728460650588216166424595914526428743259660373 : Int) * 1099511627776 < ((-1946379638645 : Int)+1) * 676112010862501941970973651788285341638525665375861429752536854951815773907951242257809452132173604528458790345948001228633990345092037707744542712659968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439020604549163888442839027274297796784395367112486938698307820185810091458303582031829355394623076191299513711825309942769866825568403699533932059389639673503164954153320447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082E2LogY) * q11EdgeS001G012082E2LogP6) / ((1 : Rat) - (q11EdgeS001G012082E2LogY ^ 2))))) + ((q11EdgeS001G012082E2LogK : Rat) * L2.hi))) = N3.frac (-1946379638645) 1099511627776 := root129_rdn_cert (-1946379638645 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (676112010862501941970973651788285341638525665375861429752536854951815773907951242257809452132173604528458790345948001228633990345092037707744542712659968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1946379636771 : Int)-1) * 676112010862501941970973651788285341638525665375861429752536854951815773907951242257809452132173604528458790345948001228633990345092037707744542712659968000000000000000000000 < (-1196868333972205073124997821568823218230546255118117081479035962245357663651172727458931203330513398378710736657322313688356807830799075916171549796774966178984253561642934187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 414648356856852225274412813634720485286903093182025119022750920400980848734279058277162135793793324176240620416355696880079739122771297319663023162819700165651875162790821887 rfl
  have hInt119 : (-1196868333972205073124997821568823218230546255118117081479035962245357663651172727458931203330513398378710736657322313688356807830799075916171549796774966178984253561642934187 : Int) * 1099511627776 ≤ (-1946379636771 : Int) * 676112010862501941970973651788285341638525665375861429752536854951815773907951242257809452132173604528458790345948001228633990345092037707744542712659968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 261463654005649716696560838153564856351622572193836310729785934550834925173672183980647316338380280352218169929592304348554251222320740388081519549840267834348124837209178112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082E2LogY) * q11EdgeS001G012082E2LogP6) / ((1 : Rat) - (q11EdgeS001G012082E2LogY ^ 2))))) + ((q11EdgeS001G012082E2LogUp - q11EdgeS001G012082E2LogDown) / q11EdgeS001G012082E2LogDown)) + ((q11EdgeS001G012082E2LogK : Rat) * L2.lo))) = N3.frac (-1946379636771) 1099511627776 := root129_rup_cert (-1946379636771 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G012082E2LogPositive.lo = N3.frac (-1946379638645) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G012082E2LogPositive.hi = N3.frac (-1946379636771) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1946379638645 : Int) * 1099511627776 = (-1946379638645 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082E2LogY) * q11EdgeS001G012082E2LogP6) / ((1 : Rat) - (q11EdgeS001G012082E2LogY ^ 2))))) + ((q11EdgeS001G012082E2LogK : Rat) * L2.hi))) = q11EdgeS001G012082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1946379636771 : Int) * 1099511627776 = (-1946379636771 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G012082E2LogY * q11EdgeS001G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082E2LogY) * q11EdgeS001G012082E2LogP6) / ((1 : Rat) - (q11EdgeS001G012082E2LogY ^ 2))))) + ((q11EdgeS001G012082E2LogUp - q11EdgeS001G012082E2LogDown) / q11EdgeS001G012082E2LogDown)) + ((q11EdgeS001G012082E2LogK : Rat) * L2.lo))) = q11EdgeS001G012082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G012082E2LogValue : QI := ⟨((-1946379638645 : Rat) / 1099511627776), ((-1946379636771 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G012082E2LogValue_exact : logI q11EdgeS001G012082E2LogArgument = q11EdgeS001G012082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082E2LogArgument q11EdgeS001G012082E2LogK q11EdgeS001G012082E2LogPositive q11EdgeS001G012082E2LogValue q11EdgeS001G012082E2LogK_exact q11EdgeS001G012082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082E2LogArgument = N3.frac (4271211861318076918344793140122582183433841) (25081225129749536167070217430032246025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25081225129749536167070217430032246025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081225129749536167070217430032246024999999 rfl
  have hInt7 : (0 : Int) * 25081225129749536167070217430032246025000000 < (4271211861318076918344793140122582183433841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4271211861318076918344793140122582183433840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082E2LogPositive.lo = N3.frac (-1946379638645) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G012082E2LogPositive.hi = N3.frac (-1946379636771) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G012082E2LogValue.lo = N3.frac (-1946379638645) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G012082E2LogValue.hi = N3.frac (-1946379636771) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1946379638645 : Int) * 1099511627776 = (-1946379638645 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G012082E2LogPositive.lo = q11EdgeS001G012082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1946379636771 : Int) * 1099511627776 = (-1946379636771 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G012082E2LogPositive.hi = q11EdgeS001G012082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082E2AtanMagnitude : Rat := ((2014549135593930717721 : Rat) / 461306450850000000000)
def q11EdgeS001G012082E2AtanReduced : Rat := ((461306450850000000000 : Rat) / 2014549135593930717721)
def q11EdgeS001G012082E2AtanRatio : Rat := ((-169323332193930717721 : Rat) / 8519502993225722870884)
def q11EdgeS001G012082E2AtanDown : Rat := ((-21852562615 : Rat) / 1099511627776)
def q11EdgeS001G012082E2AtanUp : Rat := ((-10926281307 : Rat) / 549755813888)
def q11EdgeS001G012082E2AtanIndex : Nat := 1
theorem q11EdgeS001G012082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082E2AtanArgument = q11EdgeS001G012082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082E2AtanArgument = N3.frac (2014549135593930717721) (461306450850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt5 : (0 : Int) * 461306450850000000000 ≤ (2014549135593930717721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2014549135593930717721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082E2AtanMagnitude = N3.frac (2014549135593930717721) (461306450850000000000) := rfl
  have hInt8 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2014549135593930717721 : Int) * 461306450850000000000 = (2014549135593930717721 : Int) * 461306450850000000000 := rfl
  have hBridge11 : q11EdgeS001G012082E2AtanArgument = q11EdgeS001G012082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082E2AtanMagnitude = q11EdgeS001G012082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G012082E2AtanMagnitude = N3.frac (2014549135593930717721) (461306450850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt5 : (1 : Int) * 461306450850000000000 < (2014549135593930717721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1553242684743930717720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2014549135593930717721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2014549135593930717721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 461306450850000000000 * (2014549135593930717721 : Int) = (461306450850000000000 : Int) * 1 * (2014549135593930717721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082E2AtanMagnitude) = N3.frac (461306450850000000000) (2014549135593930717721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082E2AtanReduced = N3.frac (461306450850000000000) (2014549135593930717721) := rfl
  have hInt14 : (2014549135593930717721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2014549135593930717721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (461306450850000000000 : Int) * 2014549135593930717721 = (461306450850000000000 : Int) * 2014549135593930717721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082E2AtanMagnitude) = q11EdgeS001G012082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082E2AtanIndex_exact : atIdx q11EdgeS001G012082E2AtanReduced = q11EdgeS001G012082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G012082E2AtanReduced = N3.frac (461306450850000000000) (2014549135593930717721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2014549135593930717721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2014549135593930717720 rfl
  have hInt12 : (1 : Int) * 2014549135593930717721 ≤ (461306450850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1675902471206069282279 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G012082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2014549135593930717721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2014549135593930717720 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (461306450850000000000 : Int) * 8 < (3 : Int) * 2014549135593930717721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2353195799981792153162 rfl
  have hBridge25 : q11EdgeS001G012082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G012082E2AtanIndex]
theorem q11EdgeS001G012082E2AtanRatio_exact : (q11EdgeS001G012082E2AtanReduced - (q11EdgeS001G012082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082E2AtanReduced * ((q11EdgeS001G012082E2AtanIndex : Rat) / 4)) = q11EdgeS001G012082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G012082E2AtanReduced = N3.frac (461306450850000000000) (2014549135593930717721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G012082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G012082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G012082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2014549135593930717721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8058196542375722870884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((461306450850000000000 : Int) * 4 - (1 : Int) * 2014549135593930717721) * (8058196542375722870884 : Int) = (-169323332193930717721 : Int) * 2014549135593930717721 * 4 := rfl
  have hBridge16 : (q11EdgeS001G012082E2AtanReduced - ((q11EdgeS001G012082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-169323332193930717721) (8058196542375722870884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2014549135593930717721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2014549135593930717721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (461306450850000000000 : Int) * (1 : Int) * (2014549135593930717721 : Int) = (115326612712500000000 : Int) * 2014549135593930717721 * 4 := rfl
  have hBridge22 : (q11EdgeS001G012082E2AtanReduced * ((q11EdgeS001G012082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (115326612712500000000) (2014549135593930717721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2014549135593930717721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2014549135593930717721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2014549135593930717721 + (115326612712500000000 : Int) * 1) * (2014549135593930717721 : Int) = (2129875748306430717721 : Int) * 1 * 2014549135593930717721 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082E2AtanReduced * ((q11EdgeS001G012082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2129875748306430717721) (2014549135593930717721) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8058196542375722870884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2014549135593930717721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8519502993225722870884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2129875748306430717721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-169323332193930717721 : Int) * 2014549135593930717721 * (8519502993225722870884 : Int) = (-169323332193930717721 : Int) * 8058196542375722870884 * (2129875748306430717721 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082E2AtanReduced - ((q11EdgeS001G012082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082E2AtanReduced * ((q11EdgeS001G012082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-169323332193930717721) (8519502993225722870884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082E2AtanRatio = N3.frac (-169323332193930717721) (8519502993225722870884) := rfl
  have hInt35 : (8519502993225722870884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8519502993225722870884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-169323332193930717721 : Int) * 8519502993225722870884 = (-169323332193930717721 : Int) * 8519502993225722870884 := rfl
  have hBridge38 : ((q11EdgeS001G012082E2AtanReduced - ((q11EdgeS001G012082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082E2AtanReduced * ((q11EdgeS001G012082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082E2AtanDown_exact : rdn q11EdgeS001G012082E2AtanRatio = q11EdgeS001G012082E2AtanDown := by
  have hBridge1 : q11EdgeS001G012082E2AtanRatio = N3.frac (-169323332193930717721) (8519502993225722870884) := rfl
  have hInt2 : 0 < (8519502993225722870884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-21852562615 : Int) * 8519502993225722870884 ≤ (-169323332193930717721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7139881115445491383164 rfl
  have hInt4 : (-169323332193930717721 : Int) * 1099511627776 < ((-21852562615 : Int)+1) * 8519502993225722870884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1379621877780231487719 rfl
  have hBridge5 : (rdn q11EdgeS001G012082E2AtanRatio) = N3.frac (-21852562615) 1099511627776 := root129_rdn_cert (-21852562615 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082E2AtanDown = N3.frac (-21852562615) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-21852562615 : Int) * 1099511627776 = (-21852562615 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082E2AtanRatio) = q11EdgeS001G012082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082E2AtanUp_exact : rup q11EdgeS001G012082E2AtanRatio = q11EdgeS001G012082E2AtanUp := by
  have hBridge1 : q11EdgeS001G012082E2AtanRatio = N3.frac (-169323332193930717721) (8519502993225722870884) := rfl
  have hInt2 : 0 < (8519502993225722870884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-21852562614 : Int)-1) * 8519502993225722870884 < (-169323332193930717721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7139881115445491383163 rfl
  have hInt4 : (-169323332193930717721 : Int) * 1099511627776 ≤ (-21852562614 : Int) * 8519502993225722870884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1379621877780231487720 rfl
  have hBridge5 : (rup q11EdgeS001G012082E2AtanRatio) = N3.frac (-21852562614) 1099511627776 := root129_rup_cert (-21852562614 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082E2AtanUp = N3.frac (-10926281307) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-21852562614 : Int) * 549755813888 = (-10926281307 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082E2AtanRatio) = q11EdgeS001G012082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082E2AtanH0 : Rat := ((1789263599612607870142749873901227822728064474012389691560514894366281722869566997581399389615009389820244829682319009520593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G012082E2AtanH1 : Rat := ((493296097246484717838001719395737139089591660157150930897162375159324619011265506641118410863587071 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G012082E2AtanH2 : Rat := ((1224079652860497892299959828833631035452766414245421168466382526625276795893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G012082E2AtanH3 : Rat := ((144644224071310627711786483971993960107642807568799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G012082E2AtanH4 : Rat := ((13293886205325338461023911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G012082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082E2AtanP1 : Rat := ((477534492842495638225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G012082E2AtanP2 : Rat := ((228039191854339517933781213828150081150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G012082E2AtanP3 : Rat := ((108896579830374584173668094982028861333684982947581351732640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G012082E2AtanP4 : Rat := ((52001873021580266747794931048064387347524026254594877827840653326036772923937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G012082E2AtanP5 : Rat := ((24832688060220188918844420549961690340049987504528497022206517777379593629072355253533390042369619140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G012082E2AtanP6 : Rat := ((11858465098753144699641944891572219236717357839921595026053913362333825527433732799856056472950379682645888006731035400390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G012082E2AtanH6_exact : hsum (-q11EdgeS001G012082E2AtanDown ^ 2) 6 0 = q11EdgeS001G012082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G012082E2AtanDown = N3.frac (-21852562615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21852562615 : Int) * (-21852562615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477534492842495638225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E2AtanDown ^ 2) = (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) := pow_two q11EdgeS001G012082E2AtanDown
  have hBridge8 : (q11EdgeS001G012082E2AtanDown ^ 2) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082E2AtanDown ^ 2)) = N3.frac (-477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082E2AtanH5_exact : hsum (-q11EdgeS001G012082E2AtanDown ^ 2) 5 1 = q11EdgeS001G012082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G012082E2AtanDown = N3.frac (-21852562615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21852562615 : Int) * (-21852562615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477534492842495638225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E2AtanDown ^ 2) = (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) := pow_two q11EdgeS001G012082E2AtanDown
  have hBridge8 : (q11EdgeS001G012082E2AtanDown ^ 2) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082E2AtanDown ^ 2)) = N3.frac (-477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-477534492842495638225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH6)) = q11EdgeS001G012082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082E2AtanDown ^ 2) 5 0 q11EdgeS001G012082E2AtanH6 q11EdgeS001G012082E2AtanH5 q11EdgeS001G012082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_52048a46f939a7db : q11EdgeS001G012082E2AtanH4 = N3.frac (13293886205325338461023911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E2AtanH4_exact : hsum (-q11EdgeS001G012082E2AtanDown ^ 2) 4 2 = q11EdgeS001G012082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G012082E2AtanDown = N3.frac (-21852562615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21852562615 : Int) * (-21852562615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477534492842495638225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E2AtanDown ^ 2) = (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) := pow_two q11EdgeS001G012082E2AtanDown
  have hBridge8 : (q11EdgeS001G012082E2AtanDown ^ 2) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082E2AtanDown ^ 2)) = N3.frac (-477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082E2AtanH4 = N3.frac (13293886205325338461023911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52048a46f939a7db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-477534492842495638225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-477534492842495638225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH5) = N3.frac (-477534492842495638225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-477534492842495638225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293886205325338461023911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH5)) = N3.frac (13293886205325338461023911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293886205325338461023911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293886205325338461023911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH5)) = q11EdgeS001G012082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082E2AtanDown ^ 2) 4 1 q11EdgeS001G012082E2AtanH5 q11EdgeS001G012082E2AtanH4 q11EdgeS001G012082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0511335190d68db7 : q11EdgeS001G012082E2AtanH3 = N3.frac (144644224071310627711786483971993960107642807568799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E2AtanH3_exact : hsum (-q11EdgeS001G012082E2AtanDown ^ 2) 3 3 = q11EdgeS001G012082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G012082E2AtanDown = N3.frac (-21852562615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21852562615 : Int) * (-21852562615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477534492842495638225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E2AtanDown ^ 2) = (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) := pow_two q11EdgeS001G012082E2AtanDown
  have hBridge8 : (q11EdgeS001G012082E2AtanDown ^ 2) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082E2AtanDown ^ 2)) = N3.frac (-477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082E2AtanH3 = N3.frac (144644224071310627711786483971993960107642807568799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0511335190d68db7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082E2AtanH4 = N3.frac (13293886205325338461023911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52048a46f939a7db
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-477534492842495638225 : Int) * (13293886205325338461023911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6348289206965884339759209559722691184930597975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH4) = N3.frac (-6348289206965884339759209559722691184930597975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6348289206965884339759209559722691184930597975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144644224071310627711786483971993960107642807568799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH4)) = N3.frac (144644224071310627711786483971993960107642807568799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144644224071310627711786483971993960107642807568799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144644224071310627711786483971993960107642807568799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH4)) = q11EdgeS001G012082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082E2AtanDown ^ 2) 3 2 q11EdgeS001G012082E2AtanH4 q11EdgeS001G012082E2AtanH3 q11EdgeS001G012082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5e03031626126c5b : q11EdgeS001G012082E2AtanH2 = N3.frac (1224079652860497892299959828833631035452766414245421168466382526625276795893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E2AtanH2_exact : hsum (-q11EdgeS001G012082E2AtanDown ^ 2) 2 4 = q11EdgeS001G012082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G012082E2AtanDown = N3.frac (-21852562615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21852562615 : Int) * (-21852562615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477534492842495638225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E2AtanDown ^ 2) = (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) := pow_two q11EdgeS001G012082E2AtanDown
  have hBridge8 : (q11EdgeS001G012082E2AtanDown ^ 2) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082E2AtanDown ^ 2)) = N3.frac (-477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082E2AtanH2 = N3.frac (1224079652860497892299959828833631035452766414245421168466382526625276795893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5e03031626126c5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082E2AtanH3 = N3.frac (144644224071310627711786483971993960107642807568799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0511335190d68db7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-477534492842495638225 : Int) * (144644224071310627711786483971993960107642807568799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-69072606184489620253067836242299203135985257876553902378114174101741775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH3) = N3.frac (-69072606184489620253067836242299203135985257876553902378114174101741775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-69072606184489620253067836242299203135985257876553902378114174101741775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224079652860497892299959828833631035452766414245421168466382526625276795893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH3)) = N3.frac (1224079652860497892299959828833631035452766414245421168466382526625276795893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224079652860497892299959828833631035452766414245421168466382526625276795893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224079652860497892299959828833631035452766414245421168466382526625276795893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH3)) = q11EdgeS001G012082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082E2AtanDown ^ 2) 2 3 q11EdgeS001G012082E2AtanH3 q11EdgeS001G012082E2AtanH2 q11EdgeS001G012082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_40ca9ec867017762 : q11EdgeS001G012082E2AtanH1 = N3.frac (493296097246484717838001719395737139089591660157150930897162375159324619011265506641118410863587071) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E2AtanH1_exact : hsum (-q11EdgeS001G012082E2AtanDown ^ 2) 1 5 = q11EdgeS001G012082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G012082E2AtanDown = N3.frac (-21852562615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21852562615 : Int) * (-21852562615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477534492842495638225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E2AtanDown ^ 2) = (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) := pow_two q11EdgeS001G012082E2AtanDown
  have hBridge8 : (q11EdgeS001G012082E2AtanDown ^ 2) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082E2AtanDown ^ 2)) = N3.frac (-477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082E2AtanH1 = N3.frac (493296097246484717838001719395737139089591660157150930897162375159324619011265506641118410863587071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40ca9ec867017762
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082E2AtanH2 = N3.frac (1224079652860497892299959828833631035452766414245421168466382526625276795893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5e03031626126c5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-477534492842495638225 : Int) * (1224079652860497892299959828833631035452766414245421168466382526625276795893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-116908051245511195248294729429399383633084507235858960604236247608137644062460414185831218761985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH2) = N3.frac (-116908051245511195248294729429399383633084507235858960604236247608137644062460414185831218761985) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-116908051245511195248294729429399383633084507235858960604236247608137644062460414185831218761985 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493296097246484717838001719395737139089591660157150930897162375159324619011265506641118410863587071 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH2)) = N3.frac (493296097246484717838001719395737139089591660157150930897162375159324619011265506641118410863587071) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493296097246484717838001719395737139089591660157150930897162375159324619011265506641118410863587071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493296097246484717838001719395737139089591660157150930897162375159324619011265506641118410863587071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH2)) = q11EdgeS001G012082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082E2AtanDown ^ 2) 1 4 q11EdgeS001G012082E2AtanH2 q11EdgeS001G012082E2AtanH1 q11EdgeS001G012082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b3701d770e7d7a5b : q11EdgeS001G012082E2AtanH0 = N3.frac (1789263599612607870142749873901227822728064474012389691560514894366281722869566997581399389615009389820244829682319009520593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E2AtanH0_exact : hsum (-q11EdgeS001G012082E2AtanDown ^ 2) 0 6 = q11EdgeS001G012082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G012082E2AtanDown = N3.frac (-21852562615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21852562615 : Int) * (-21852562615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477534492842495638225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E2AtanDown ^ 2) = (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) := pow_two q11EdgeS001G012082E2AtanDown
  have hBridge8 : (q11EdgeS001G012082E2AtanDown ^ 2) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082E2AtanDown ^ 2)) = N3.frac (-477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082E2AtanH0 = N3.frac (1789263599612607870142749873901227822728064474012389691560514894366281722869566997581399389615009389820244829682319009520593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b3701d770e7d7a5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082E2AtanH1 = N3.frac (493296097246484717838001719395737139089591660157150930897162375159324619011265506641118410863587071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40ca9ec867017762
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-477534492842495638225 : Int) * (493296097246484717838001719395737139089591660157150930897162375159324619011265506641118410863587071 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-235565901619782488802112296859406182421640418262202831132039716387079188103950296944840208126127364836068494795003388975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH1) = N3.frac (-235565901619782488802112296859406182421640418262202831132039716387079188103950296944840208126127364836068494795003388975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-235565901619782488802112296859406182421640418262202831132039716387079188103950296944840208126127364836068494795003388975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789263599612607870142749873901227822728064474012389691560514894366281722869566997581399389615009389820244829682319009520593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH1)) = N3.frac (1789263599612607870142749873901227822728064474012389691560514894366281722869566997581399389615009389820244829682319009520593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789263599612607870142749873901227822728064474012389691560514894366281722869566997581399389615009389820244829682319009520593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789263599612607870142749873901227822728064474012389691560514894366281722869566997581399389615009389820244829682319009520593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082E2AtanDown ^ 2)) * q11EdgeS001G012082E2AtanH1)) = q11EdgeS001G012082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082E2AtanDown ^ 2) 0 5 q11EdgeS001G012082E2AtanH1 q11EdgeS001G012082E2AtanH0 q11EdgeS001G012082E2AtanH1_exact hBridge33
theorem q11EdgeS001G012082E2AtanP0_exact : (q11EdgeS001G012082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G012082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_39bf47eb25a642f3 : q11EdgeS001G012082E2AtanP1 = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E2AtanP1_exact : (q11EdgeS001G012082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G012082E2AtanP1 = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39bf47eb25a642f3
  have hBridge2 : q11EdgeS001G012082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082E2AtanDown = N3.frac (-21852562615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21852562615 : Int) * (-21852562615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477534492842495638225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E2AtanDown ^ 2) = (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) := pow_two q11EdgeS001G012082E2AtanDown
  have hBridge10 : (q11EdgeS001G012082E2AtanDown ^ 2) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (477534492842495638225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477534492842495638225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082E2AtanP0 * (q11EdgeS001G012082E2AtanDown ^ 2)) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (477534492842495638225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (477534492842495638225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082E2AtanP0 * (q11EdgeS001G012082E2AtanDown ^ 2)) = q11EdgeS001G012082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E2AtanDown ^ 2) 0 q11EdgeS001G012082E2AtanP0 q11EdgeS001G012082E2AtanP1 q11EdgeS001G012082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0c2c0a65b76f03fd : q11EdgeS001G012082E2AtanP2 = N3.frac (228039191854339517933781213828150081150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E2AtanP2_exact : (q11EdgeS001G012082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G012082E2AtanP2 = N3.frac (228039191854339517933781213828150081150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c2c0a65b76f03fd
  have hBridge2 : q11EdgeS001G012082E2AtanP1 = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39bf47eb25a642f3
  have hBridge3 : q11EdgeS001G012082E2AtanDown = N3.frac (-21852562615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21852562615 : Int) * (-21852562615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477534492842495638225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E2AtanDown ^ 2) = (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) := pow_two q11EdgeS001G012082E2AtanDown
  have hBridge10 : (q11EdgeS001G012082E2AtanDown ^ 2) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (477534492842495638225 : Int) * (477534492842495638225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (228039191854339517933781213828150081150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082E2AtanP1 * (q11EdgeS001G012082E2AtanDown ^ 2)) = N3.frac (228039191854339517933781213828150081150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (228039191854339517933781213828150081150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (228039191854339517933781213828150081150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082E2AtanP1 * (q11EdgeS001G012082E2AtanDown ^ 2)) = q11EdgeS001G012082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E2AtanDown ^ 2) 1 q11EdgeS001G012082E2AtanP1 q11EdgeS001G012082E2AtanP2 q11EdgeS001G012082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_977be7011cd17030 : q11EdgeS001G012082E2AtanP3 = N3.frac (108896579830374584173668094982028861333684982947581351732640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E2AtanP3_exact : (q11EdgeS001G012082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G012082E2AtanP3 = N3.frac (108896579830374584173668094982028861333684982947581351732640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_977be7011cd17030
  have hBridge2 : q11EdgeS001G012082E2AtanP2 = N3.frac (228039191854339517933781213828150081150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c2c0a65b76f03fd
  have hBridge3 : q11EdgeS001G012082E2AtanDown = N3.frac (-21852562615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21852562615 : Int) * (-21852562615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477534492842495638225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E2AtanDown ^ 2) = (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) := pow_two q11EdgeS001G012082E2AtanDown
  have hBridge10 : (q11EdgeS001G012082E2AtanDown ^ 2) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (228039191854339517933781213828150081150625 : Int) * (477534492842495638225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (108896579830374584173668094982028861333684982947581351732640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082E2AtanP2 * (q11EdgeS001G012082E2AtanDown ^ 2)) = N3.frac (108896579830374584173668094982028861333684982947581351732640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108896579830374584173668094982028861333684982947581351732640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (108896579830374584173668094982028861333684982947581351732640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082E2AtanP2 * (q11EdgeS001G012082E2AtanDown ^ 2)) = q11EdgeS001G012082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E2AtanDown ^ 2) 2 q11EdgeS001G012082E2AtanP2 q11EdgeS001G012082E2AtanP3 q11EdgeS001G012082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8a2c1777f2d1cb21 : q11EdgeS001G012082E2AtanP4 = N3.frac (52001873021580266747794931048064387347524026254594877827840653326036772923937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E2AtanP4_exact : (q11EdgeS001G012082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G012082E2AtanP4 = N3.frac (52001873021580266747794931048064387347524026254594877827840653326036772923937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a2c1777f2d1cb21
  have hBridge2 : q11EdgeS001G012082E2AtanP3 = N3.frac (108896579830374584173668094982028861333684982947581351732640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_977be7011cd17030
  have hBridge3 : q11EdgeS001G012082E2AtanDown = N3.frac (-21852562615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21852562615 : Int) * (-21852562615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477534492842495638225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E2AtanDown ^ 2) = (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) := pow_two q11EdgeS001G012082E2AtanDown
  have hBridge10 : (q11EdgeS001G012082E2AtanDown ^ 2) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108896579830374584173668094982028861333684982947581351732640625 : Int) * (477534492842495638225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (52001873021580266747794931048064387347524026254594877827840653326036772923937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082E2AtanP3 * (q11EdgeS001G012082E2AtanDown ^ 2)) = N3.frac (52001873021580266747794931048064387347524026254594877827840653326036772923937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52001873021580266747794931048064387347524026254594877827840653326036772923937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (52001873021580266747794931048064387347524026254594877827840653326036772923937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082E2AtanP3 * (q11EdgeS001G012082E2AtanDown ^ 2)) = q11EdgeS001G012082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E2AtanDown ^ 2) 3 q11EdgeS001G012082E2AtanP3 q11EdgeS001G012082E2AtanP4 q11EdgeS001G012082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c3c649ddea7459e4 : q11EdgeS001G012082E2AtanP5 = N3.frac (24832688060220188918844420549961690340049987504528497022206517777379593629072355253533390042369619140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E2AtanP5_exact : (q11EdgeS001G012082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G012082E2AtanP5 = N3.frac (24832688060220188918844420549961690340049987504528497022206517777379593629072355253533390042369619140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3c649ddea7459e4
  have hBridge2 : q11EdgeS001G012082E2AtanP4 = N3.frac (52001873021580266747794931048064387347524026254594877827840653326036772923937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a2c1777f2d1cb21
  have hBridge3 : q11EdgeS001G012082E2AtanDown = N3.frac (-21852562615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21852562615 : Int) * (-21852562615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477534492842495638225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E2AtanDown ^ 2) = (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) := pow_two q11EdgeS001G012082E2AtanDown
  have hBridge10 : (q11EdgeS001G012082E2AtanDown ^ 2) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52001873021580266747794931048064387347524026254594877827840653326036772923937890625 : Int) * (477534492842495638225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (24832688060220188918844420549961690340049987504528497022206517777379593629072355253533390042369619140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082E2AtanP4 * (q11EdgeS001G012082E2AtanDown ^ 2)) = N3.frac (24832688060220188918844420549961690340049987504528497022206517777379593629072355253533390042369619140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24832688060220188918844420549961690340049987504528497022206517777379593629072355253533390042369619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (24832688060220188918844420549961690340049987504528497022206517777379593629072355253533390042369619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082E2AtanP4 * (q11EdgeS001G012082E2AtanDown ^ 2)) = q11EdgeS001G012082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E2AtanDown ^ 2) 4 q11EdgeS001G012082E2AtanP4 q11EdgeS001G012082E2AtanP5 q11EdgeS001G012082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c17a5d27934bb94b : q11EdgeS001G012082E2AtanP6 = N3.frac (11858465098753144699641944891572219236717357839921595026053913362333825527433732799856056472950379682645888006731035400390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E2AtanP6_exact : (q11EdgeS001G012082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G012082E2AtanP6 = N3.frac (11858465098753144699641944891572219236717357839921595026053913362333825527433732799856056472950379682645888006731035400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c17a5d27934bb94b
  have hBridge2 : q11EdgeS001G012082E2AtanP5 = N3.frac (24832688060220188918844420549961690340049987504528497022206517777379593629072355253533390042369619140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3c649ddea7459e4
  have hBridge3 : q11EdgeS001G012082E2AtanDown = N3.frac (-21852562615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21852562615 : Int) * (-21852562615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477534492842495638225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E2AtanDown ^ 2) = (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanDown) := pow_two q11EdgeS001G012082E2AtanDown
  have hBridge10 : (q11EdgeS001G012082E2AtanDown ^ 2) = N3.frac (477534492842495638225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24832688060220188918844420549961690340049987504528497022206517777379593629072355253533390042369619140625 : Int) * (477534492842495638225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11858465098753144699641944891572219236717357839921595026053913362333825527433732799856056472950379682645888006731035400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082E2AtanP5 * (q11EdgeS001G012082E2AtanDown ^ 2)) = N3.frac (11858465098753144699641944891572219236717357839921595026053913362333825527433732799856056472950379682645888006731035400390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11858465098753144699641944891572219236717357839921595026053913362333825527433732799856056472950379682645888006731035400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11858465098753144699641944891572219236717357839921595026053913362333825527433732799856056472950379682645888006731035400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082E2AtanP5 * (q11EdgeS001G012082E2AtanDown ^ 2)) = q11EdgeS001G012082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E2AtanDown ^ 2) 5 q11EdgeS001G012082E2AtanP5 q11EdgeS001G012082E2AtanP6 q11EdgeS001G012082E2AtanP5_exact hBridge19
def q11EdgeS001G012082E2AtanSeries : QI := ⟨((-47268993315251617332517816575733267107626329077971882495081653853488350892857241730815534064709114141501930924972667449070674707593765896693697896141258831695 : Rat) / (693 * 2 ^ 520)), ((-47268993313088245587121205877723637364254569887873541107519635402328617623408508595998895524169524071299466468992130141421769323173100192265225470471363020977 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS001G012082E2AtanShifted : QI := ⟨((255322498818932904559692436243738383846887240499183337085158919277057968577136337544479603877975845912640664458972163807426376151223836818511969711936922538460252774342319973 : Rat) / (330448150634765625 * 2 ^ 520)), ((255322498819964480597172750248865404814301245990374126730892627236308916490382061417633395289678080998282238501749666494045262969258467564899545797673053941849284089957851291 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS001G012082E2AtanPositive : QI := ⟨((1526321576446227590939209451894626784180270508927466377722013705584661633831518065706105523764159407577615978882700571537510830527644001312569975123758864838418786658668765029 : Rat) / (330448150634765625 * 2 ^ 520)), ((1526321576447259166982360915127933870937482365568410982898962745888682191492543591874485866978132741329592818360432703176393628525929629881981020106460742685272709648332890267 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS001G012082E2AtanValue : QI := ⟨((739800811751 : Rat) / 549755813888), ((92475101469 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_3cbec05f5572eda8 : q11EdgeS001G012082E2AtanSeries.lo = N3.frac (-47268993315251617332517816575733267107626329077971882495081653853488350892857241730815534064709114141501930924972667449070674707593765896693697896141258831695) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fe6cc7a8c1811f9 : q11EdgeS001G012082E2AtanSeries.hi = N3.frac (-47268993313088245587121205877723637364254569887873541107519635402328617623408508595998895524169524071299466468992130141421769323173100192265225470471363020977) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E2AtanSeries_exact : atser q11EdgeS001G012082E2AtanRatio = q11EdgeS001G012082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082E2AtanRatio q11EdgeS001G012082E2AtanDown q11EdgeS001G012082E2AtanUp q11EdgeS001G012082E2AtanH0 q11EdgeS001G012082E2AtanP6 q11EdgeS001G012082E2AtanSeries
    q11EdgeS001G012082E2AtanDown_exact q11EdgeS001G012082E2AtanUp_exact q11EdgeS001G012082E2AtanH0_exact q11EdgeS001G012082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082E2AtanDown = N3.frac (-21852562615) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G012082E2AtanUp = N3.frac (-10926281307) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G012082E2AtanH0 = N3.frac (1789263599612607870142749873901227822728064474012389691560514894366281722869566997581399389615009389820244829682319009520593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b3701d770e7d7a5b
  have hBridge7 : q11EdgeS001G012082E2AtanP6 = N3.frac (11858465098753144699641944891572219236717357839921595026053913362333825527433732799856056472950379682645888006731035400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c17a5d27934bb94b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-21852562615 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21852562614 rfl
  have hBridge11 : q11EdgeS001G012082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-21852562615 : Int) * (1789263599612607870142749873901227822728064474012389691560514894366281722869566997581399389615009389820244829682319009520593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-39099994845274803225736230607709935321545149036112786020606688790779282093737290292585083720884773434859843735262886713953539664430695 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanH0) = N3.frac (-39099994845274803225736230607709935321545149036112786020606688790779282093737290292585083720884773434859843735262886713953539664430695) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G012082E2AtanDown) = N3.frac (21852562615) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21852562615) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21852562615 : Int) * (11858465098753144699641944891572219236717357839921595026053913362333825527433732799856056472950379682645888006731035400390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (259137851088295252977080968823461306664873569254247801997515698116185104870731046272033737062124225803043096539367492550817728271484375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G012082E2AtanDown) * q11EdgeS001G012082E2AtanP6) = N3.frac (259137851088295252977080968823461306664873569254247801997515698116185104870731046272033737062124225803043096539367492550817728271484375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (259137851088295252977080968823461306664873569254247801997515698116185104870731046272033737062124225803043096539367492550817728271484375 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19933680852945788690544689909497023589605659173403677076731976778168084990056234328617979774009555831003315118412884042370594482421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G012082E2AtanDown) * q11EdgeS001G012082E2AtanP6) / (13 : Rat)) = N3.frac (19933680852945788690544689909497023589605659173403677076731976778168084990056234328617979774009555831003315118412884042370594482421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt33 : ((-39099994845274803225736230607709935321545149036112786020606688790779282093737290292585083720884773434859843735262886713953539664430695 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (19933680852945788690544689909497023589605659173403677076731976778168084990056234328617979774009555831003315118412884042370594482421875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-47268993315251617332517816575733267107626329077971882495081653853488350892857241730815534064709114141501930924972667449070674707593765896693697896141258831695 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanH0) - (((-q11EdgeS001G012082E2AtanDown) * q11EdgeS001G012082E2AtanP6) / (13 : Rat))) = N3.frac (-47268993315251617332517816575733267107626329077971882495081653853488350892857241730815534064709114141501930924972667449070674707593765896693697896141258831695) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt38 : ((-39099994845274803225736230607709935321545149036112786020606688790779282093737290292585083720884773434859843735262886713953539664430695 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (19933680852945788690544689909497023589605659173403677076731976778168084990056234328617979774009555831003315118412884042370594482421875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-47268993315251617332490188494071084244501234137757319620386460409874013396428891211000993098912896200722466405005890204688904112839645639410972252188622112945 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanH0) + (((-q11EdgeS001G012082E2AtanDown) * q11EdgeS001G012082E2AtanP6) / (13 : Rat))) = N3.frac (-47268993315251617332490188494071084244501234137757319620386460409874013396428891211000993098912896200722466405005890204688904112839645639410972252188622112945) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-10926281307 : Int) * 1099511627776 - (-21852562615 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS001G012082E2AtanUp - q11EdgeS001G012082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt48 : ((-47268993315251617332490188494071084244501234137757319620386460409874013396428891211000993098912896200722466405005890204688904112839645639410972252188622112945 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-47268993313088245587121205877723637364254569887873541107519635402328617623408508595998895524169524071299466468992130141421769323173100192265225470471363020977 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanH0) + (((-q11EdgeS001G012082E2AtanDown) * q11EdgeS001G012082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G012082E2AtanUp - q11EdgeS001G012082E2AtanDown)) = N3.frac (-47268993313088245587121205877723637364254569887873541107519635402328617623408508595998895524169524071299466468992130141421769323173100192265225470471363020977) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G012082E2AtanSeries.lo = N3.frac (-47268993315251617332517816575733267107626329077971882495081653853488350892857241730815534064709114141501930924972667449070674707593765896693697896141258831695) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cbec05f5572eda8
  have hBridge53 : q11EdgeS001G012082E2AtanSeries.hi = N3.frac (-47268993313088245587121205877723637364254569887873541107519635402328617623408508595998895524169524071299466468992130141421769323173100192265225470471363020977) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fe6cc7a8c1811f9
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt56 : (-47268993315251617332517816575733267107626329077971882495081653853488350892857241730815534064709114141501930924972667449070674707593765896693697896141258831695 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (-47268993315251617332517816575733267107626329077971882495081653853488350892857241730815534064709114141501930924972667449070674707593765896693697896141258831695 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanH0) - (((-q11EdgeS001G012082E2AtanDown) * q11EdgeS001G012082E2AtanP6) / (13 : Rat))) = q11EdgeS001G012082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt60 : (-47268993313088245587121205877723637364254569887873541107519635402328617623408508595998895524169524071299466468992130141421769323173100192265225470471363020977 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (-47268993313088245587121205877723637364254569887873541107519635402328617623408508595998895524169524071299466468992130141421769323173100192265225470471363020977 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G012082E2AtanDown * q11EdgeS001G012082E2AtanH0) + (((-q11EdgeS001G012082E2AtanDown) * q11EdgeS001G012082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G012082E2AtanUp - q11EdgeS001G012082E2AtanDown)) = q11EdgeS001G012082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2a2dc8911fd4c99c : q11EdgeS001G012082E2AtanShifted.lo = N3.frac (255322498818932904559692436243738383846887240499183337085158919277057968577136337544479603877975845912640664458972163807426376151223836818511969711936922538460252774342319973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31417614e73a1887 : q11EdgeS001G012082E2AtanShifted.hi = N3.frac (255322498819964480597172750248865404814301245990374126730892627236308916490382061417633395289678080998282238501749666494045262969258467564899545797673053941849284089957851291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E2AtanShifted_exact : atanS q11EdgeS001G012082E2AtanReduced = q11EdgeS001G012082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082E2AtanReduced q11EdgeS001G012082E2AtanRatio q11EdgeS001G012082E2AtanIndex q11EdgeS001G012082E2AtanSeries q11EdgeS001G012082E2AtanShifted
    q11EdgeS001G012082E2AtanIndex_exact q11EdgeS001G012082E2AtanRatio_exact q11EdgeS001G012082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G012082E2AtanSeries.lo = N3.frac (-47268993315251617332517816575733267107626329077971882495081653853488350892857241730815534064709114141501930924972667449070674707593765896693697896141258831695) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cbec05f5572eda8
  have hBridge9 : q11EdgeS001G012082E2AtanSeries.hi = N3.frac (-47268993313088245587121205877723637364254569887873541107519635402328617623408508595998895524169524071299466468992130141421769323173100192265225470471363020977) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fe6cc7a8c1811f9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (-47268993315251617332517816575733267107626329077971882495081653853488350892857241730815534064709114141501930924972667449070674707593765896693697896141258831695 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (255322498818932904559692436243738383846887240499183337085158919277057968577136337544479603877975845912640664458972163807426376151223836818511969711936922538460252774342319973 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G012082E2AtanSeries.lo) = N3.frac (255322498818932904559692436243738383846887240499183337085158919277057968577136337544479603877975845912640664458972163807426376151223836818511969711936922538460252774342319973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (-47268993313088245587121205877723637364254569887873541107519635402328617623408508595998895524169524071299466468992130141421769323173100192265225470471363020977 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (255322498819964480597172750248865404814301245990374126730892627236308916490382061417633395289678080998282238501749666494045262969258467564899545797673053941849284089957851291 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G012082E2AtanSeries.hi) = N3.frac (255322498819964480597172750248865404814301245990374126730892627236308916490382061417633395289678080998282238501749666494045262969258467564899545797673053941849284089957851291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G012082E2AtanShifted.lo = N3.frac (255322498818932904559692436243738383846887240499183337085158919277057968577136337544479603877975845912640664458972163807426376151223836818511969711936922538460252774342319973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a2dc8911fd4c99c
  have hBridge21 : q11EdgeS001G012082E2AtanShifted.hi = N3.frac (255322498819964480597172750248865404814301245990374126730892627236308916490382061417633395289678080998282238501749666494045262969258467564899545797673053941849284089957851291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31417614e73a1887
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (255322498818932904559692436243738383846887240499183337085158919277057968577136337544479603877975845912640664458972163807426376151223836818511969711936922538460252774342319973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (255322498818932904559692436243738383846887240499183337085158919277057968577136337544479603877975845912640664458972163807426376151223836818511969711936922538460252774342319973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G012082E2AtanSeries.lo) = q11EdgeS001G012082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (255322498819964480597172750248865404814301245990374126730892627236308916490382061417633395289678080998282238501749666494045262969258467564899545797673053941849284089957851291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (255322498819964480597172750248865404814301245990374126730892627236308916490382061417633395289678080998282238501749666494045262969258467564899545797673053941849284089957851291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G012082E2AtanSeries.hi) = q11EdgeS001G012082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G012082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0ab58a68e6008fbf : q11EdgeS001G012082E2AtanPositive.lo = N3.frac (1526321576446227590939209451894626784180270508927466377722013705584661633831518065706105523764159407577615978882700571537510830527644001312569975123758864838418786658668765029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4133584fb67d6a01 : q11EdgeS001G012082E2AtanPositive.hi = N3.frac (1526321576447259166982360915127933870937482365568410982898962745888682191492543591874485866978132741329592818360432703176393628525929629881981020106460742685272709648332890267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E2AtanPositive_exact : atanP q11EdgeS001G012082E2AtanMagnitude = q11EdgeS001G012082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082E2AtanMagnitude q11EdgeS001G012082E2AtanReduced q11EdgeS001G012082E2AtanShifted q11EdgeS001G012082E2AtanPositive
    q11EdgeS001G012082E2AtanReduced_exact q11EdgeS001G012082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082E2AtanMagnitude = N3.frac (2014549135593930717721) (461306450850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt7 : (1 : Int) * 461306450850000000000 < (2014549135593930717721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1553242684743930717720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082E2AtanShifted.lo = N3.frac (255322498818932904559692436243738383846887240499183337085158919277057968577136337544479603877975845912640664458972163807426376151223836818511969711936922538460252774342319973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a2dc8911fd4c99c
  have hBridge24 : q11EdgeS001G012082E2AtanShifted.hi = N3.frac (255322498819964480597172750248865404814301245990374126730892627236308916490382061417633395289678080998282238501749666494045262969258467564899545797673053941849284089957851291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31417614e73a1887
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (255322498819964480597172750248865404814301245990374126730892627236308916490382061417633395289678080998282238501749666494045262969258467564899545797673053941849284089957851291 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1526321576446227590939209451894626784180270508927466377722013705584661633831518065706105523764159407577615978882700571537510830527644001312569975123758864838418786658668765029 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082E2AtanShifted.hi) = N3.frac (1526321576446227590939209451894626784180270508927466377722013705584661633831518065706105523764159407577615978882700571537510830527644001312569975123758864838418786658668765029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (255322498818932904559692436243738383846887240499183337085158919277057968577136337544479603877975845912640664458972163807426376151223836818511969711936922538460252774342319973 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1526321576447259166982360915127933870937482365568410982898962745888682191492543591874485866978132741329592818360432703176393628525929629881981020106460742685272709648332890267 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082E2AtanShifted.lo) = N3.frac (1526321576447259166982360915127933870937482365568410982898962745888682191492543591874485866978132741329592818360432703176393628525929629881981020106460742685272709648332890267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082E2AtanPositive.lo = N3.frac (1526321576446227590939209451894626784180270508927466377722013705584661633831518065706105523764159407577615978882700571537510830527644001312569975123758864838418786658668765029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ab58a68e6008fbf
  have hBridge46 : q11EdgeS001G012082E2AtanPositive.hi = N3.frac (1526321576447259166982360915127933870937482365568410982898962745888682191492543591874485866978132741329592818360432703176393628525929629881981020106460742685272709648332890267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4133584fb67d6a01
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1526321576446227590939209451894626784180270508927466377722013705584661633831518065706105523764159407577615978882700571537510830527644001312569975123758864838418786658668765029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1526321576446227590939209451894626784180270508927466377722013705584661633831518065706105523764159407577615978882700571537510830527644001312569975123758864838418786658668765029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082E2AtanShifted.hi) = q11EdgeS001G012082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1526321576447259166982360915127933870937482365568410982898962745888682191492543591874485866978132741329592818360432703176393628525929629881981020106460742685272709648332890267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1526321576447259166982360915127933870937482365568410982898962745888682191492543591874485866978132741329592818360432703176393628525929629881981020106460742685272709648332890267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082E2AtanShifted.lo) = q11EdgeS001G012082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082E2AtanValue_exact : atanI q11EdgeS001G012082E2AtanArgument = q11EdgeS001G012082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082E2AtanArgument q11EdgeS001G012082E2AtanMagnitude q11EdgeS001G012082E2AtanPositive q11EdgeS001G012082E2AtanValue
    q11EdgeS001G012082E2AtanMagnitude_exact q11EdgeS001G012082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082E2AtanArgument = N3.frac (2014549135593930717721) (461306450850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt7 : (0 : Int) * 461306450850000000000 ≤ (2014549135593930717721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2014549135593930717721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082E2AtanPositive.lo = N3.frac (1526321576446227590939209451894626784180270508927466377722013705584661633831518065706105523764159407577615978882700571537510830527644001312569975123758864838418786658668765029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ab58a68e6008fbf
  have hBridge10 : q11EdgeS001G012082E2AtanPositive.hi = N3.frac (1526321576447259166982360915127933870937482365568410982898962745888682191492543591874485866978132741329592818360432703176393628525929629881981020106460742685272709648332890267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4133584fb67d6a01
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1479601623502 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1526321576446227590939209451894626784180270508927466377722013705584661633831518065706105523764159407577615978882700571537510830527644001312569975123758864838418786658668765029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 554201572519167201929305181011813799725100691449709051614544484743764669093861216561325458069125870004679417815617477015608962638458106055503475734549773051765938243453845504 rfl
  have hInt13 : (1526321576446227590939209451894626784180270508927466377722013705584661633831518065706105523764159407577615978882700571537510830527644001312569975123758864838418786658668765029 : Int) * 1099511627776 < ((1479601623502 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 580028273116845956030265048938949306517965777504212897941415974301545691360358516705727628921799920448102818234582087589084816754691182637474859075169010948234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS001G012082E2AtanPositive.lo) = N3.frac (1479601623502) 1099511627776 := root129_rdn_cert (1479601623502 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1479601623504 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1526321576447259166982360915127933870937482365568410982898962745888682191492543591874485866978132741329592818360432703176393628525929629881981020106460742685272709648332890267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 554201581263344600539425971159512496054192630848662920133257296939897819522396911971648033371576311565010944931753753591341108985777087926224614851101895908716702187957256191 rfl
  have hInt17 : (1526321576447259166982360915127933870937482365568410982898962745888682191492543591874485866978132741329592818360432703176393628525929629881981020106460742685272709648332890267 : Int) * 1099511627776 ≤ (1479601623504 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 580028264372668557420144258791250610188873838105259029422703162105412540931822821295405053619349478887771291118445811013352670407372200766753719958616888091283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS001G012082E2AtanPositive.hi) = N3.frac (1479601623504) 1099511627776 := root129_rup_cert (1479601623504 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082E2AtanValue.lo = N3.frac (739800811751) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G012082E2AtanValue.hi = N3.frac (92475101469) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1479601623502 : Int) * 549755813888 = (739800811751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082E2AtanPositive.lo) = q11EdgeS001G012082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1479601623504 : Int) * 68719476736 = (92475101469 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082E2AtanPositive.hi) = q11EdgeS001G012082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082E2 : EV := ⟨⟨((-697469704475 : Rat) / 1099511627776), ((-697469704097 : Rat) / 1099511627776)⟩, ⟨((-1946379638645 : Rat) / 2199023255552), ((-1946379636771 : Rat) / 2199023255552)⟩, ⟨((739800811751 : Rat) / 549755813888), ((92475101469 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G012082E2AtU_exact : edge q11EdgeS001G012082E2U q11EdgeS001G012082Y = q11EdgeS001G012082E2 := by
  refine q11Edge082_exact q11EdgeS001G012082E2U q11EdgeS001G012082Y q11EdgeS001G012082E2LogArgument q11EdgeS001G012082E2AtanArgument q11EdgeS001G012082E2LogValue q11EdgeS001G012082E2AtanValue q11EdgeS001G012082E2
    q11EdgeS001G012082E2LogArgument_exact q11EdgeS001G012082E2AtanArgument_exact q11EdgeS001G012082E2LogValue_exact q11EdgeS001G012082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082E2U = N3.frac (2014549135593930717721) (5008115926149227645000) := rfl
  have hBridge5 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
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
  have hInt17 : 0 < (5008115926149227645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5008115926149227644999 rfl
  have hInt18 : (0 : Int) * 5008115926149227645000 ≤ (2014549135593930717721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2014549135593930717721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082E2LogValue.lo = N3.frac (-1946379638645) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G012082E2LogValue.hi = N3.frac (-1946379636771) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1946379638645 : Int) * (2199023255552 : Int) = (-1946379638645 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E2LogValue.lo) = N3.frac (-1946379638645) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1946379636771 : Int) * (2199023255552 : Int) = (-1946379636771 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E2LogValue.hi) = N3.frac (-1946379636771) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082E2AtanValue.lo = N3.frac (739800811751) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G012082E2AtanValue.hi = N3.frac (92475101469) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1946379638645 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4145402894197 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4145402894197) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2014549135593930717721 : Int) * (-4145402894197 : Int) * (11012963388102494182878258135040000 : Int) = (-8351117817193144985788134835965037 : Int) * 5008115926149227645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E2LogValue.lo) - (1 : Rat))) = N3.frac (-8351117817193144985788134835965037) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (739800811751 : Int) * (4301938823477536790186819584 : Int) = (533242010632504349903671875 : Int) * 1001623185229845529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082E2AtanValue.lo) = N3.frac (533242010632504349903671875) (4301938823477536790186819584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8351117817193144985788134835965037 : Int) * 4301938823477536790186819584 + (533242010632504349903671875 : Int) * 11012963388102494182878258135040000) * (11012963388102494182878258135040000 : Int) = (-6986018269973933850034734835965037 : Int) * 11012963388102494182878258135040000 * 4301938823477536790186819584 := rfl
  have hBridge57 : ((q11EdgeS001G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082E2AtanValue.lo)) = N3.frac (-6986018269973933850034734835965037) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1946379636771 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4145402892323 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4145402892323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2014549135593930717721 : Int) * (-4145402892323 : Int) * (11012963388102494182878258135040000 : Int) = (-8351117813417879905685108670955883 : Int) * 5008115926149227645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E2LogValue.hi) - (1 : Rat))) = N3.frac (-8351117813417879905685108670955883) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537742352934692098773352448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (92475101469 : Int) * (537742352934692098773352448 : Int) = (66655251329153142654140625 : Int) * 1001623185229845529 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082E2AtanValue.hi) = N3.frac (66655251329153142654140625) (537742352934692098773352448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537742352934692098773352448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (847151029854038014067558318080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8351117813417879905685108670955883 : Int) * 537742352934692098773352448 + (66655251329153142654140625 : Int) * 11012963388102494182878258135040000) * (847151029854038014067558318080000 : Int) = (-537386020476678734163716051611991 : Int) * 11012963388102494182878258135040000 * 537742352934692098773352448 := rfl
  have hBridge77 : ((q11EdgeS001G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082E2AtanValue.hi)) = N3.frac (-537386020476678734163716051611991) (847151029854038014067558318080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11012963388102494182878258135040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-697469704475 : Int) * 11012963388102494182878258135040000 ≤ (-6986018269973933850034734835965037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1925916200667332716663262609932288 rfl
  have hInt80 : (-6986018269973933850034734835965037 : Int) * 1099511627776 < ((-697469704475 : Int)+1) * 11012963388102494182878258135040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9087047187435161466214995525107711 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082E2AtanValue.lo))) = N3.frac (-697469704475) 1099511627776 := root129_rdn_cert (-697469704475 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (847151029854038014067558318080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-697469704097 : Int)-1) * 847151029854038014067558318080000 < (-537386020476678734163716051611991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231955355592843507656310321577983 rfl
  have hInt84 : (-537386020476678734163716051611991 : Int) * 1099511627776 ≤ (-697469704097 : Int) * 847151029854038014067558318080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 615195674261194506411247996502016 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082E2AtanValue.hi))) = N3.frac (-697469704097) 1099511627776 := root129_rup_cert (-697469704097 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082E2.g.lo = N3.frac (-697469704475) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-697469704475 : Int) * 1099511627776 = (-697469704475 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082E2AtanValue.lo))) = q11EdgeS001G012082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082E2.g.hi = N3.frac (-697469704097) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-697469704097 : Int) * 1099511627776 = (-697469704097 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082E2AtanValue.hi))) = q11EdgeS001G012082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082E2.l.lo = N3.frac (-1946379638645) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1946379638645 : Int) * 2199023255552 = (-1946379638645 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E2LogValue.lo) = q11EdgeS001G012082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082E2.l.hi = N3.frac (-1946379636771) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1946379636771 : Int) * 2199023255552 = (-1946379636771 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E2LogValue.hi) = q11EdgeS001G012082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082E2.a.lo = N3.frac (739800811751) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (739800811751 : Int) * 549755813888 = (739800811751 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G012082E2AtanValue.lo = q11EdgeS001G012082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082E2.a.hi = N3.frac (92475101469) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (92475101469 : Int) * 68719476736 = (92475101469 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G012082E2AtanValue.hi = q11EdgeS001G012082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082E2_exact : edge (q11EdgeS001G012082X - 2) q11EdgeS001G012082Y = q11EdgeS001G012082E2 := by
  rw [q11EdgeS001G012082E2U_exact]
  exact q11EdgeS001G012082E2AtU_exact

end Li2Lean.P0.Q11Data
end
