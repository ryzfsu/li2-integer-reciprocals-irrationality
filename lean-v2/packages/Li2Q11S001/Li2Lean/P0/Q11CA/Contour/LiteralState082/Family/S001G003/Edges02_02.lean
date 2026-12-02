/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G003.Coordinates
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
def q11EdgeS001G003082P02U : Rat := ((595523651438055001061 : Rat) / 312848121442548445000)
def q11EdgeS001G003082P02LogArgument : Rat := ((355218914314885372215859621376552711125721 : Rat) / 97873947090131540135292816171918025000000)
def q11EdgeS001G003082P02AtanArgument : Rat := ((595523651438055001061 : Rat) / 23885034912500000000)
theorem q11EdgeS001G003082P02U_exact : q11EdgeS001G003082X - pinnedEdge 2 = q11EdgeS001G003082P02U := by
  have hBridge1 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751947712159329223561 : Int) * 32 - (16 : Int) * 312848121442548445000) * (312848121442548445000 : Int) = (595523651438055001061 : Int) * 312848121442548445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G003082X - pinnedEdge 2) = N3.frac (595523651438055001061) (312848121442548445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G003082P02U = N3.frac (595523651438055001061) (312848121442548445000) := rfl
  have hInt9 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (595523651438055001061 : Int) * 312848121442548445000 = (595523651438055001061 : Int) * 312848121442548445000 := rfl
  have hBridge12 : (q11EdgeS001G003082X - pinnedEdge 2) = q11EdgeS001G003082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G003082P02LogArgument_exact : q11EdgeS001G003082P02U ^ 2 + q11EdgeS001G003082Y ^ 2 = q11EdgeS001G003082P02LogArgument := by
  have hBridge1 : q11EdgeS001G003082P02U = N3.frac (595523651438055001061) (312848121442548445000) := rfl
  have hInt2 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595523651438055001061 : Int) * (595523651438055001061 : Int) * (97873947090131540135292816171918025000000 : Int) = (354648419422114028333203371376552711125721 : Int) * 312848121442548445000 * 312848121442548445000 := rfl
  have hBridge6 : (q11EdgeS001G003082P02U * q11EdgeS001G003082P02U) = N3.frac (354648419422114028333203371376552711125721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P02U ^ 2) = (q11EdgeS001G003082P02U * q11EdgeS001G003082P02U) := pow_two q11EdgeS001G003082P02U
  have hBridge8 : (q11EdgeS001G003082P02U ^ 2) = N3.frac (354648419422114028333203371376552711125721) (97873947090131540135292816171918025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt10 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4777006982500000 : Int) * (4777006982500000 : Int) * (3914957883605261605411712646876721 : Int) = (22819795710853755306250000000000 : Int) * 62569624288509689 * 62569624288509689 := rfl
  have hBridge14 : (q11EdgeS001G003082Y * q11EdgeS001G003082Y) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G003082Y ^ 2) = (q11EdgeS001G003082Y * q11EdgeS001G003082Y) := pow_two q11EdgeS001G003082Y
  have hBridge16 : (q11EdgeS001G003082Y ^ 2) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := hBridge15.trans hBridge14
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((354648419422114028333203371376552711125721 : Int) * 3914957883605261605411712646876721 + (22819795710853755306250000000000 : Int) * 97873947090131540135292816171918025000000) * (97873947090131540135292816171918025000000 : Int) = (355218914314885372215859621376552711125721 : Int) * 97873947090131540135292816171918025000000 * 3914957883605261605411712646876721 := rfl
  have hBridge21 : ((q11EdgeS001G003082P02U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = N3.frac (355218914314885372215859621376552711125721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G003082P02LogArgument = N3.frac (355218914314885372215859621376552711125721) (97873947090131540135292816171918025000000) := rfl
  have hInt23 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355218914314885372215859621376552711125721 : Int) * 97873947090131540135292816171918025000000 = (355218914314885372215859621376552711125721 : Int) * 97873947090131540135292816171918025000000 := rfl
  have hBridge26 : ((q11EdgeS001G003082P02U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = q11EdgeS001G003082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G003082P02AtanArgument_exact : q11EdgeS001G003082P02U / q11EdgeS001G003082Y = q11EdgeS001G003082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G003082P02U = N3.frac (595523651438055001061) (312848121442548445000) := rfl
  have hBridge2 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777006982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (595523651438055001061 : Int) * 62569624288509689 * (23885034912500000000 : Int) = (595523651438055001061 : Int) * 312848121442548445000 * (4777006982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G003082P02U / q11EdgeS001G003082Y) = N3.frac (595523651438055001061) (23885034912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G003082P02AtanArgument = N3.frac (595523651438055001061) (23885034912500000000) := rfl
  have hInt10 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (595523651438055001061 : Int) * 23885034912500000000 = (595523651438055001061 : Int) * 23885034912500000000 := rfl
  have hBridge13 : (q11EdgeS001G003082P02U / q11EdgeS001G003082Y) = q11EdgeS001G003082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G003082P02LogK : Int := 2
def q11EdgeS001G003082P02LogDown : Rat := ((997628424895 : Rat) / 1099511627776)
def q11EdgeS001G003082P02LogUp : Rat := ((15587944139 : Rat) / 17179869184)
def q11EdgeS001G003082P02LogY : Rat := ((-101883202881 : Rat) / 2097140052671)
theorem q11EdgeS001G003082P02LogK_exact : logRed q11EdgeS001G003082P02LogArgument = q11EdgeS001G003082P02LogK := by
  have hBridge1 : q11EdgeS001G003082P02LogArgument = N3.frac (355218914314885372215859621376552711125721) (97873947090131540135292816171918025000000) := rfl
  have hInt2 : (97873947090131540135292816171918025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12720508490712290758718721074276835504681 : Int) * 355218914314885372215859621376552711125721 + (-46167191065084777118683299982999530527627 : Int) * 97873947090131540135292816171918025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G003082P02LogArgument.num = (355218914314885372215859621376552711125721 : Int) ∧ q11EdgeS001G003082P02LogArgument.den = (97873947090131540135292816171918025000000 : Nat) := N3.canonical hInt2 (12720508490712290758718721074276835504681) (-46167191065084777118683299982999530527627) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 355218914314885372215859621376552711125721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (355218914314885372215859621376552711125721 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 355218914314885372215859621376552711125721 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97873947090131540135292816171918025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97873947090131540135292816171918025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97873947090131540135292816171918025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391495788360526160541171264687672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (355218914314885372215859621376552711125721 : Int) * 1 * (391495788360526160541171264687672100000000 : Int) = (355218914314885372215859621376552711125721 : Int) * 97873947090131540135292816171918025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G003082P02LogArgument / pow2z (2 : Int)) = N3.frac (355218914314885372215859621376552711125721) (391495788360526160541171264687672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (391495788360526160541171264687672100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391495788360526160541171264687672099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (355218914314885372215859621376552711125721 : Int) * 3 ≤ (4 : Int) * 391495788360526160541171264687672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 500326410497448525517106194621030266622837 rfl
  have hBridge42 : (q11EdgeS001G003082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (391495788360526160541171264687672100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391495788360526160541171264687672099999999 rfl
  have hInt45 : (2 : Int) * 391495788360526160541171264687672100000000 ≤ (355218914314885372215859621376552711125721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282665166223603795565236334754313933377163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G003082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G003082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G003082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 355218914314885372215859621376552711125721 : Int) - (Nat.log2 97873947090131540135292816171918025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G003082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G003082P02LogDown_exact : rdn (q11EdgeS001G003082P02LogArgument / pow2z q11EdgeS001G003082P02LogK) = q11EdgeS001G003082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G003082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P02LogArgument = N3.frac (355218914314885372215859621376552711125721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391495788360526160541171264687672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355218914314885372215859621376552711125721 : Int) * 1 * (391495788360526160541171264687672100000000 : Int) = (355218914314885372215859621376552711125721 : Int) * 97873947090131540135292816171918025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P02LogArgument / pow2z q11EdgeS001G003082P02LogK) = N3.frac (355218914314885372215859621376552711125721) (391495788360526160541171264687672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391495788360526160541171264687672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997628424895 : Int) * 391495788360526160541171264687672100000000 ≤ (355218914314885372215859621376552711125721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45095497780866754047066002070472591626496 rfl
  have hInt18 : (355218914314885372215859621376552711125721 : Int) * 1099511627776 < ((997628424895 : Int)+1) * 391495788360526160541171264687672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346400290579659406494105262617199508373503 rfl
  have hBridge19 : (rdn (q11EdgeS001G003082P02LogArgument / pow2z q11EdgeS001G003082P02LogK)) = N3.frac (997628424895) 1099511627776 := root129_rdn_cert (997628424895 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P02LogDown = N3.frac (997628424895) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997628424895 : Int) * 1099511627776 = (997628424895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G003082P02LogArgument / pow2z q11EdgeS001G003082P02LogK)) = q11EdgeS001G003082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P02LogUp_exact : rup (q11EdgeS001G003082P02LogArgument / pow2z q11EdgeS001G003082P02LogK) = q11EdgeS001G003082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G003082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P02LogArgument = N3.frac (355218914314885372215859621376552711125721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391495788360526160541171264687672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355218914314885372215859621376552711125721 : Int) * 1 * (391495788360526160541171264687672100000000 : Int) = (355218914314885372215859621376552711125721 : Int) * 97873947090131540135292816171918025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P02LogArgument / pow2z q11EdgeS001G003082P02LogK) = N3.frac (355218914314885372215859621376552711125721) (391495788360526160541171264687672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391495788360526160541171264687672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997628424896 : Int)-1) * 391495788360526160541171264687672100000000 < (355218914314885372215859621376552711125721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45095497780866754047066002070472591626495 rfl
  have hInt18 : (355218914314885372215859621376552711125721 : Int) * 1099511627776 ≤ (997628424896 : Int) * 391495788360526160541171264687672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346400290579659406494105262617199508373504 rfl
  have hBridge19 : (rup (q11EdgeS001G003082P02LogArgument / pow2z q11EdgeS001G003082P02LogK)) = N3.frac (997628424896) 1099511627776 := root129_rup_cert (997628424896 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P02LogUp = N3.frac (15587944139) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997628424896 : Int) * 17179869184 = (15587944139 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G003082P02LogArgument / pow2z q11EdgeS001G003082P02LogK)) = q11EdgeS001G003082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P02LogY_exact : logCoordinate q11EdgeS001G003082P02LogDown = q11EdgeS001G003082P02LogY := by
  have hBridge1 : q11EdgeS001G003082P02LogDown = N3.frac (997628424895) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((997628424895 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-101883202881 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082P02LogDown - (1 : Rat)) = N3.frac (-101883202881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((997628424895 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2097140052671 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G003082P02LogDown + (1 : Rat)) = N3.frac (2097140052671) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-101883202881 : Int) * 1099511627776 * (2097140052671 : Int) = (-101883202881 : Int) * 1099511627776 * (2097140052671 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G003082P02LogDown - (1 : Rat)) / (q11EdgeS001G003082P02LogDown + (1 : Rat))) = N3.frac (-101883202881) (2097140052671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G003082P02LogDown = ((q11EdgeS001G003082P02LogDown - (1 : Rat)) / (q11EdgeS001G003082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G003082P02LogDown = N3.frac (-101883202881) (2097140052671) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G003082P02LogY = N3.frac (-101883202881) (2097140052671) := rfl
  have hInt23 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-101883202881 : Int) * 2097140052671 = (-101883202881 : Int) * 2097140052671 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G003082P02LogDown = q11EdgeS001G003082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G003082P02LogH0 : Rat := ((633982255355269201855421307003272580532755545753042236946423349682157897759956922579352052025727551929147690491923180133287692 : Rat) / 633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385)
def q11EdgeS001G003082P02LogH1 : Rat := ((144243358340706041115177711607672045109589570073952368994315731039233628496845812985952554153598720161 : Rat) / 432117109692296711851664379484411913768368724890096086831316319714530989793386285528509302832842637955)
def q11EdgeS001G003082P02LogH2 : Rat := ((6561274732031261036380951378094502408450579976196024485303226333151801291872 : Rat) / 32751058310818325012141793794539099690358772882630943767556864614374290915585)
def q11EdgeS001G003082P02LogH3 : Rat := ((213157428404287044822936557186452310668900219931191 : Rat) / 1489362670099906566353164502466739200109377457148237)
def q11EdgeS001G003082P02LogH4 : Rat := ((48471382088949790256878100 : Rat) / 435401643651175540769189859)
def q11EdgeS001G003082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P02LogP1 : Rat := ((10380187029291006700161 : Rat) / 4397996400516924654234241)
def q11EdgeS001G003082P02LogP2 : Rat := ((107748282763061254789811293722876594157425921 : Rat) / 19342372338959825537054084447619989611810096846081)
def q11EdgeS001G003082P02LogP3 : Rat := ((1118447327165508189516556123639007783470794379654953638424016273281 : Rat) / 85067683924203441589978685180621038156776033461379074720926921076296859521)
def q11EdgeS001G003082P02LogP4 : Rat := ((11609692438388603110995354567075983283830725602268481925106062814091569184369068602698241 : Rat) / 374127367698958192079363099120702955643609285619130811109364778973619904583018429029012383405058561)
def q11EdgeS001G003082P02LogP5 : Rat := ((120510778863019257960562607947939089089005485958307485179325312933092532945307492617773112504144235254249116801 : Rat) / 1645410816474890072702898132563956740814152492443491736700837357198934600180252211498901473541743895154740528195847216387201)
def q11EdgeS001G003082P02LogP6 : Rat := ((1250924423643669313350196198256107795057744277850680678545995634366074927992633955476804828996642720661302420690976092563107674504961 : Rat) / 7236510848228180647522646982164879703349244763403741107824668048474823855705063098018648136333911824476896583562802708363288146709340454767208349441)
theorem q11EdgeS001G003082P02LogH6_exact : hsum (q11EdgeS001G003082P02LogY ^ 2) 6 0 = q11EdgeS001G003082P02LogH6 := by
  have hBridge1 : q11EdgeS001G003082P02LogY = N3.frac (-101883202881) (2097140052671) := rfl
  have hInt2 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101883202881 : Int) * (-101883202881 : Int) * (4397996400516924654234241 : Int) = (10380187029291006700161 : Int) * 2097140052671 * 2097140052671 := rfl
  have hBridge6 : (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) = N3.frac (10380187029291006700161) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P02LogY ^ 2) = (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) := pow_two q11EdgeS001G003082P02LogY
  have hBridge8 : (q11EdgeS001G003082P02LogY ^ 2) = N3.frac (10380187029291006700161) (4397996400516924654234241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G003082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G003082P02LogH5_exact : hsum (q11EdgeS001G003082P02LogY ^ 2) 5 1 = q11EdgeS001G003082P02LogH5 := by
  have hBridge1 : q11EdgeS001G003082P02LogY = N3.frac (-101883202881) (2097140052671) := rfl
  have hInt2 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101883202881 : Int) * (-101883202881 : Int) * (4397996400516924654234241 : Int) = (10380187029291006700161 : Int) * 2097140052671 * 2097140052671 := rfl
  have hBridge6 : (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) = N3.frac (10380187029291006700161) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P02LogY ^ 2) = (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) := pow_two q11EdgeS001G003082P02LogY
  have hBridge8 : (q11EdgeS001G003082P02LogY ^ 2) = N3.frac (10380187029291006700161) (4397996400516924654234241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10380187029291006700161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4397996400516924654234241 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH6)) = q11EdgeS001G003082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P02LogY ^ 2) 5 0 q11EdgeS001G003082P02LogH6 q11EdgeS001G003082P02LogH5 q11EdgeS001G003082P02LogH6_exact hBridge32
theorem q11EdgeS001G003082P02LogH4_exact : hsum (q11EdgeS001G003082P02LogY ^ 2) 4 2 = q11EdgeS001G003082P02LogH4 := by
  have hBridge1 : q11EdgeS001G003082P02LogY = N3.frac (-101883202881) (2097140052671) := rfl
  have hInt2 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101883202881 : Int) * (-101883202881 : Int) * (4397996400516924654234241 : Int) = (10380187029291006700161 : Int) * 2097140052671 * 2097140052671 := rfl
  have hBridge6 : (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) = N3.frac (10380187029291006700161) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P02LogY ^ 2) = (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) := pow_two q11EdgeS001G003082P02LogY
  have hBridge8 : (q11EdgeS001G003082P02LogY ^ 2) = N3.frac (10380187029291006700161) (4397996400516924654234241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P02LogH4 = N3.frac (48471382088949790256878100) (435401643651175540769189859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48377960405686171196576651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10380187029291006700161 : Int) * (1 : Int) * (48377960405686171196576651 : Int) = (10380187029291006700161 : Int) * 4397996400516924654234241 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH5) = N3.frac (10380187029291006700161) (48377960405686171196576651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48377960405686171196576651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435401643651175540769189859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48377960405686171196576651 + (10380187029291006700161 : Int) * 9) * (435401643651175540769189859 : Int) = (48471382088949790256878100 : Int) * 9 * 48377960405686171196576651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH5)) = N3.frac (48471382088949790256878100) (435401643651175540769189859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435401643651175540769189859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435401643651175540769189859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48471382088949790256878100 : Int) * 435401643651175540769189859 = (48471382088949790256878100 : Int) * 435401643651175540769189859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH5)) = q11EdgeS001G003082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P02LogY ^ 2) 4 1 q11EdgeS001G003082P02LogH5 q11EdgeS001G003082P02LogH4 q11EdgeS001G003082P02LogH5_exact hBridge32
theorem q11EdgeS001G003082P02LogH3_exact : hsum (q11EdgeS001G003082P02LogY ^ 2) 3 3 = q11EdgeS001G003082P02LogH3 := by
  have hBridge1 : q11EdgeS001G003082P02LogY = N3.frac (-101883202881) (2097140052671) := rfl
  have hInt2 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101883202881 : Int) * (-101883202881 : Int) * (4397996400516924654234241 : Int) = (10380187029291006700161 : Int) * 2097140052671 * 2097140052671 := rfl
  have hBridge6 : (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) = N3.frac (10380187029291006700161) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P02LogY ^ 2) = (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) := pow_two q11EdgeS001G003082P02LogY
  have hBridge8 : (q11EdgeS001G003082P02LogY ^ 2) = N3.frac (10380187029291006700161) (4397996400516924654234241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P02LogH3 = N3.frac (213157428404287044822936557186452310668900219931191) (1489362670099906566353164502466739200109377457148237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P02LogH4 = N3.frac (48471382088949790256878100) (435401643651175540769189859) := rfl
  have hInt19 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435401643651175540769189859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212766095728558080907594928923819885729911065306891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10380187029291006700161 : Int) * (48471382088949790256878100 : Int) * (212766095728558080907594928923819885729911065306891 : Int) = (55904667961280559334518323233203562712736374900 : Int) * 4397996400516924654234241 * 435401643651175540769189859 := rfl
  have hBridge23 : ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH4) = N3.frac (55904667961280559334518323233203562712736374900) (212766095728558080907594928923819885729911065306891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212766095728558080907594928923819885729911065306891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1489362670099906566353164502466739200109377457148237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212766095728558080907594928923819885729911065306891 + (55904667961280559334518323233203562712736374900 : Int) * 7) * (1489362670099906566353164502466739200109377457148237 : Int) = (213157428404287044822936557186452310668900219931191 : Int) * 7 * 212766095728558080907594928923819885729911065306891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH4)) = N3.frac (213157428404287044822936557186452310668900219931191) (1489362670099906566353164502466739200109377457148237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1489362670099906566353164502466739200109377457148237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1489362670099906566353164502466739200109377457148237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213157428404287044822936557186452310668900219931191 : Int) * 1489362670099906566353164502466739200109377457148237 = (213157428404287044822936557186452310668900219931191 : Int) * 1489362670099906566353164502466739200109377457148237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH4)) = q11EdgeS001G003082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P02LogY ^ 2) 3 2 q11EdgeS001G003082P02LogH4 q11EdgeS001G003082P02LogH3 q11EdgeS001G003082P02LogH4_exact hBridge32
theorem q11EdgeS001G003082P02LogH2_exact : hsum (q11EdgeS001G003082P02LogY ^ 2) 2 4 = q11EdgeS001G003082P02LogH2 := by
  have hBridge1 : q11EdgeS001G003082P02LogY = N3.frac (-101883202881) (2097140052671) := rfl
  have hInt2 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101883202881 : Int) * (-101883202881 : Int) * (4397996400516924654234241 : Int) = (10380187029291006700161 : Int) * 2097140052671 * 2097140052671 := rfl
  have hBridge6 : (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) = N3.frac (10380187029291006700161) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P02LogY ^ 2) = (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) := pow_two q11EdgeS001G003082P02LogY
  have hBridge8 : (q11EdgeS001G003082P02LogY ^ 2) = N3.frac (10380187029291006700161) (4397996400516924654234241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P02LogH2 = N3.frac (6561274732031261036380951378094502408450579976196024485303226333151801291872) (32751058310818325012141793794539099690358772882630943767556864614374290915585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P02LogH3 = N3.frac (213157428404287044822936557186452310668900219931191) (1489362670099906566353164502466739200109377457148237) := rfl
  have hInt19 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1489362670099906566353164502466739200109377457148237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6550211662163665002428358758907819938071754576526188753511372922874858183117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10380187029291006700161 : Int) * (213157428404287044822936557186452310668900219931191 : Int) * (6550211662163665002428358758907819938071754576526188753511372922874858183117 : Int) = (2212613973519206790518523837336494075765079933967146358370682055388621751 : Int) * 4397996400516924654234241 * 1489362670099906566353164502466739200109377457148237 := rfl
  have hBridge23 : ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH3) = N3.frac (2212613973519206790518523837336494075765079933967146358370682055388621751) (6550211662163665002428358758907819938071754576526188753511372922874858183117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6550211662163665002428358758907819938071754576526188753511372922874858183117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32751058310818325012141793794539099690358772882630943767556864614374290915585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6550211662163665002428358758907819938071754576526188753511372922874858183117 + (2212613973519206790518523837336494075765079933967146358370682055388621751 : Int) * 5) * (32751058310818325012141793794539099690358772882630943767556864614374290915585 : Int) = (6561274732031261036380951378094502408450579976196024485303226333151801291872 : Int) * 5 * 6550211662163665002428358758907819938071754576526188753511372922874858183117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH3)) = N3.frac (6561274732031261036380951378094502408450579976196024485303226333151801291872) (32751058310818325012141793794539099690358772882630943767556864614374290915585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32751058310818325012141793794539099690358772882630943767556864614374290915585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32751058310818325012141793794539099690358772882630943767556864614374290915585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6561274732031261036380951378094502408450579976196024485303226333151801291872 : Int) * 32751058310818325012141793794539099690358772882630943767556864614374290915585 = (6561274732031261036380951378094502408450579976196024485303226333151801291872 : Int) * 32751058310818325012141793794539099690358772882630943767556864614374290915585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH3)) = q11EdgeS001G003082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P02LogY ^ 2) 2 3 q11EdgeS001G003082P02LogH3 q11EdgeS001G003082P02LogH2 q11EdgeS001G003082P02LogH3_exact hBridge32
theorem q11EdgeS001G003082P02LogH1_exact : hsum (q11EdgeS001G003082P02LogY ^ 2) 1 5 = q11EdgeS001G003082P02LogH1 := by
  have hBridge1 : q11EdgeS001G003082P02LogY = N3.frac (-101883202881) (2097140052671) := rfl
  have hInt2 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101883202881 : Int) * (-101883202881 : Int) * (4397996400516924654234241 : Int) = (10380187029291006700161 : Int) * 2097140052671 * 2097140052671 := rfl
  have hBridge6 : (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) = N3.frac (10380187029291006700161) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P02LogY ^ 2) = (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) := pow_two q11EdgeS001G003082P02LogY
  have hBridge8 : (q11EdgeS001G003082P02LogY ^ 2) = N3.frac (10380187029291006700161) (4397996400516924654234241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P02LogH1 = N3.frac (144243358340706041115177711607672045109589570073952368994315731039233628496845812985952554153598720161) (432117109692296711851664379484411913768368724890096086831316319714530989793386285528509302832842637955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P02LogH2 = N3.frac (6561274732031261036380951378094502408450579976196024485303226333151801291872) (32751058310818325012141793794539099690358772882630943767556864614374290915585) := rfl
  have hInt19 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32751058310818325012141793794539099690358772882630943767556864614374290915585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144039036564098903950554793161470637922789574963365362277105439904843663264462095176169767610947545985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10380187029291006700161 : Int) * (6561274732031261036380951378094502408450579976196024485303226333151801291872 : Int) * (144039036564098903950554793161470637922789574963365362277105439904843663264462095176169767610947545985 : Int) = (68107258869045721540972815400469062266665036862335572403430378129988410794572603260928847550391392 : Int) * 4397996400516924654234241 * 32751058310818325012141793794539099690358772882630943767556864614374290915585 := rfl
  have hBridge23 : ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH2) = N3.frac (68107258869045721540972815400469062266665036862335572403430378129988410794572603260928847550391392) (144039036564098903950554793161470637922789574963365362277105439904843663264462095176169767610947545985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144039036564098903950554793161470637922789574963365362277105439904843663264462095176169767610947545985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (432117109692296711851664379484411913768368724890096086831316319714530989793386285528509302832842637955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144039036564098903950554793161470637922789574963365362277105439904843663264462095176169767610947545985 + (68107258869045721540972815400469062266665036862335572403430378129988410794572603260928847550391392 : Int) * 3) * (432117109692296711851664379484411913768368724890096086831316319714530989793386285528509302832842637955 : Int) = (144243358340706041115177711607672045109589570073952368994315731039233628496845812985952554153598720161 : Int) * 3 * 144039036564098903950554793161470637922789574963365362277105439904843663264462095176169767610947545985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH2)) = N3.frac (144243358340706041115177711607672045109589570073952368994315731039233628496845812985952554153598720161) (432117109692296711851664379484411913768368724890096086831316319714530989793386285528509302832842637955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (432117109692296711851664379484411913768368724890096086831316319714530989793386285528509302832842637955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (432117109692296711851664379484411913768368724890096086831316319714530989793386285528509302832842637955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144243358340706041115177711607672045109589570073952368994315731039233628496845812985952554153598720161 : Int) * 432117109692296711851664379484411913768368724890096086831316319714530989793386285528509302832842637955 = (144243358340706041115177711607672045109589570073952368994315731039233628496845812985952554153598720161 : Int) * 432117109692296711851664379484411913768368724890096086831316319714530989793386285528509302832842637955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH2)) = q11EdgeS001G003082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P02LogY ^ 2) 1 4 q11EdgeS001G003082P02LogH2 q11EdgeS001G003082P02LogH1 q11EdgeS001G003082P02LogH2_exact hBridge32
theorem q11EdgeS001G003082P02LogH0_exact : hsum (q11EdgeS001G003082P02LogY ^ 2) 0 6 = q11EdgeS001G003082P02LogH0 := by
  have hBridge1 : q11EdgeS001G003082P02LogY = N3.frac (-101883202881) (2097140052671) := rfl
  have hInt2 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101883202881 : Int) * (-101883202881 : Int) * (4397996400516924654234241 : Int) = (10380187029291006700161 : Int) * 2097140052671 * 2097140052671 := rfl
  have hBridge6 : (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) = N3.frac (10380187029291006700161) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P02LogY ^ 2) = (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) := pow_two q11EdgeS001G003082P02LogY
  have hBridge8 : (q11EdgeS001G003082P02LogY ^ 2) = N3.frac (10380187029291006700161) (4397996400516924654234241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P02LogH0 = N3.frac (633982255355269201855421307003272580532755545753042236946423349682157897759956922579352052025727551929147690491923180133287692) (633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P02LogH1 = N3.frac (144243358340706041115177711607672045109589570073952368994315731039233628496845812985952554153598720161) (432117109692296711851664379484411913768368724890096086831316319714530989793386285528509302832842637955) := rfl
  have hInt19 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (432117109692296711851664379484411913768368724890096086831316319714530989793386285528509302832842637955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10380187029291006700161 : Int) * (144243358340706041115177711607672045109589570073952368994315731039233628496845812985952554153598720161 : Int) * (633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385 : Int) = (499091012436523864805525966149235319306836162297918316600967160568076690559821152274984712156152294572587136522001824215307 : Int) * 4397996400516924654234241 * 432117109692296711851664379484411913768368724890096086831316319714530989793386285528509302832842637955 := rfl
  have hBridge23 : ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH1) = N3.frac (499091012436523864805525966149235319306836162297918316600967160568076690559821152274984712156152294572587136522001824215307) (633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385 + (499091012436523864805525966149235319306836162297918316600967160568076690559821152274984712156152294572587136522001824215307 : Int) * 1) * (633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385 : Int) = (633982255355269201855421307003272580532755545753042236946423349682157897759956922579352052025727551929147690491923180133287692 : Int) * 1 * 633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH1)) = N3.frac (633982255355269201855421307003272580532755545753042236946423349682157897759956922579352052025727551929147690491923180133287692) (633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (633982255355269201855421307003272580532755545753042236946423349682157897759956922579352052025727551929147690491923180133287692 : Int) * 633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385 = (633982255355269201855421307003272580532755545753042236946423349682157897759956922579352052025727551929147690491923180133287692 : Int) * 633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P02LogY ^ 2) * q11EdgeS001G003082P02LogH1)) = q11EdgeS001G003082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P02LogY ^ 2) 0 5 q11EdgeS001G003082P02LogH1 q11EdgeS001G003082P02LogH0 q11EdgeS001G003082P02LogH1_exact hBridge32
theorem q11EdgeS001G003082P02LogP0_exact : (q11EdgeS001G003082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P02LogP0 := by
  have hBridge1 : q11EdgeS001G003082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G003082P02LogP1_exact : (q11EdgeS001G003082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P02LogP1 := by
  have hBridge1 : q11EdgeS001G003082P02LogP1 = N3.frac (10380187029291006700161) (4397996400516924654234241) := rfl
  have hBridge2 : q11EdgeS001G003082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P02LogY = N3.frac (-101883202881) (2097140052671) := rfl
  have hInt4 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101883202881 : Int) * (-101883202881 : Int) * (4397996400516924654234241 : Int) = (10380187029291006700161 : Int) * 2097140052671 * 2097140052671 := rfl
  have hBridge8 : (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) = N3.frac (10380187029291006700161) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P02LogY ^ 2) = (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) := pow_two q11EdgeS001G003082P02LogY
  have hBridge10 : (q11EdgeS001G003082P02LogY ^ 2) = N3.frac (10380187029291006700161) (4397996400516924654234241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10380187029291006700161 : Int) * (4397996400516924654234241 : Int) = (10380187029291006700161 : Int) * 1 * 4397996400516924654234241 := rfl
  have hBridge15 : (q11EdgeS001G003082P02LogP0 * (q11EdgeS001G003082P02LogY ^ 2)) = N3.frac (10380187029291006700161) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10380187029291006700161 : Int) * 4397996400516924654234241 = (10380187029291006700161 : Int) * 4397996400516924654234241 := rfl
  have hBridge19 : (q11EdgeS001G003082P02LogP0 * (q11EdgeS001G003082P02LogY ^ 2)) = q11EdgeS001G003082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P02LogY ^ 2) 0 q11EdgeS001G003082P02LogP0 q11EdgeS001G003082P02LogP1 q11EdgeS001G003082P02LogP0_exact hBridge19
theorem q11EdgeS001G003082P02LogP2_exact : (q11EdgeS001G003082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P02LogP2 := by
  have hBridge1 : q11EdgeS001G003082P02LogP2 = N3.frac (107748282763061254789811293722876594157425921) (19342372338959825537054084447619989611810096846081) := rfl
  have hBridge2 : q11EdgeS001G003082P02LogP1 = N3.frac (10380187029291006700161) (4397996400516924654234241) := rfl
  have hBridge3 : q11EdgeS001G003082P02LogY = N3.frac (-101883202881) (2097140052671) := rfl
  have hInt4 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101883202881 : Int) * (-101883202881 : Int) * (4397996400516924654234241 : Int) = (10380187029291006700161 : Int) * 2097140052671 * 2097140052671 := rfl
  have hBridge8 : (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) = N3.frac (10380187029291006700161) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P02LogY ^ 2) = (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) := pow_two q11EdgeS001G003082P02LogY
  have hBridge10 : (q11EdgeS001G003082P02LogY ^ 2) = N3.frac (10380187029291006700161) (4397996400516924654234241) := hBridge9.trans hBridge8
  have hInt11 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19342372338959825537054084447619989611810096846081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10380187029291006700161 : Int) * (10380187029291006700161 : Int) * (19342372338959825537054084447619989611810096846081 : Int) = (107748282763061254789811293722876594157425921 : Int) * 4397996400516924654234241 * 4397996400516924654234241 := rfl
  have hBridge15 : (q11EdgeS001G003082P02LogP1 * (q11EdgeS001G003082P02LogY ^ 2)) = N3.frac (107748282763061254789811293722876594157425921) (19342372338959825537054084447619989611810096846081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19342372338959825537054084447619989611810096846081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19342372338959825537054084447619989611810096846081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107748282763061254789811293722876594157425921 : Int) * 19342372338959825537054084447619989611810096846081 = (107748282763061254789811293722876594157425921 : Int) * 19342372338959825537054084447619989611810096846081 := rfl
  have hBridge19 : (q11EdgeS001G003082P02LogP1 * (q11EdgeS001G003082P02LogY ^ 2)) = q11EdgeS001G003082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P02LogY ^ 2) 1 q11EdgeS001G003082P02LogP1 q11EdgeS001G003082P02LogP2 q11EdgeS001G003082P02LogP1_exact hBridge19
theorem q11EdgeS001G003082P02LogP3_exact : (q11EdgeS001G003082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P02LogP3 := by
  have hBridge1 : q11EdgeS001G003082P02LogP3 = N3.frac (1118447327165508189516556123639007783470794379654953638424016273281) (85067683924203441589978685180621038156776033461379074720926921076296859521) := rfl
  have hBridge2 : q11EdgeS001G003082P02LogP2 = N3.frac (107748282763061254789811293722876594157425921) (19342372338959825537054084447619989611810096846081) := rfl
  have hBridge3 : q11EdgeS001G003082P02LogY = N3.frac (-101883202881) (2097140052671) := rfl
  have hInt4 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101883202881 : Int) * (-101883202881 : Int) * (4397996400516924654234241 : Int) = (10380187029291006700161 : Int) * 2097140052671 * 2097140052671 := rfl
  have hBridge8 : (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) = N3.frac (10380187029291006700161) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P02LogY ^ 2) = (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) := pow_two q11EdgeS001G003082P02LogY
  have hBridge10 : (q11EdgeS001G003082P02LogY ^ 2) = N3.frac (10380187029291006700161) (4397996400516924654234241) := hBridge9.trans hBridge8
  have hInt11 : (19342372338959825537054084447619989611810096846081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85067683924203441589978685180621038156776033461379074720926921076296859521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107748282763061254789811293722876594157425921 : Int) * (10380187029291006700161 : Int) * (85067683924203441589978685180621038156776033461379074720926921076296859521 : Int) = (1118447327165508189516556123639007783470794379654953638424016273281 : Int) * 19342372338959825537054084447619989611810096846081 * 4397996400516924654234241 := rfl
  have hBridge15 : (q11EdgeS001G003082P02LogP2 * (q11EdgeS001G003082P02LogY ^ 2)) = N3.frac (1118447327165508189516556123639007783470794379654953638424016273281) (85067683924203441589978685180621038156776033461379074720926921076296859521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85067683924203441589978685180621038156776033461379074720926921076296859521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85067683924203441589978685180621038156776033461379074720926921076296859521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1118447327165508189516556123639007783470794379654953638424016273281 : Int) * 85067683924203441589978685180621038156776033461379074720926921076296859521 = (1118447327165508189516556123639007783470794379654953638424016273281 : Int) * 85067683924203441589978685180621038156776033461379074720926921076296859521 := rfl
  have hBridge19 : (q11EdgeS001G003082P02LogP2 * (q11EdgeS001G003082P02LogY ^ 2)) = q11EdgeS001G003082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P02LogY ^ 2) 2 q11EdgeS001G003082P02LogP2 q11EdgeS001G003082P02LogP3 q11EdgeS001G003082P02LogP2_exact hBridge19
theorem q11EdgeS001G003082P02LogP4_exact : (q11EdgeS001G003082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P02LogP4 := by
  have hBridge1 : q11EdgeS001G003082P02LogP4 = N3.frac (11609692438388603110995354567075983283830725602268481925106062814091569184369068602698241) (374127367698958192079363099120702955643609285619130811109364778973619904583018429029012383405058561) := rfl
  have hBridge2 : q11EdgeS001G003082P02LogP3 = N3.frac (1118447327165508189516556123639007783470794379654953638424016273281) (85067683924203441589978685180621038156776033461379074720926921076296859521) := rfl
  have hBridge3 : q11EdgeS001G003082P02LogY = N3.frac (-101883202881) (2097140052671) := rfl
  have hInt4 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101883202881 : Int) * (-101883202881 : Int) * (4397996400516924654234241 : Int) = (10380187029291006700161 : Int) * 2097140052671 * 2097140052671 := rfl
  have hBridge8 : (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) = N3.frac (10380187029291006700161) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P02LogY ^ 2) = (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) := pow_two q11EdgeS001G003082P02LogY
  have hBridge10 : (q11EdgeS001G003082P02LogY ^ 2) = N3.frac (10380187029291006700161) (4397996400516924654234241) := hBridge9.trans hBridge8
  have hInt11 : (85067683924203441589978685180621038156776033461379074720926921076296859521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (374127367698958192079363099120702955643609285619130811109364778973619904583018429029012383405058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1118447327165508189516556123639007783470794379654953638424016273281 : Int) * (10380187029291006700161 : Int) * (374127367698958192079363099120702955643609285619130811109364778973619904583018429029012383405058561 : Int) = (11609692438388603110995354567075983283830725602268481925106062814091569184369068602698241 : Int) * 85067683924203441589978685180621038156776033461379074720926921076296859521 * 4397996400516924654234241 := rfl
  have hBridge15 : (q11EdgeS001G003082P02LogP3 * (q11EdgeS001G003082P02LogY ^ 2)) = N3.frac (11609692438388603110995354567075983283830725602268481925106062814091569184369068602698241) (374127367698958192079363099120702955643609285619130811109364778973619904583018429029012383405058561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (374127367698958192079363099120702955643609285619130811109364778973619904583018429029012383405058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (374127367698958192079363099120702955643609285619130811109364778973619904583018429029012383405058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11609692438388603110995354567075983283830725602268481925106062814091569184369068602698241 : Int) * 374127367698958192079363099120702955643609285619130811109364778973619904583018429029012383405058561 = (11609692438388603110995354567075983283830725602268481925106062814091569184369068602698241 : Int) * 374127367698958192079363099120702955643609285619130811109364778973619904583018429029012383405058561 := rfl
  have hBridge19 : (q11EdgeS001G003082P02LogP3 * (q11EdgeS001G003082P02LogY ^ 2)) = q11EdgeS001G003082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P02LogY ^ 2) 3 q11EdgeS001G003082P02LogP3 q11EdgeS001G003082P02LogP4 q11EdgeS001G003082P02LogP3_exact hBridge19
theorem q11EdgeS001G003082P02LogP5_exact : (q11EdgeS001G003082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P02LogP5 := by
  have hBridge1 : q11EdgeS001G003082P02LogP5 = N3.frac (120510778863019257960562607947939089089005485958307485179325312933092532945307492617773112504144235254249116801) (1645410816474890072702898132563956740814152492443491736700837357198934600180252211498901473541743895154740528195847216387201) := rfl
  have hBridge2 : q11EdgeS001G003082P02LogP4 = N3.frac (11609692438388603110995354567075983283830725602268481925106062814091569184369068602698241) (374127367698958192079363099120702955643609285619130811109364778973619904583018429029012383405058561) := rfl
  have hBridge3 : q11EdgeS001G003082P02LogY = N3.frac (-101883202881) (2097140052671) := rfl
  have hInt4 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101883202881 : Int) * (-101883202881 : Int) * (4397996400516924654234241 : Int) = (10380187029291006700161 : Int) * 2097140052671 * 2097140052671 := rfl
  have hBridge8 : (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) = N3.frac (10380187029291006700161) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P02LogY ^ 2) = (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) := pow_two q11EdgeS001G003082P02LogY
  have hBridge10 : (q11EdgeS001G003082P02LogY ^ 2) = N3.frac (10380187029291006700161) (4397996400516924654234241) := hBridge9.trans hBridge8
  have hInt11 : (374127367698958192079363099120702955643609285619130811109364778973619904583018429029012383405058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1645410816474890072702898132563956740814152492443491736700837357198934600180252211498901473541743895154740528195847216387201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11609692438388603110995354567075983283830725602268481925106062814091569184369068602698241 : Int) * (10380187029291006700161 : Int) * (1645410816474890072702898132563956740814152492443491736700837357198934600180252211498901473541743895154740528195847216387201 : Int) = (120510778863019257960562607947939089089005485958307485179325312933092532945307492617773112504144235254249116801 : Int) * 374127367698958192079363099120702955643609285619130811109364778973619904583018429029012383405058561 * 4397996400516924654234241 := rfl
  have hBridge15 : (q11EdgeS001G003082P02LogP4 * (q11EdgeS001G003082P02LogY ^ 2)) = N3.frac (120510778863019257960562607947939089089005485958307485179325312933092532945307492617773112504144235254249116801) (1645410816474890072702898132563956740814152492443491736700837357198934600180252211498901473541743895154740528195847216387201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1645410816474890072702898132563956740814152492443491736700837357198934600180252211498901473541743895154740528195847216387201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1645410816474890072702898132563956740814152492443491736700837357198934600180252211498901473541743895154740528195847216387201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120510778863019257960562607947939089089005485958307485179325312933092532945307492617773112504144235254249116801 : Int) * 1645410816474890072702898132563956740814152492443491736700837357198934600180252211498901473541743895154740528195847216387201 = (120510778863019257960562607947939089089005485958307485179325312933092532945307492617773112504144235254249116801 : Int) * 1645410816474890072702898132563956740814152492443491736700837357198934600180252211498901473541743895154740528195847216387201 := rfl
  have hBridge19 : (q11EdgeS001G003082P02LogP4 * (q11EdgeS001G003082P02LogY ^ 2)) = q11EdgeS001G003082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P02LogY ^ 2) 4 q11EdgeS001G003082P02LogP4 q11EdgeS001G003082P02LogP5 q11EdgeS001G003082P02LogP4_exact hBridge19
theorem q11EdgeS001G003082P02LogP6_exact : (q11EdgeS001G003082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P02LogP6 := by
  have hBridge1 : q11EdgeS001G003082P02LogP6 = N3.frac (1250924423643669313350196198256107795057744277850680678545995634366074927992633955476804828996642720661302420690976092563107674504961) (7236510848228180647522646982164879703349244763403741107824668048474823855705063098018648136333911824476896583562802708363288146709340454767208349441) := rfl
  have hBridge2 : q11EdgeS001G003082P02LogP5 = N3.frac (120510778863019257960562607947939089089005485958307485179325312933092532945307492617773112504144235254249116801) (1645410816474890072702898132563956740814152492443491736700837357198934600180252211498901473541743895154740528195847216387201) := rfl
  have hBridge3 : q11EdgeS001G003082P02LogY = N3.frac (-101883202881) (2097140052671) := rfl
  have hInt4 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101883202881 : Int) * (-101883202881 : Int) * (4397996400516924654234241 : Int) = (10380187029291006700161 : Int) * 2097140052671 * 2097140052671 := rfl
  have hBridge8 : (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) = N3.frac (10380187029291006700161) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P02LogY ^ 2) = (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) := pow_two q11EdgeS001G003082P02LogY
  have hBridge10 : (q11EdgeS001G003082P02LogY ^ 2) = N3.frac (10380187029291006700161) (4397996400516924654234241) := hBridge9.trans hBridge8
  have hInt11 : (1645410816474890072702898132563956740814152492443491736700837357198934600180252211498901473541743895154740528195847216387201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7236510848228180647522646982164879703349244763403741107824668048474823855705063098018648136333911824476896583562802708363288146709340454767208349441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120510778863019257960562607947939089089005485958307485179325312933092532945307492617773112504144235254249116801 : Int) * (10380187029291006700161 : Int) * (7236510848228180647522646982164879703349244763403741107824668048474823855705063098018648136333911824476896583562802708363288146709340454767208349441 : Int) = (1250924423643669313350196198256107795057744277850680678545995634366074927992633955476804828996642720661302420690976092563107674504961 : Int) * 1645410816474890072702898132563956740814152492443491736700837357198934600180252211498901473541743895154740528195847216387201 * 4397996400516924654234241 := rfl
  have hBridge15 : (q11EdgeS001G003082P02LogP5 * (q11EdgeS001G003082P02LogY ^ 2)) = N3.frac (1250924423643669313350196198256107795057744277850680678545995634366074927992633955476804828996642720661302420690976092563107674504961) (7236510848228180647522646982164879703349244763403741107824668048474823855705063098018648136333911824476896583562802708363288146709340454767208349441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7236510848228180647522646982164879703349244763403741107824668048474823855705063098018648136333911824476896583562802708363288146709340454767208349441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7236510848228180647522646982164879703349244763403741107824668048474823855705063098018648136333911824476896583562802708363288146709340454767208349441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1250924423643669313350196198256107795057744277850680678545995634366074927992633955476804828996642720661302420690976092563107674504961 : Int) * 7236510848228180647522646982164879703349244763403741107824668048474823855705063098018648136333911824476896583562802708363288146709340454767208349441 = (1250924423643669313350196198256107795057744277850680678545995634366074927992633955476804828996642720661302420690976092563107674504961 : Int) * 7236510848228180647522646982164879703349244763403741107824668048474823855705063098018648136333911824476896583562802708363288146709340454767208349441 := rfl
  have hBridge19 : (q11EdgeS001G003082P02LogP5 * (q11EdgeS001G003082P02LogY ^ 2)) = q11EdgeS001G003082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P02LogY ^ 2) 5 q11EdgeS001G003082P02LogP5 q11EdgeS001G003082P02LogP6 q11EdgeS001G003082P02LogP5_exact hBridge19
def q11EdgeS001G003082P02LogPositive : QI := ⟨((177166213887 : Rat) / 137438953472), ((708664855549 : Rat) / 549755813888)⟩
theorem q11EdgeS001G003082P02LogPositive_exact : logPos q11EdgeS001G003082P02LogArgument q11EdgeS001G003082P02LogK = q11EdgeS001G003082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G003082P02LogArgument q11EdgeS001G003082P02LogK q11EdgeS001G003082P02LogDown q11EdgeS001G003082P02LogUp q11EdgeS001G003082P02LogY q11EdgeS001G003082P02LogH0 q11EdgeS001G003082P02LogP6 q11EdgeS001G003082P02LogPositive
    q11EdgeS001G003082P02LogDown_exact q11EdgeS001G003082P02LogUp_exact q11EdgeS001G003082P02LogY_exact q11EdgeS001G003082P02LogH0_exact q11EdgeS001G003082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P02LogDown = N3.frac (997628424895) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G003082P02LogUp = N3.frac (15587944139) (17179869184) := rfl
  have hBridge6 : q11EdgeS001G003082P02LogY = N3.frac (-101883202881) (2097140052671) := rfl
  have hBridge7 : q11EdgeS001G003082P02LogH0 = N3.frac (633982255355269201855421307003272580532755545753042236946423349682157897759956922579352052025727551929147690491923180133287692) (633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385) := rfl
  have hBridge8 : q11EdgeS001G003082P02LogP6 = N3.frac (1250924423643669313350196198256107795057744277850680678545995634366074927992633955476804828996642720661302420690976092563107674504961) (7236510848228180647522646982164879703349244763403741107824668048474823855705063098018648136333911824476896583562802708363288146709340454767208349441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (997628424895 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997628424894 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G003082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2097140052671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097140052670 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-101883202881 : Int) * 1 < (0 : Int) * 2097140052671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101883202880 rfl
  have hBridge16 : q11EdgeS001G003082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G003082P02LogY) = N3.frac (101883202881) (2097140052671) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-101883202881) (2097140052671))
  have hInt18 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1328502916636119871422579961487916655187255542568690523225439717832701587152132902832995130211559337502772022403451295911423524196051590335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-101883202881 : Int) * (633982255355269201855421307003272580532755545753042236946423349682157897759956922579352052025727551929147690491923180133287692 : Int) * (1328502916636119871422579961487916655187255542568690523225439717832701587152132902832995130211559337502772022403451295911423524196051590335 : Int) = (-64592142745314840825006830651144606453363144333935080149774524062982899963354146580972534938060867204828817087801204053386458545576240652 : Int) * 2097140052671 * 633483164342832677990615781037123345213448709590744318629822382521589821069397101427077067313571399634575103355401178309072385 := rfl
  have hBridge22 : (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogH0) = N3.frac (-64592142745314840825006830651144606453363144333935080149774524062982899963354146580972534938060867204828817087801204053386458545576240652) (1328502916636119871422579961487916655187255542568690523225439717832701587152132902832995130211559337502772022403451295911423524196051590335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1328502916636119871422579961487916655187255542568690523225439717832701587152132902832995130211559337502772022403451295911423524196051590335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1328502916636119871422579961487916655187255542568690523225439717832701587152132902832995130211559337502772022403451295911423524196051590335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64592142745314840825006830651144606453363144333935080149774524062982899963354146580972534938060867204828817087801204053386458545576240652 : Int) * (1328502916636119871422579961487916655187255542568690523225439717832701587152132902832995130211559337502772022403451295911423524196051590335 : Int) = (-129184285490629681650013661302289212906726288667870160299549048125965799926708293161945069876121734409657634175602408106772917091152481304 : Int) * 1 * 1328502916636119871422579961487916655187255542568690523225439717832701587152132902832995130211559337502772022403451295911423524196051590335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogH0)) = N3.frac (-129184285490629681650013661302289212906726288667870160299549048125965799926708293161945069876121734409657634175602408106772917091152481304) (1328502916636119871422579961487916655187255542568690523225439717832701587152132902832995130211559337502772022403451295911423524196051590335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7236510848228180647522646982164879703349244763403741107824668048474823855705063098018648136333911824476896583562802708363288146709340454767208349441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15175976741407509650172146777842595018688214018232592560101872241411582881970763329220206188371515832426948608275516024653367556192776216638174410990329713406911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101883202881 : Int) * (1250924423643669313350196198256107795057744277850680678545995634366074927992633955476804828996642720661302420690976092563107674504961 : Int) * (15175976741407509650172146777842595018688214018232592560101872241411582881970763329220206188371515832426948608275516024653367556192776216638174410990329713406911 : Int) = (127448186842885953903332001068081928881273729370477734196248417306259107712320991359412827482305461977007285012955129444527734497437052803992641 : Int) * 2097140052671 * 7236510848228180647522646982164879703349244763403741107824668048474823855705063098018648136333911824476896583562802708363288146709340454767208349441 := rfl
  have hBridge32 : ((-q11EdgeS001G003082P02LogY) * q11EdgeS001G003082P02LogP6) = N3.frac (127448186842885953903332001068081928881273729370477734196248417306259107712320991359412827482305461977007285012955129444527734497437052803992641) (15175976741407509650172146777842595018688214018232592560101872241411582881970763329220206188371515832426948608275516024653367556192776216638174410990329713406911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2097140052671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-101883202881 : Int) * (-101883202881 : Int) * (4397996400516924654234241 : Int) = (10380187029291006700161 : Int) * 2097140052671 * 2097140052671 := rfl
  have hBridge37 : (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) = N3.frac (10380187029291006700161) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G003082P02LogY ^ 2) = (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogY) := pow_two q11EdgeS001G003082P02LogY
  have hBridge39 : (q11EdgeS001G003082P02LogY ^ 2) = N3.frac (10380187029291006700161) (4397996400516924654234241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4397996400516924654234241 - (10380187029291006700161 : Int) * 1) * (4397996400516924654234241 : Int) = (4387616213487633647534080 : Int) * 1 * 4397996400516924654234241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G003082P02LogY ^ 2)) = N3.frac (4387616213487633647534080) (4397996400516924654234241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15175976741407509650172146777842595018688214018232592560101872241411582881970763329220206188371515832426948608275516024653367556192776216638174410990329713406911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4397996400516924654234241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15140158277138310888997719885353977572964095637353162652544249631290265747556324356640455167713363785096233917888187890816788595349591320841471577020346065223680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4387616213487633647534080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (127448186842885953903332001068081928881273729370477734196248417306259107712320991359412827482305461977007285012955129444527734497437052803992641 : Int) * 4397996400516924654234241 * (15140158277138310888997719885353977572964095637353162652544249631290265747556324356640455167713363785096233917888187890816788595349591320841471577020346065223680 : Int) = (127448186842885953903332001068081928881273729370477734196248417306259107712320991359412827482305461977007285012955129444527734497437052803992641 : Int) * 15175976741407509650172146777842595018688214018232592560101872241411582881970763329220206188371515832426948608275516024653367556192776216638174410990329713406911 * (4387616213487633647534080 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G003082P02LogY) * q11EdgeS001G003082P02LogP6) / ((1 : Rat) - (q11EdgeS001G003082P02LogY ^ 2))) = N3.frac (127448186842885953903332001068081928881273729370477734196248417306259107712320991359412827482305461977007285012955129444527734497437052803992641) (15140158277138310888997719885353977572964095637353162652544249631290265747556324356640455167713363785096233917888187890816788595349591320841471577020346065223680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15140158277138310888997719885353977572964095637353162652544249631290265747556324356640455167713363785096233917888187890816788595349591320841471577020346065223680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7570079138569155444498859942676988786482047818676581326272124815645132873778162178320227583856681892548116958944093945408394297674795660420735788510173032611840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (127448186842885953903332001068081928881273729370477734196248417306259107712320991359412827482305461977007285012955129444527734497437052803992641 : Int) * (7570079138569155444498859942676988786482047818676581326272124815645132873778162178320227583856681892548116958944093945408394297674795660420735788510173032611840 : Int) = (127448186842885953903332001068081928881273729370477734196248417306259107712320991359412827482305461977007285012955129444527734497437052803992641 : Int) * 1 * 15140158277138310888997719885353977572964095637353162652544249631290265747556324356640455167713363785096233917888187890816788595349591320841471577020346065223680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G003082P02LogY) * q11EdgeS001G003082P02LogP6) / ((1 : Rat) - (q11EdgeS001G003082P02LogY ^ 2)))) = N3.frac (127448186842885953903332001068081928881273729370477734196248417306259107712320991359412827482305461977007285012955129444527734497437052803992641) (7570079138569155444498859942676988786482047818676581326272124815645132873778162178320227583856681892548116958944093945408394297674795660420735788510173032611840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G003082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G003082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G003082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G003082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((15587944139 : Int) * 1099511627776 - (997628424895 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G003082P02LogUp - q11EdgeS001G003082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997628424895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (997628424895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (997628424895 : Int) = (1 : Int) * 1099511627776 * (997628424895 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G003082P02LogUp - q11EdgeS001G003082P02LogDown) / q11EdgeS001G003082P02LogDown) = N3.frac (1) (997628424895) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1328502916636119871422579961487916655187255542568690523225439717832701587152132902832995130211559337502772022403451295911423524196051590335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7570079138569155444498859942676988786482047818676581326272124815645132873778162178320227583856681892548116958944093945408394297674795660420735788510173032611840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (582896093669824969226412215586128136559117682038096762122953610804675231280918487730657523956964505726205005838695233796446360920959265852396655715283323511111680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-129184285490629681650013661302289212906726288667870160299549048125965799926708293161945069876121734409657634175602408106772917091152481304 : Int) * 7570079138569155444498859942676988786482047818676581326272124815645132873778162178320227583856681892548116958944093945408394297674795660420735788510173032611840 - (127448186842885953903332001068081928881273729370477734196248417306259107712320991359412827482305461977007285012955129444527734497437052803992641 : Int) * 1328502916636119871422579961487916655187255542568690523225439717832701587152132902832995130211559337502772022403451295911423524196051590335) * (582896093669824969226412215586128136559117682038096762122953610804675231280918487730657523956964505726205005838695233796446360920959265852396655715283323511111680 : Int) = (-56681106554650215325961208020787998976649929790234355989309462965513995115904721865706907381561377145466568334888757723467973606148887519461794022994221197717389 : Int) * 1328502916636119871422579961487916655187255542568690523225439717832701587152132902832995130211559337502772022403451295911423524196051590335 * 7570079138569155444498859942676988786482047818676581326272124815645132873778162178320227583856681892548116958944093945408394297674795660420735788510173032611840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P02LogY) * q11EdgeS001G003082P02LogP6) / ((1 : Rat) - (q11EdgeS001G003082P02LogY ^ 2))))) = N3.frac (-56681106554650215325961208020787998976649929790234355989309462965513995115904721865706907381561377145466568334888757723467973606148887519461794022994221197717389) (582896093669824969226412215586128136559117682038096762122953610804675231280918487730657523956964505726205005838695233796446360920959265852396655715283323511111680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G003082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (582896093669824969226412215586128136559117682038096762122953610804675231280918487730657523956964505726205005838695233796446360920959265852396655715283323511111680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (55589303366644379542008611258137525230323570445832897388739930229632876518337105534616234203049135754223347267026446704525600521179129204978623935249645568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-56681106554650215325961208020787998976649929790234355989309462965513995115904721865706907381561377145466568334888757723467973606148887519461794022994221197717389 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 582896093669824969226412215586128136559117682038096762122953610804675231280918487730657523956964505726205005838695233796446360920959265852396655715283323511111680) * (55589303366644379542008611258137525230323570445832897388739930229632876518337105534616234203049135754223347267026446704525600521179129204978623935249645568000000000000000000000 : Int) = (71657606241096468806801712450103503546036794497743802150600298264702658695263928103886861504758919780811528793807427902838897050908086284953753344947016836053162993681324099587 : Int) * 582896093669824969226412215586128136559117682038096762122953610804675231280918487730657523956964505726205005838695233796446360920959265852396655715283323511111680 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P02LogY) * q11EdgeS001G003082P02LogP6) / ((1 : Rat) - (q11EdgeS001G003082P02LogY ^ 2))))) + ((q11EdgeS001G003082P02LogK : Rat) * L2.lo)) = N3.frac (71657606241096468806801712450103503546036794497743802150600298264702658695263928103886861504758919780811528793807427902838897050908086284953753344947016836053162993681324099587) (55589303366644379542008611258137525230323570445832897388739930229632876518337105534616234203049135754223347267026446704525600521179129204978623935249645568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1328502916636119871422579961487916655187255542568690523225439717832701587152132902832995130211559337502772022403451295911423524196051590335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7570079138569155444498859942676988786482047818676581326272124815645132873778162178320227583856681892548116958944093945408394297674795660420735788510173032611840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (116579218733964993845282443117225627311823536407619352424590722160935046256183697546131504791392901145241001167739046759289272184191853170479331143056664702222336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-129184285490629681650013661302289212906726288667870160299549048125965799926708293161945069876121734409657634175602408106772917091152481304 : Int) * 7570079138569155444498859942676988786482047818676581326272124815645132873778162178320227583856681892548116958944093945408394297674795660420735788510173032611840 + (127448186842885953903332001068081928881273729370477734196248417306259107712320991359412827482305461977007285012955129444527734497437052803992641 : Int) * 1328502916636119871422579961487916655187255542568690523225439717832701587152132902832995130211559337502772022403451295911423524196051590335) * (116579218733964993845282443117225627311823536407619352424590722160935046256183697546131504791392901145241001167739046759289272184191853170479331143056664702222336 : Int) = (-11336221310930039139788086843270219572704353061123461654631027982388585778729691340360863936825741559178227211969522652869216322211790612438136283537617876570135 : Int) * 1328502916636119871422579961487916655187255542568690523225439717832701587152132902832995130211559337502772022403451295911423524196051590335 * 7570079138569155444498859942676988786482047818676581326272124815645132873778162178320227583856681892548116958944093945408394297674795660420735788510173032611840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P02LogY) * q11EdgeS001G003082P02LogP6) / ((1 : Rat) - (q11EdgeS001G003082P02LogY ^ 2))))) = N3.frac (-11336221310930039139788086843270219572704353061123461654631027982388585778729691340360863936825741559178227211969522652869216322211790612438136283537617876570135) (116579218733964993845282443117225627311823536407619352424590722160935046256183697546131504791392901145241001167739046759289272184191853170479331143056664702222336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (116579218733964993845282443117225627311823536407619352424590722160935046256183697546131504791392901145241001167739046759289272184191853170479331143056664702222336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997628424895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (582896093669824969226412215586128136559117682038096762122953610804675231280918487730657523956964505726205005838695233796446360920959265852396655715283323511111680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11336221310930039139788086843270219572704353061123461654631027982388585778729691340360863936825741559178227211969522652869216322211790612438136283537617876570135 : Int) * 997628424895 + (1 : Int) * 116579218733964993845282443117225627311823536407619352424590722160935046256183697546131504791392901145241001167739046759289272184191853170479331143056664702222336) * (582896093669824969226412215586128136559117682038096762122953610804675231280918487730657523956964505726205005838695233796446360920959265852396655715283323511111680 : Int) = (-56681106554065913937190136700309297576234925852617324010875228320949173550461418359030999533671029988890978986876059252640061501391790689149825735351565639192691 : Int) * 116579218733964993845282443117225627311823536407619352424590722160935046256183697546131504791392901145241001167739046759289272184191853170479331143056664702222336 * 997628424895 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P02LogY) * q11EdgeS001G003082P02LogP6) / ((1 : Rat) - (q11EdgeS001G003082P02LogY ^ 2))))) + ((q11EdgeS001G003082P02LogUp - q11EdgeS001G003082P02LogDown) / q11EdgeS001G003082P02LogDown)) = N3.frac (-56681106554065913937190136700309297576234925852617324010875228320949173550461418359030999533671029988890978986876059252640061501391790689149825735351565639192691) (582896093669824969226412215586128136559117682038096762122953610804675231280918487730657523956964505726205005838695233796446360920959265852396655715283323511111680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G003082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (582896093669824969226412215586128136559117682038096762122953610804675231280918487730657523956964505726205005838695233796446360920959265852396655715283323511111680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (55589303366644379542008611258137525230323570445832897388739930229632876518337105534616234203049135754223347267026446704525600521179129204978623935249645568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-56681106554065913937190136700309297576234925852617324010875228320949173550461418359030999533671029988890978986876059252640061501391790689149825735351565639192691 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 582896093669824969226412215586128136559117682038096762122953610804675231280918487730657523956964505726205005838695233796446360920959265852396655715283323511111680) * (55589303366644379542008611258137525230323570445832897388739930229632876518337105534616234203049135754223347267026446704525600521179129204978623935249645568000000000000000000000 : Int) = (71657606241152192129664038452970091312576161064286359700224976877282101204885473011293216247805888634956283622825699108958465123840757574197915047053928885368567057042546046973 : Int) * 582896093669824969226412215586128136559117682038096762122953610804675231280918487730657523956964505726205005838695233796446360920959265852396655715283323511111680 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P02LogY) * q11EdgeS001G003082P02LogP6) / ((1 : Rat) - (q11EdgeS001G003082P02LogY ^ 2))))) + ((q11EdgeS001G003082P02LogUp - q11EdgeS001G003082P02LogDown) / q11EdgeS001G003082P02LogDown)) + ((q11EdgeS001G003082P02LogK : Rat) * L2.hi)) = N3.frac (71657606241152192129664038452970091312576161064286359700224976877282101204885473011293216247805888634956283622825699108958465123840757574197915047053928885368567057042546046973) (55589303366644379542008611258137525230323570445832897388739930229632876518337105534616234203049135754223347267026446704525600521179129204978623935249645568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (55589303366644379542008611258137525230323570445832897388739930229632876518337105534616234203049135754223347267026446704525600521179129204978623935249645568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417329711096 : Int) * 55589303366644379542008611258137525230323570445832897388739930229632876518337105534616234203049135754223347267026446704525600521179129204978623935249645568000000000000000000000 ≤ (71657606241096468806801712450103503546036794497743802150600298264702658695263928103886861504758919780811528793807427902838897050908086284953753344947016836053162993681324099587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5656505564921526437356649852587113211943888946445324729566572786429797725986475398247277829628310513624047413447005513713664773352690180488542354253743927997863347919899328512 rfl
  have hInt115 : (71657606241096468806801712450103503546036794497743802150600298264702658695263928103886861504758919780811528793807427902838897050908086284953753344947016836053162993681324099587 : Int) * 1099511627776 < ((1417329711096 : Int)+1) * 55589303366644379542008611258137525230323570445832897388739930229632876518337105534616234203049135754223347267026446704525600521179129204978623935249645568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49932797801722853104651961405550412018379681499387572659173357443203078792350630136368956373420825240599299853579441190811935747826439024490081580995901640002136652080100671487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P02LogY) * q11EdgeS001G003082P02LogP6) / ((1 : Rat) - (q11EdgeS001G003082P02LogY ^ 2))))) + ((q11EdgeS001G003082P02LogK : Rat) * L2.lo))) = N3.frac (1417329711096) 1099511627776 := root129_rdn_cert (1417329711096 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (55589303366644379542008611258137525230323570445832897388739930229632876518337105534616234203049135754223347267026446704525600521179129204978623935249645568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417329711098 : Int)-1) * 55589303366644379542008611258137525230323570445832897388739930229632876518337105534616234203049135754223347267026446704525600521179129204978623935249645568000000000000000000000 < (71657606241152192129664038452970091312576161064286359700224976877282101204885473011293216247805888634956283622825699108958465123840757574197915047053928885368567057042546046973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11335643623720805852761595944916787944779990266600706518902746425392304069893671677701986470052081145716634032377663165428959540962314763639594542652006497459648594717387522047 rfl
  have hInt119 : (71657606241152192129664038452970091312576161064286359700224976877282101204885473011293216247805888634956283622825699108958465123840757574197915047053928885368567057042546046973 : Int) * 1099511627776 ≤ (1417329711098 : Int) * 55589303366644379542008611258137525230323570445832897388739930229632876518337105534616234203049135754223347267026446704525600521179129204978623935249645568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44253659742923573689247015313220737285543580179232190869837183804240572448443433856914247732997054608506713234648783539096640980216814441339029392597639070540351405282612477952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P02LogY) * q11EdgeS001G003082P02LogP6) / ((1 : Rat) - (q11EdgeS001G003082P02LogY ^ 2))))) + ((q11EdgeS001G003082P02LogUp - q11EdgeS001G003082P02LogDown) / q11EdgeS001G003082P02LogDown)) + ((q11EdgeS001G003082P02LogK : Rat) * L2.hi))) = N3.frac (1417329711098) 1099511627776 := root129_rup_cert (1417329711098 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G003082P02LogPositive.lo = N3.frac (177166213887) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G003082P02LogPositive.hi = N3.frac (708664855549) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417329711096 : Int) * 137438953472 = (177166213887 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P02LogY) * q11EdgeS001G003082P02LogP6) / ((1 : Rat) - (q11EdgeS001G003082P02LogY ^ 2))))) + ((q11EdgeS001G003082P02LogK : Rat) * L2.lo))) = q11EdgeS001G003082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417329711098 : Int) * 549755813888 = (708664855549 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G003082P02LogY * q11EdgeS001G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P02LogY) * q11EdgeS001G003082P02LogP6) / ((1 : Rat) - (q11EdgeS001G003082P02LogY ^ 2))))) + ((q11EdgeS001G003082P02LogUp - q11EdgeS001G003082P02LogDown) / q11EdgeS001G003082P02LogDown)) + ((q11EdgeS001G003082P02LogK : Rat) * L2.hi))) = q11EdgeS001G003082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G003082P02LogValue : QI := ⟨((177166213887 : Rat) / 137438953472), ((708664855549 : Rat) / 549755813888)⟩
theorem q11EdgeS001G003082P02LogValue_exact : logI q11EdgeS001G003082P02LogArgument = q11EdgeS001G003082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G003082P02LogArgument q11EdgeS001G003082P02LogK q11EdgeS001G003082P02LogPositive q11EdgeS001G003082P02LogValue q11EdgeS001G003082P02LogK_exact q11EdgeS001G003082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P02LogArgument = N3.frac (355218914314885372215859621376552711125721) (97873947090131540135292816171918025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97873947090131540135292816171918025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97873947090131540135292816171918024999999 rfl
  have hInt7 : (0 : Int) * 97873947090131540135292816171918025000000 < (355218914314885372215859621376552711125721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355218914314885372215859621376552711125720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G003082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P02LogPositive.lo = N3.frac (177166213887) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G003082P02LogPositive.hi = N3.frac (708664855549) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G003082P02LogValue.lo = N3.frac (177166213887) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G003082P02LogValue.hi = N3.frac (708664855549) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (177166213887 : Int) * 137438953472 = (177166213887 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G003082P02LogPositive.lo = q11EdgeS001G003082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (708664855549 : Int) * 549755813888 = (708664855549 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G003082P02LogPositive.hi = q11EdgeS001G003082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G003082P02AtanMagnitude : Rat := ((595523651438055001061 : Rat) / 23885034912500000000)
def q11EdgeS001G003082P02AtanReduced : Rat := ((23885034912500000000 : Rat) / 595523651438055001061)
def q11EdgeS001G003082P02AtanRatio : Rat := ((23885034912500000000 : Rat) / 595523651438055001061)
def q11EdgeS001G003082P02AtanDown : Rat := ((22049395983 : Rat) / 549755813888)
def q11EdgeS001G003082P02AtanUp : Rat := ((44098791967 : Rat) / 1099511627776)
def q11EdgeS001G003082P02AtanIndex : Nat := 0
theorem q11EdgeS001G003082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G003082P02AtanArgument = q11EdgeS001G003082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G003082P02AtanArgument = N3.frac (595523651438055001061) (23885034912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (0 : Int) * 23885034912500000000 ≤ (595523651438055001061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595523651438055001061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G003082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G003082P02AtanMagnitude = N3.frac (595523651438055001061) (23885034912500000000) := rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595523651438055001061 : Int) * 23885034912500000000 = (595523651438055001061 : Int) * 23885034912500000000 := rfl
  have hBridge11 : q11EdgeS001G003082P02AtanArgument = q11EdgeS001G003082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G003082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G003082P02AtanMagnitude = q11EdgeS001G003082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G003082P02AtanMagnitude = N3.frac (595523651438055001061) (23885034912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (1 : Int) * 23885034912500000000 < (595523651438055001061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 571638616525555001060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G003082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (595523651438055001061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595523651438055001061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 23885034912500000000 * (595523651438055001061 : Int) = (23885034912500000000 : Int) * 1 * (595523651438055001061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G003082P02AtanMagnitude) = N3.frac (23885034912500000000) (595523651438055001061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G003082P02AtanReduced = N3.frac (23885034912500000000) (595523651438055001061) := rfl
  have hInt14 : (595523651438055001061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (595523651438055001061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (23885034912500000000 : Int) * 595523651438055001061 = (23885034912500000000 : Int) * 595523651438055001061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G003082P02AtanMagnitude) = q11EdgeS001G003082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G003082P02AtanIndex_exact : atIdx q11EdgeS001G003082P02AtanReduced = q11EdgeS001G003082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G003082P02AtanReduced = N3.frac (23885034912500000000) (595523651438055001061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (595523651438055001061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595523651438055001060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (23885034912500000000 : Int) * 8 < (1 : Int) * 595523651438055001061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404443372138055001060 rfl
  have hBridge13 : q11EdgeS001G003082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G003082P02AtanIndex]
theorem q11EdgeS001G003082P02AtanRatio_exact : (q11EdgeS001G003082P02AtanReduced - (q11EdgeS001G003082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G003082P02AtanReduced * ((q11EdgeS001G003082P02AtanIndex : Rat) / 4)) = q11EdgeS001G003082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G003082P02AtanReduced = N3.frac (23885034912500000000) (595523651438055001061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G003082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G003082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G003082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G003082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (595523651438055001061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (595523651438055001061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((23885034912500000000 : Int) * 1 - (0 : Int) * 595523651438055001061) * (595523651438055001061 : Int) = (23885034912500000000 : Int) * 595523651438055001061 * 1 := rfl
  have hBridge16 : (q11EdgeS001G003082P02AtanReduced - ((q11EdgeS001G003082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (23885034912500000000) (595523651438055001061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (595523651438055001061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23885034912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 595523651438055001061 * 1 := rfl
  have hBridge22 : (q11EdgeS001G003082P02AtanReduced * ((q11EdgeS001G003082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G003082P02AtanReduced * ((q11EdgeS001G003082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (595523651438055001061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595523651438055001061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23885034912500000000 : Int) * 1 * (595523651438055001061 : Int) = (23885034912500000000 : Int) * 595523651438055001061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P02AtanReduced - ((q11EdgeS001G003082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P02AtanReduced * ((q11EdgeS001G003082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23885034912500000000) (595523651438055001061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G003082P02AtanRatio = N3.frac (23885034912500000000) (595523651438055001061) := rfl
  have hInt35 : (595523651438055001061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (595523651438055001061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23885034912500000000 : Int) * 595523651438055001061 = (23885034912500000000 : Int) * 595523651438055001061 := rfl
  have hBridge38 : ((q11EdgeS001G003082P02AtanReduced - ((q11EdgeS001G003082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P02AtanReduced * ((q11EdgeS001G003082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G003082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G003082P02AtanDown_exact : rdn q11EdgeS001G003082P02AtanRatio = q11EdgeS001G003082P02AtanDown := by
  have hBridge1 : q11EdgeS001G003082P02AtanRatio = N3.frac (23885034912500000000) (595523651438055001061) := rfl
  have hInt2 : 0 < (595523651438055001061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44098791966 : Int) * 595523651438055001061 ≤ (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 529980502145051724074 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 < ((44098791966 : Int)+1) * 595523651438055001061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65543149293003276986 rfl
  have hBridge5 : (rdn q11EdgeS001G003082P02AtanRatio) = N3.frac (44098791966) 1099511627776 := root129_rdn_cert (44098791966 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P02AtanDown = N3.frac (22049395983) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44098791966 : Int) * 549755813888 = (22049395983 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G003082P02AtanRatio) = q11EdgeS001G003082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G003082P02AtanUp_exact : rup q11EdgeS001G003082P02AtanRatio = q11EdgeS001G003082P02AtanUp := by
  have hBridge1 : q11EdgeS001G003082P02AtanRatio = N3.frac (23885034912500000000) (595523651438055001061) := rfl
  have hInt2 : 0 < (595523651438055001061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44098791967 : Int)-1) * 595523651438055001061 < (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529980502145051724073 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 ≤ (44098791967 : Int) * 595523651438055001061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65543149293003276987 rfl
  have hBridge5 : (rup q11EdgeS001G003082P02AtanRatio) = N3.frac (44098791967) 1099511627776 := root129_rup_cert (44098791967 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P02AtanUp = N3.frac (44098791967) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44098791967 : Int) * 1099511627776 = (44098791967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G003082P02AtanRatio) = q11EdgeS001G003082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G003082P02AtanH0 : Rat := ((970345349717858970600646979267413121683001834124055898737433102668017502929856326253618061793071035819394195692561614013 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G003082P02AtanH1 : Rat := ((3209227363910843740282617356272677861231392102585946742351071623878645546655250650129890565578729 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G003082P02AtanH2 : Rat := ((2123298422034196512684373675995570490291441002371440979247778214891280893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G003082P02AtanH3 : Rat := ((1003526897104580176145640605480250241115031297095 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G003082P02AtanH4 : Rat := ((3320170421171294001615383 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G003082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P02AtanP1 : Rat := ((486175863215136536289 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G003082P02AtanP2 : Rat := ((236366969972983151432554514060428213891521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G003082P02AtanP3 : Rat := ((114915915662161341545295540275629667588390885734375661525905569 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G003082P02AtanP4 : Rat := ((55869344494209118731058049803087908845926930696699338912463398785707411558755693441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G003082P02AtanP5 : Rat := ((27162326786735954060762674688352223910861450772097875582969219739017944667319845546188116880655055780449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G003082P02AtanP6 : Rat := ((13205667672472978321067944149452204581939690887569598987299310188068948593873722967587764068514714582288550992488885505213761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G003082P02AtanH6_exact : hsum (-q11EdgeS001G003082P02AtanDown ^ 2) 6 0 = q11EdgeS001G003082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G003082P02AtanDown = N3.frac (22049395983) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22049395983 : Int) * (22049395983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (486175863215136536289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P02AtanDown ^ 2) = (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) := pow_two q11EdgeS001G003082P02AtanDown
  have hBridge8 : (q11EdgeS001G003082P02AtanDown ^ 2) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P02AtanDown ^ 2)) = N3.frac (-486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G003082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G003082P02AtanH5_exact : hsum (-q11EdgeS001G003082P02AtanDown ^ 2) 5 1 = q11EdgeS001G003082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G003082P02AtanDown = N3.frac (22049395983) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22049395983 : Int) * (22049395983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (486175863215136536289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P02AtanDown ^ 2) = (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) := pow_two q11EdgeS001G003082P02AtanDown
  have hBridge8 : (q11EdgeS001G003082P02AtanDown ^ 2) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P02AtanDown ^ 2)) = N3.frac (-486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-486175863215136536289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH6)) = q11EdgeS001G003082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P02AtanDown ^ 2) 5 0 q11EdgeS001G003082P02AtanH6 q11EdgeS001G003082P02AtanH5 q11EdgeS001G003082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_90f40fa8cecf537d : q11EdgeS001G003082P02AtanH4 = N3.frac (3320170421171294001615383) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P02AtanH4_exact : hsum (-q11EdgeS001G003082P02AtanDown ^ 2) 4 2 = q11EdgeS001G003082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G003082P02AtanDown = N3.frac (22049395983) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22049395983 : Int) * (22049395983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (486175863215136536289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P02AtanDown ^ 2) = (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) := pow_two q11EdgeS001G003082P02AtanDown
  have hBridge8 : (q11EdgeS001G003082P02AtanDown ^ 2) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P02AtanDown ^ 2)) = N3.frac (-486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P02AtanH4 = N3.frac (3320170421171294001615383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_90f40fa8cecf537d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-486175863215136536289 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-486175863215136536289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH5) = N3.frac (-486175863215136536289) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-486175863215136536289 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320170421171294001615383 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH5)) = N3.frac (3320170421171294001615383) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320170421171294001615383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320170421171294001615383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH5)) = q11EdgeS001G003082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P02AtanDown ^ 2) 4 1 q11EdgeS001G003082P02AtanH5 q11EdgeS001G003082P02AtanH4 q11EdgeS001G003082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_739ef23532db4b73 : q11EdgeS001G003082P02AtanH3 = N3.frac (1003526897104580176145640605480250241115031297095) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P02AtanH3_exact : hsum (-q11EdgeS001G003082P02AtanDown ^ 2) 3 3 = q11EdgeS001G003082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G003082P02AtanDown = N3.frac (22049395983) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22049395983 : Int) * (22049395983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (486175863215136536289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P02AtanDown ^ 2) = (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) := pow_two q11EdgeS001G003082P02AtanDown
  have hBridge8 : (q11EdgeS001G003082P02AtanDown ^ 2) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P02AtanDown ^ 2)) = N3.frac (-486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P02AtanH3 = N3.frac (1003526897104580176145640605480250241115031297095) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_739ef23532db4b73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P02AtanH4 = N3.frac (3320170421171294001615383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_90f40fa8cecf537d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-486175863215136536289 : Int) * (3320170421171294001615383 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-179354080059368588484673858884904985488903743 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH4) = N3.frac (-179354080059368588484673858884904985488903743) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-179354080059368588484673858884904985488903743 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003526897104580176145640605480250241115031297095 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH4)) = N3.frac (1003526897104580176145640605480250241115031297095) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003526897104580176145640605480250241115031297095 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003526897104580176145640605480250241115031297095 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH4)) = q11EdgeS001G003082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P02AtanDown ^ 2) 3 2 q11EdgeS001G003082P02AtanH4 q11EdgeS001G003082P02AtanH3 q11EdgeS001G003082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aa83516d40daa1e2 : q11EdgeS001G003082P02AtanH2 = N3.frac (2123298422034196512684373675995570490291441002371440979247778214891280893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P02AtanH2_exact : hsum (-q11EdgeS001G003082P02AtanDown ^ 2) 2 4 = q11EdgeS001G003082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G003082P02AtanDown = N3.frac (22049395983) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22049395983 : Int) * (22049395983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (486175863215136536289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P02AtanDown ^ 2) = (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) := pow_two q11EdgeS001G003082P02AtanDown
  have hBridge8 : (q11EdgeS001G003082P02AtanDown ^ 2) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P02AtanDown ^ 2)) = N3.frac (-486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P02AtanH2 = N3.frac (2123298422034196512684373675995570490291441002371440979247778214891280893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aa83516d40daa1e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P02AtanH3 = N3.frac (1003526897104580176145640605480250241115031297095) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_739ef23532db4b73
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-486175863215136536289 : Int) * (1003526897104580176145640605480250241115031297095 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-487890555459426769106225917150669812700112211407615948455849207780455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH3) = N3.frac (-487890555459426769106225917150669812700112211407615948455849207780455) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-487890555459426769106225917150669812700112211407615948455849207780455 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123298422034196512684373675995570490291441002371440979247778214891280893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH3)) = N3.frac (2123298422034196512684373675995570490291441002371440979247778214891280893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123298422034196512684373675995570490291441002371440979247778214891280893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123298422034196512684373675995570490291441002371440979247778214891280893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH3)) = q11EdgeS001G003082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P02AtanDown ^ 2) 2 3 q11EdgeS001G003082P02AtanH3 q11EdgeS001G003082P02AtanH2 q11EdgeS001G003082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_58b7599abf6404ef : q11EdgeS001G003082P02AtanH1 = N3.frac (3209227363910843740282617356272677861231392102585946742351071623878645546655250650129890565578729) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P02AtanH1_exact : hsum (-q11EdgeS001G003082P02AtanDown ^ 2) 1 5 = q11EdgeS001G003082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G003082P02AtanDown = N3.frac (22049395983) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22049395983 : Int) * (22049395983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (486175863215136536289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P02AtanDown ^ 2) = (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) := pow_two q11EdgeS001G003082P02AtanDown
  have hBridge8 : (q11EdgeS001G003082P02AtanDown ^ 2) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P02AtanDown ^ 2)) = N3.frac (-486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P02AtanH1 = N3.frac (3209227363910843740282617356272677861231392102585946742351071623878645546655250650129890565578729) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_58b7599abf6404ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P02AtanH2 = N3.frac (2123298422034196512684373675995570490291441002371440979247778214891280893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aa83516d40daa1e2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-486175863215136536289 : Int) * (2123298422034196512684373675995570490291441002371440979247778214891280893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1032296443195812773090252173791707873443831829829362484032139711746529273180267351026586826077 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH2) = N3.frac (-1032296443195812773090252173791707873443831829829362484032139711746529273180267351026586826077) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1032296443195812773090252173791707873443831829829362484032139711746529273180267351026586826077 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3209227363910843740282617356272677861231392102585946742351071623878645546655250650129890565578729 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH2)) = N3.frac (3209227363910843740282617356272677861231392102585946742351071623878645546655250650129890565578729) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3209227363910843740282617356272677861231392102585946742351071623878645546655250650129890565578729 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3209227363910843740282617356272677861231392102585946742351071623878645546655250650129890565578729 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH2)) = q11EdgeS001G003082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P02AtanDown ^ 2) 1 4 q11EdgeS001G003082P02AtanH2 q11EdgeS001G003082P02AtanH1 q11EdgeS001G003082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c283a405bdece004 : q11EdgeS001G003082P02AtanH0 = N3.frac (970345349717858970600646979267413121683001834124055898737433102668017502929856326253618061793071035819394195692561614013) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P02AtanH0_exact : hsum (-q11EdgeS001G003082P02AtanDown ^ 2) 0 6 = q11EdgeS001G003082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G003082P02AtanDown = N3.frac (22049395983) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22049395983 : Int) * (22049395983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (486175863215136536289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P02AtanDown ^ 2) = (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) := pow_two q11EdgeS001G003082P02AtanDown
  have hBridge8 : (q11EdgeS001G003082P02AtanDown ^ 2) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P02AtanDown ^ 2)) = N3.frac (-486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P02AtanH0 = N3.frac (970345349717858970600646979267413121683001834124055898737433102668017502929856326253618061793071035819394195692561614013) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c283a405bdece004
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P02AtanH1 = N3.frac (3209227363910843740282617356272677861231392102585946742351071623878645546655250650129890565578729) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_58b7599abf6404ef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-486175863215136536289 : Int) * (3209227363910843740282617356272677861231392102585946742351071623878645546655250650129890565578729 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-520082961300997189908568800125522474162941500212707160812846812597081519834943211629458727293285570081117988598332227 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH1) = N3.frac (-520082961300997189908568800125522474162941500212707160812846812597081519834943211629458727293285570081117988598332227) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-520082961300997189908568800125522474162941500212707160812846812597081519834943211629458727293285570081117988598332227 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970345349717858970600646979267413121683001834124055898737433102668017502929856326253618061793071035819394195692561614013 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH1)) = N3.frac (970345349717858970600646979267413121683001834124055898737433102668017502929856326253618061793071035819394195692561614013) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970345349717858970600646979267413121683001834124055898737433102668017502929856326253618061793071035819394195692561614013 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970345349717858970600646979267413121683001834124055898737433102668017502929856326253618061793071035819394195692561614013 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P02AtanDown ^ 2)) * q11EdgeS001G003082P02AtanH1)) = q11EdgeS001G003082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P02AtanDown ^ 2) 0 5 q11EdgeS001G003082P02AtanH1 q11EdgeS001G003082P02AtanH0 q11EdgeS001G003082P02AtanH1_exact hBridge33
theorem q11EdgeS001G003082P02AtanP0_exact : (q11EdgeS001G003082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G003082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_06c66c25b6c46536 : q11EdgeS001G003082P02AtanP1 = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P02AtanP1_exact : (q11EdgeS001G003082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G003082P02AtanP1 = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_06c66c25b6c46536
  have hBridge2 : q11EdgeS001G003082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P02AtanDown = N3.frac (22049395983) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22049395983 : Int) * (22049395983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (486175863215136536289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P02AtanDown ^ 2) = (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) := pow_two q11EdgeS001G003082P02AtanDown
  have hBridge10 : (q11EdgeS001G003082P02AtanDown ^ 2) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (486175863215136536289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (486175863215136536289 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P02AtanP0 * (q11EdgeS001G003082P02AtanDown ^ 2)) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (486175863215136536289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (486175863215136536289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P02AtanP0 * (q11EdgeS001G003082P02AtanDown ^ 2)) = q11EdgeS001G003082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P02AtanDown ^ 2) 0 q11EdgeS001G003082P02AtanP0 q11EdgeS001G003082P02AtanP1 q11EdgeS001G003082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eaf69792fc968d0d : q11EdgeS001G003082P02AtanP2 = N3.frac (236366969972983151432554514060428213891521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P02AtanP2_exact : (q11EdgeS001G003082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G003082P02AtanP2 = N3.frac (236366969972983151432554514060428213891521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eaf69792fc968d0d
  have hBridge2 : q11EdgeS001G003082P02AtanP1 = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_06c66c25b6c46536
  have hBridge3 : q11EdgeS001G003082P02AtanDown = N3.frac (22049395983) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22049395983 : Int) * (22049395983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (486175863215136536289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P02AtanDown ^ 2) = (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) := pow_two q11EdgeS001G003082P02AtanDown
  have hBridge10 : (q11EdgeS001G003082P02AtanDown ^ 2) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (486175863215136536289 : Int) * (486175863215136536289 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (236366969972983151432554514060428213891521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P02AtanP1 * (q11EdgeS001G003082P02AtanDown ^ 2)) = N3.frac (236366969972983151432554514060428213891521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (236366969972983151432554514060428213891521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (236366969972983151432554514060428213891521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P02AtanP1 * (q11EdgeS001G003082P02AtanDown ^ 2)) = q11EdgeS001G003082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P02AtanDown ^ 2) 1 q11EdgeS001G003082P02AtanP1 q11EdgeS001G003082P02AtanP2 q11EdgeS001G003082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_40a618762203d5e2 : q11EdgeS001G003082P02AtanP3 = N3.frac (114915915662161341545295540275629667588390885734375661525905569) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P02AtanP3_exact : (q11EdgeS001G003082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G003082P02AtanP3 = N3.frac (114915915662161341545295540275629667588390885734375661525905569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_40a618762203d5e2
  have hBridge2 : q11EdgeS001G003082P02AtanP2 = N3.frac (236366969972983151432554514060428213891521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eaf69792fc968d0d
  have hBridge3 : q11EdgeS001G003082P02AtanDown = N3.frac (22049395983) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22049395983 : Int) * (22049395983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (486175863215136536289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P02AtanDown ^ 2) = (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) := pow_two q11EdgeS001G003082P02AtanDown
  have hBridge10 : (q11EdgeS001G003082P02AtanDown ^ 2) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (236366969972983151432554514060428213891521 : Int) * (486175863215136536289 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (114915915662161341545295540275629667588390885734375661525905569 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P02AtanP2 * (q11EdgeS001G003082P02AtanDown ^ 2)) = N3.frac (114915915662161341545295540275629667588390885734375661525905569) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114915915662161341545295540275629667588390885734375661525905569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (114915915662161341545295540275629667588390885734375661525905569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P02AtanP2 * (q11EdgeS001G003082P02AtanDown ^ 2)) = q11EdgeS001G003082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P02AtanDown ^ 2) 2 q11EdgeS001G003082P02AtanP2 q11EdgeS001G003082P02AtanP3 q11EdgeS001G003082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3827dfcdef2e9cbb : q11EdgeS001G003082P02AtanP4 = N3.frac (55869344494209118731058049803087908845926930696699338912463398785707411558755693441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P02AtanP4_exact : (q11EdgeS001G003082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G003082P02AtanP4 = N3.frac (55869344494209118731058049803087908845926930696699338912463398785707411558755693441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3827dfcdef2e9cbb
  have hBridge2 : q11EdgeS001G003082P02AtanP3 = N3.frac (114915915662161341545295540275629667588390885734375661525905569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_40a618762203d5e2
  have hBridge3 : q11EdgeS001G003082P02AtanDown = N3.frac (22049395983) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22049395983 : Int) * (22049395983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (486175863215136536289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P02AtanDown ^ 2) = (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) := pow_two q11EdgeS001G003082P02AtanDown
  have hBridge10 : (q11EdgeS001G003082P02AtanDown ^ 2) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114915915662161341545295540275629667588390885734375661525905569 : Int) * (486175863215136536289 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (55869344494209118731058049803087908845926930696699338912463398785707411558755693441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P02AtanP3 * (q11EdgeS001G003082P02AtanDown ^ 2)) = N3.frac (55869344494209118731058049803087908845926930696699338912463398785707411558755693441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55869344494209118731058049803087908845926930696699338912463398785707411558755693441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (55869344494209118731058049803087908845926930696699338912463398785707411558755693441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P02AtanP3 * (q11EdgeS001G003082P02AtanDown ^ 2)) = q11EdgeS001G003082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P02AtanDown ^ 2) 3 q11EdgeS001G003082P02AtanP3 q11EdgeS001G003082P02AtanP4 q11EdgeS001G003082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d642d7511fc94908 : q11EdgeS001G003082P02AtanP5 = N3.frac (27162326786735954060762674688352223910861450772097875582969219739017944667319845546188116880655055780449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P02AtanP5_exact : (q11EdgeS001G003082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G003082P02AtanP5 = N3.frac (27162326786735954060762674688352223910861450772097875582969219739017944667319845546188116880655055780449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d642d7511fc94908
  have hBridge2 : q11EdgeS001G003082P02AtanP4 = N3.frac (55869344494209118731058049803087908845926930696699338912463398785707411558755693441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3827dfcdef2e9cbb
  have hBridge3 : q11EdgeS001G003082P02AtanDown = N3.frac (22049395983) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22049395983 : Int) * (22049395983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (486175863215136536289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P02AtanDown ^ 2) = (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) := pow_two q11EdgeS001G003082P02AtanDown
  have hBridge10 : (q11EdgeS001G003082P02AtanDown ^ 2) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55869344494209118731058049803087908845926930696699338912463398785707411558755693441 : Int) * (486175863215136536289 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (27162326786735954060762674688352223910861450772097875582969219739017944667319845546188116880655055780449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P02AtanP4 * (q11EdgeS001G003082P02AtanDown ^ 2)) = N3.frac (27162326786735954060762674688352223910861450772097875582969219739017944667319845546188116880655055780449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27162326786735954060762674688352223910861450772097875582969219739017944667319845546188116880655055780449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (27162326786735954060762674688352223910861450772097875582969219739017944667319845546188116880655055780449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P02AtanP4 * (q11EdgeS001G003082P02AtanDown ^ 2)) = q11EdgeS001G003082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P02AtanDown ^ 2) 4 q11EdgeS001G003082P02AtanP4 q11EdgeS001G003082P02AtanP5 q11EdgeS001G003082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_115d4fa0c5378588 : q11EdgeS001G003082P02AtanP6 = N3.frac (13205667672472978321067944149452204581939690887569598987299310188068948593873722967587764068514714582288550992488885505213761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P02AtanP6_exact : (q11EdgeS001G003082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G003082P02AtanP6 = N3.frac (13205667672472978321067944149452204581939690887569598987299310188068948593873722967587764068514714582288550992488885505213761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_115d4fa0c5378588
  have hBridge2 : q11EdgeS001G003082P02AtanP5 = N3.frac (27162326786735954060762674688352223910861450772097875582969219739017944667319845546188116880655055780449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d642d7511fc94908
  have hBridge3 : q11EdgeS001G003082P02AtanDown = N3.frac (22049395983) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22049395983 : Int) * (22049395983 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (486175863215136536289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P02AtanDown ^ 2) = (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanDown) := pow_two q11EdgeS001G003082P02AtanDown
  have hBridge10 : (q11EdgeS001G003082P02AtanDown ^ 2) = N3.frac (486175863215136536289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27162326786735954060762674688352223910861450772097875582969219739017944667319845546188116880655055780449 : Int) * (486175863215136536289 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (13205667672472978321067944149452204581939690887569598987299310188068948593873722967587764068514714582288550992488885505213761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P02AtanP5 * (q11EdgeS001G003082P02AtanDown ^ 2)) = N3.frac (13205667672472978321067944149452204581939690887569598987299310188068948593873722967587764068514714582288550992488885505213761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13205667672472978321067944149452204581939690887569598987299310188068948593873722967587764068514714582288550992488885505213761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (13205667672472978321067944149452204581939690887569598987299310188068948593873722967587764068514714582288550992488885505213761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P02AtanP5 * (q11EdgeS001G003082P02AtanDown ^ 2)) = q11EdgeS001G003082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P02AtanDown ^ 2) 5 q11EdgeS001G003082P02AtanP5 q11EdgeS001G003082P02AtanP6 q11EdgeS001G003082P02AtanP5_exact hBridge19
def q11EdgeS001G003082P02AtanSeries : QI := ⟨((84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833 : Rat) / (5005 * 2 ^ 507)), ((84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G003082P02AtanShifted : QI := ⟨((84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833 : Rat) / (5005 * 2 ^ 507)), ((84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G003082P02AtanPositive : QI := ⟨((61225866529887286280676425391789285601791050175428987080743309157788930480439548159041637119538862088942221353167211000374318912943774056735391278319558708734852890983469 : Rat) / (95462799072265625 * 2 ^ 507)), ((61225866529923664563303807760075434846465778016105305260243427151457625757263717092566176301196085171155760764400035519745361327628237381820415133431295640364575904662483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G003082P02AtanValue : QI := ⟨((210379207187 : Rat) / 137438953472), ((841516828749 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0e33ada2e0855d57 : q11EdgeS001G003082P02AtanSeries.lo = N3.frac (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a3fe6472633f294 : q11EdgeS001G003082P02AtanSeries.hi = N3.frac (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P02AtanSeries_exact : atser q11EdgeS001G003082P02AtanRatio = q11EdgeS001G003082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G003082P02AtanRatio q11EdgeS001G003082P02AtanDown q11EdgeS001G003082P02AtanUp q11EdgeS001G003082P02AtanH0 q11EdgeS001G003082P02AtanP6 q11EdgeS001G003082P02AtanSeries
    q11EdgeS001G003082P02AtanDown_exact q11EdgeS001G003082P02AtanUp_exact q11EdgeS001G003082P02AtanH0_exact q11EdgeS001G003082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P02AtanDown = N3.frac (22049395983) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G003082P02AtanUp = N3.frac (44098791967) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082P02AtanH0 = N3.frac (970345349717858970600646979267413121683001834124055898737433102668017502929856326253618061793071035819394195692561614013) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c283a405bdece004
  have hBridge7 : q11EdgeS001G003082P02AtanP6 = N3.frac (13205667672472978321067944149452204581939690887569598987299310188068948593873722967587764068514714582288550992488885505213761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_115d4fa0c5378588
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (22049395983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22049395983 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G003082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (22049395983 : Int) * (970345349717858970600646979267413121683001834124055898737433102668017502929856326253618061793071035819394195692561614013 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (21395528856191689769722420601859983168038670840716590457288612225699411711675264810863663530916386274429799491997083954998238709779 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanH0) = N3.frac (21395528856191689769722420601859983168038670840716590457288612225699411711675264810863663530916386274429799491997083954998238709779) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22049395983 : Int) * (13205667672472978321067944149452204581939690887569598987299310188068948593873722967587764068514714582288550992488885505213761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (291176995730258647868601611998999791359515214604638820543478278079478449652792765610784484252260084487104699200675095230807227349722063 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanP6) = N3.frac (291176995730258647868601611998999791359515214604638820543478278079478449652792765610784484252260084487104699200675095230807227349722063) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (291176995730258647868601611998999791359515214604638820543478278079478449652792765610784484252260084487104699200675095230807227349722063 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (291176995730258647868601611998999791359515214604638820543478278079478449652792765610784484252260084487104699200675095230807227349722063 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanP6) / (13 : Rat)) = N3.frac (291176995730258647868601611998999791359515214604638820543478278079478449652792765610784484252260084487104699200675095230807227349722063) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((21395528856191689769722420601859983168038670840716590457288612225699411711675264810863663530916386274429799491997083954998238709779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (291176995730258647868601611998999791359515214604638820543478278079478449652792765610784484252260084487104699200675095230807227349722063 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanH0) - ((q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanP6) / (13 : Rat))) = N3.frac (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((21395528856191689769722420601859983168038670840716590457288612225699411711675264810863663530916386274429799491997083954998238709779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (291176995730258647868601611998999791359515214604638820543478278079478449652792765610784484252260084487104699200675095230807227349722063 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (84063223590319961174304473401370235892872730451200175866996622735887685133769639588641021622017440600009031144652236865307782613657123049980200842547403343 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanH0) + ((q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanP6) / (13 : Rat))) = N3.frac (84063223590319961174304473401370235892872730451200175866996622735887685133769639588641021622017440600009031144652236865307782613657123049980200842547403343) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44098791967 : Int) * 549755813888 - (22049395983 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G003082P02AtanUp - q11EdgeS001G003082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((84063223590319961174304473401370235892872730451200175866996622735887685133769639588641021622017440600009031144652236865307782613657123049980200842547403343 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanH0) + ((q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P02AtanUp - q11EdgeS001G003082P02AtanDown)) = N3.frac (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G003082P02AtanSeries.lo = N3.frac (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e33ada2e0855d57
  have hBridge52 : q11EdgeS001G003082P02AtanSeries.hi = N3.frac (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a3fe6472633f294
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanH0) - ((q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanP6) / (13 : Rat))) = q11EdgeS001G003082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanH0) + ((q11EdgeS001G003082P02AtanDown * q11EdgeS001G003082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P02AtanUp - q11EdgeS001G003082P02AtanDown)) = q11EdgeS001G003082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4bfd2d7d488c7d45 : q11EdgeS001G003082P02AtanShifted.lo = N3.frac (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c346ec8b9d1c3bc : q11EdgeS001G003082P02AtanShifted.hi = N3.frac (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P02AtanShifted_exact : atanS q11EdgeS001G003082P02AtanReduced = q11EdgeS001G003082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G003082P02AtanReduced q11EdgeS001G003082P02AtanRatio q11EdgeS001G003082P02AtanIndex q11EdgeS001G003082P02AtanSeries q11EdgeS001G003082P02AtanShifted
    q11EdgeS001G003082P02AtanIndex_exact q11EdgeS001G003082P02AtanRatio_exact q11EdgeS001G003082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P02AtanSeries.lo = N3.frac (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e33ada2e0855d57
  have hBridge5 : q11EdgeS001G003082P02AtanSeries.hi = N3.frac (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a3fe6472633f294
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G003082P02AtanSeries.lo) = N3.frac (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G003082P02AtanSeries.hi) = N3.frac (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G003082P02AtanShifted.lo = N3.frac (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4bfd2d7d488c7d45
  have hBridge17 : q11EdgeS001G003082P02AtanShifted.hi = N3.frac (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c346ec8b9d1c3bc
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G003082P02AtanSeries.lo) = q11EdgeS001G003082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G003082P02AtanSeries.hi) = q11EdgeS001G003082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G003082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7c6b9c29d0ef2d7a : q11EdgeS001G003082P02AtanPositive.lo = N3.frac (61225866529887286280676425391789285601791050175428987080743309157788930480439548159041637119538862088942221353167211000374318912943774056735391278319558708734852890983469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b271db12b6ab3e1 : q11EdgeS001G003082P02AtanPositive.hi = N3.frac (61225866529923664563303807760075434846465778016105305260243427151457625757263717092566176301196085171155760764400035519745361327628237381820415133431295640364575904662483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G003082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P02AtanPositive_exact : atanP q11EdgeS001G003082P02AtanMagnitude = q11EdgeS001G003082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G003082P02AtanMagnitude q11EdgeS001G003082P02AtanReduced q11EdgeS001G003082P02AtanShifted q11EdgeS001G003082P02AtanPositive
    q11EdgeS001G003082P02AtanReduced_exact q11EdgeS001G003082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P02AtanMagnitude = N3.frac (595523651438055001061) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (1 : Int) * 23885034912500000000 < (595523651438055001061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 571638616525555001060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G003082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G003082P02AtanShifted.lo = N3.frac (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4bfd2d7d488c7d45
  have hBridge24 : q11EdgeS001G003082P02AtanShifted.hi = N3.frac (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c346ec8b9d1c3bc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (84063223592227230643827366604259016915225610988342721485165345954887939111177474739128439459993775078260102594317145775251952553548690081019609761975867983 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61225866529887286280676425391789285601791050175428987080743309157788930480439548159041637119538862088942221353167211000374318912943774056735391278319558708734852890983469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P02AtanShifted.hi) = N3.frac (61225866529887286280676425391789285601791050175428987080743309157788930480439548159041637119538862088942221353167211000374318912943774056735391278319558708734852890983469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (84063223590319960950098186689071077034049489211970336520169907490315793315291365467442615389367011079704978270411971810237164229137299722258635783261414833 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61225866529923664563303807760075434846465778016105305260243427151457625757263717092566176301196085171155760764400035519745361327628237381820415133431295640364575904662483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P02AtanShifted.lo) = N3.frac (61225866529923664563303807760075434846465778016105305260243427151457625757263717092566176301196085171155760764400035519745361327628237381820415133431295640364575904662483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G003082P02AtanPositive.lo = N3.frac (61225866529887286280676425391789285601791050175428987080743309157788930480439548159041637119538862088942221353167211000374318912943774056735391278319558708734852890983469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c6b9c29d0ef2d7a
  have hBridge46 : q11EdgeS001G003082P02AtanPositive.hi = N3.frac (61225866529923664563303807760075434846465778016105305260243427151457625757263717092566176301196085171155760764400035519745361327628237381820415133431295640364575904662483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b271db12b6ab3e1
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61225866529887286280676425391789285601791050175428987080743309157788930480439548159041637119538862088942221353167211000374318912943774056735391278319558708734852890983469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61225866529887286280676425391789285601791050175428987080743309157788930480439548159041637119538862088942221353167211000374318912943774056735391278319558708734852890983469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P02AtanShifted.hi) = q11EdgeS001G003082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61225866529923664563303807760075434846465778016105305260243427151457625757263717092566176301196085171155760764400035519745361327628237381820415133431295640364575904662483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61225866529923664563303807760075434846465778016105305260243427151457625757263717092566176301196085171155760764400035519745361327628237381820415133431295640364575904662483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P02AtanShifted.lo) = q11EdgeS001G003082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G003082P02AtanValue_exact : atanI q11EdgeS001G003082P02AtanArgument = q11EdgeS001G003082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G003082P02AtanArgument q11EdgeS001G003082P02AtanMagnitude q11EdgeS001G003082P02AtanPositive q11EdgeS001G003082P02AtanValue
    q11EdgeS001G003082P02AtanMagnitude_exact q11EdgeS001G003082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P02AtanArgument = N3.frac (595523651438055001061) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (0 : Int) * 23885034912500000000 ≤ (595523651438055001061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595523651438055001061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G003082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P02AtanPositive.lo = N3.frac (61225866529887286280676425391789285601791050175428987080743309157788930480439548159041637119538862088942221353167211000374318912943774056735391278319558708734852890983469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c6b9c29d0ef2d7a
  have hBridge10 : q11EdgeS001G003082P02AtanPositive.hi = N3.frac (61225866529923664563303807760075434846465778016105305260243427151457625757263717092566176301196085171155760764400035519745361327628237381820415133431295640364575904662483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b271db12b6ab3e1
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1683033657496 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61225866529887286280676425391789285601791050175428987080743309157788930480439548159041637119538862088942221353167211000374318912943774056735391278319558708734852890983469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12245387771905145578495619073541049763690320020190108524302970138888955078309108840492074341591753884555081132383824004312236527231230528266713191265971749133473697234944 rfl
  have hInt13 : (61225866529887286280676425391789285601791050175428987080743309157788930480439548159041637119538862088942221353167211000374318912943774056735391278319558708734852890983469 : Int) * 1099511627776 < ((1683033657496 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27752952053583599683750509912352831478605318262147633837425236153399007936840784096985383695740156043521549370688534773522559295552354413705721575786828250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G003082P02AtanPositive.lo) = N3.frac (1683033657496) 1099511627776 := root129_rdn_cert (1683033657496 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1683033657498 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61225866529923664563303807760075434846465778016105305260243427151457625757263717092566176301196085171155760764400035519745361327628237381820415133431295640364575904662483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12245392693744970140515365454830076273198868014528055365309169721665903901135228367238928696828435227409996845131154314129316685655678119990930483105543023354471207927807 rfl
  have hInt17 : (61225866529923664563303807760075434846465778016105305260243427151457625757263717092566176301196085171155760764400035519745361327628237381820415133431295640364575904662483 : Int) * 1099511627776 ≤ (1683033657498 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27752947131743775121730763531063804969096770267809686996419036570622059114014664570238529340503474700666633657941204463705479137127906821981504283947256976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G003082P02AtanPositive.hi) = N3.frac (1683033657498) 1099511627776 := root129_rup_cert (1683033657498 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G003082P02AtanValue.lo = N3.frac (210379207187) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G003082P02AtanValue.hi = N3.frac (841516828749) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1683033657496 : Int) * 137438953472 = (210379207187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G003082P02AtanPositive.lo) = q11EdgeS001G003082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1683033657498 : Int) * 549755813888 = (841516828749 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G003082P02AtanPositive.hi) = q11EdgeS001G003082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G003082P02 : EV := ⟨⟨((-615503709577 : Rat) / 1099511627776), ((-307751854787 : Rat) / 549755813888)⟩, ⟨((177166213887 : Rat) / 274877906944), ((708664855549 : Rat) / 1099511627776)⟩, ⟨((210379207187 : Rat) / 137438953472), ((841516828749 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G003082P02AtU_exact : edge q11EdgeS001G003082P02U q11EdgeS001G003082Y = q11EdgeS001G003082P02 := by
  refine q11Edge082_exact q11EdgeS001G003082P02U q11EdgeS001G003082Y q11EdgeS001G003082P02LogArgument q11EdgeS001G003082P02AtanArgument q11EdgeS001G003082P02LogValue q11EdgeS001G003082P02AtanValue q11EdgeS001G003082P02
    q11EdgeS001G003082P02LogArgument_exact q11EdgeS001G003082P02AtanArgument_exact q11EdgeS001G003082P02LogValue_exact q11EdgeS001G003082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P02U = N3.frac (595523651438055001061) (312848121442548445000) := rfl
  have hBridge5 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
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
  have hInt17 : 0 < (312848121442548445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312848121442548444999 rfl
  have hInt18 : (0 : Int) * 312848121442548445000 ≤ (595523651438055001061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595523651438055001061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G003082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62569624288509689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62569624288509688 rfl
  have hInt22 : (0 : Int) * 62569624288509689 ≤ (4777006982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4777006982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G003082P02LogValue.lo = N3.frac (177166213887) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G003082P02LogValue.hi = N3.frac (708664855549) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (177166213887 : Int) * (274877906944 : Int) = (177166213887 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P02LogValue.lo) = N3.frac (177166213887) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (708664855549 : Int) * (1099511627776 : Int) = (708664855549 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P02LogValue.hi) = N3.frac (708664855549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G003082P02AtanValue.lo = N3.frac (210379207187) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G003082P02AtanValue.hi = N3.frac (841516828749) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((177166213887 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-97711693057 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P02LogValue.lo) - (1 : Rat)) = N3.frac (-97711693057) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85995036813490042506921902080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (595523651438055001061 : Int) * (-97711693057 : Int) * (85995036813490042506921902080000 : Int) = (-58189624237499086912756241333477 : Int) * 312848121442548445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P02LogValue.lo) - (1 : Rat))) = N3.frac (-58189624237499086912756241333477) (85995036813490042506921902080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268734490042156382834130944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4777006982500000 : Int) * (210379207187 : Int) * (268734490042156382834130944 : Int) = (31405716928284786975859375 : Int) * 62569624288509689 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G003082Y * q11EdgeS001G003082P02AtanValue.lo) = N3.frac (31405716928284786975859375) (268734490042156382834130944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85995036813490042506921902080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268734490042156382834130944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85995036813490042506921902080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-58189624237499086912756241333477 : Int) * 268734490042156382834130944 + (31405716928284786975859375 : Int) * 85995036813490042506921902080000) * (85995036813490042506921902080000 : Int) = (-48139794820447955080481241333477 : Int) * 85995036813490042506921902080000 * 268734490042156382834130944 := rfl
  have hBridge57 : ((q11EdgeS001G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P02AtanValue.lo)) = N3.frac (-48139794820447955080481241333477) (85995036813490042506921902080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((708664855549 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390846772227 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P02LogValue.hi) - (1 : Rat)) = N3.frac (-390846772227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (595523651438055001061 : Int) * (-390846772227 : Int) * (343980147253960170027687608320000 : Int) = (-232758496949400823999586910332847 : Int) * 312848121442548445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P02LogValue.hi) - (1 : Rat))) = N3.frac (-232758496949400823999586910332847) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074937960168625531336523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4777006982500000 : Int) * (841516828749 : Int) * (1074937960168625531336523776 : Int) = (125622867713288429371640625 : Int) * 62569624288509689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G003082Y * q11EdgeS001G003082P02AtanValue.hi) = N3.frac (125622867713288429371640625) (1074937960168625531336523776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074937960168625531336523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343980147253960170027687608320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-232758496949400823999586910332847 : Int) * 1074937960168625531336523776 + (125622867713288429371640625 : Int) * 343980147253960170027687608320000) * (343980147253960170027687608320000 : Int) = (-192559179281148526600661910332847 : Int) * 343980147253960170027687608320000 * 1074937960168625531336523776 := rfl
  have hBridge77 : ((q11EdgeS001G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P02AtanValue.hi)) = N3.frac (-192559179281148526600661910332847) (343980147253960170027687608320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85995036813490042506921902080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-615503709577 : Int) * 85995036813490042506921902080000 ≤ (-48139794820447955080481241333477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80413898931384686064363108302848 rfl
  have hInt80 : (-48139794820447955080481241333477 : Int) * 1099511627776 < ((-615503709577 : Int)+1) * 85995036813490042506921902080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5581137882105356442558793777151 rfl
  have hBridge81 : (rdn ((q11EdgeS001G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P02AtanValue.lo))) = N3.frac (-615503709577) 1099511627776 := root129_rdn_cert (-615503709577 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343980147253960170027687608320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-615503709574 : Int)-1) * 343980147253960170027687608320000 < (-192559179281148526600661910332847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341004227821640431109274733641727 rfl
  have hInt84 : (-192559179281148526600661910332847 : Int) * 1099511627776 ≤ (-615503709574 : Int) * 343980147253960170027687608320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2975919432319738918412874678272 rfl
  have hBridge85 : (rup ((q11EdgeS001G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P02AtanValue.hi))) = N3.frac (-615503709574) 1099511627776 := root129_rup_cert (-615503709574 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G003082P02.g.lo = N3.frac (-615503709577) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-615503709577 : Int) * 1099511627776 = (-615503709577 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P02AtanValue.lo))) = q11EdgeS001G003082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G003082P02.g.hi = N3.frac (-307751854787) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-615503709574 : Int) * 549755813888 = (-307751854787 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P02AtanValue.hi))) = q11EdgeS001G003082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G003082P02.l.lo = N3.frac (177166213887) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (177166213887 : Int) * 274877906944 = (177166213887 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P02LogValue.lo) = q11EdgeS001G003082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G003082P02.l.hi = N3.frac (708664855549) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (708664855549 : Int) * 1099511627776 = (708664855549 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P02LogValue.hi) = q11EdgeS001G003082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G003082P02.a.lo = N3.frac (210379207187) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (210379207187 : Int) * 137438953472 = (210379207187 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G003082P02AtanValue.lo = q11EdgeS001G003082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G003082P02.a.hi = N3.frac (841516828749) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (841516828749 : Int) * 549755813888 = (841516828749 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G003082P02AtanValue.hi = q11EdgeS001G003082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G003082P02_exact : edge (q11EdgeS001G003082X - pinnedEdge 2) q11EdgeS001G003082Y = q11EdgeS001G003082P02 := by
  rw [q11EdgeS001G003082P02U_exact]
  exact q11EdgeS001G003082P02AtU_exact

end Li2Lean.P0.Q11Data
end
