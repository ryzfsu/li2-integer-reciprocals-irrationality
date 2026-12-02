/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G023.Coordinates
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
def q11EdgeS004G023082E2U : Rat := ((13703353450259854001 : Rat) / 365191213166096245000)
def q11EdgeS004G023082E2LogArgument : Rat := ((86537154072134410646348516831001835708001 : Rat) / 133364622173725147400178332603100025000000)
def q11EdgeS004G023082E2AtanArgument : Rat := ((13703353450259854001 : Rat) / 293852636837500000000)
theorem q11EdgeS004G023082E2U_exact : q11EdgeS004G023082X - 2 = q11EdgeS004G023082E2U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744085779782452344001 : Int) * 1 - (2 : Int) * 365191213166096245000) * (365191213166096245000 : Int) = (13703353450259854001 : Int) * 365191213166096245000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082X - (2 : Rat)) = N3.frac (13703353450259854001) (365191213166096245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082E2U = N3.frac (13703353450259854001) (365191213166096245000) := rfl
  have hInt9 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13703353450259854001 : Int) * 365191213166096245000 = (13703353450259854001 : Int) * 365191213166096245000 := rfl
  have hBridge12 : (q11EdgeS004G023082X - (2 : Rat)) = q11EdgeS004G023082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G023082E2LogArgument_exact : q11EdgeS004G023082E2U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082E2LogArgument := by
  have hBridge1 : q11EdgeS004G023082E2U = N3.frac (13703353450259854001) (365191213166096245000) := rfl
  have hInt2 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13703353450259854001 : Int) * (13703353450259854001 : Int) * (133364622173725147400178332603100025000000 : Int) = (187781895782748644942266831001835708001 : Int) * 365191213166096245000 * 365191213166096245000 := rfl
  have hBridge6 : (q11EdgeS004G023082E2U * q11EdgeS004G023082E2U) = N3.frac (187781895782748644942266831001835708001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E2U ^ 2) = (q11EdgeS004G023082E2U * q11EdgeS004G023082E2U) := pow_two q11EdgeS004G023082E2U
  have hBridge8 : (q11EdgeS004G023082E2U ^ 2) = N3.frac (187781895782748644942266831001835708001) (133364622173725147400178332603100025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt10 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58770527367500000 : Int) * (58770527367500000 : Int) * (5334584886949005896007133304124001 : Int) = (3453974887054066480056250000000000 : Int) * 73038242633219249 * 73038242633219249 := rfl
  have hBridge14 : (q11EdgeS004G023082Y * q11EdgeS004G023082Y) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G023082Y ^ 2) = (q11EdgeS004G023082Y * q11EdgeS004G023082Y) := pow_two q11EdgeS004G023082Y
  have hBridge16 : (q11EdgeS004G023082Y ^ 2) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := hBridge15.trans hBridge14
  have hInt17 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((187781895782748644942266831001835708001 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 133364622173725147400178332603100025000000) * (133364622173725147400178332603100025000000 : Int) = (86537154072134410646348516831001835708001 : Int) * 133364622173725147400178332603100025000000 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082E2U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (86537154072134410646348516831001835708001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082E2LogArgument = N3.frac (86537154072134410646348516831001835708001) (133364622173725147400178332603100025000000) := rfl
  have hInt23 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86537154072134410646348516831001835708001 : Int) * 133364622173725147400178332603100025000000 = (86537154072134410646348516831001835708001 : Int) * 133364622173725147400178332603100025000000 := rfl
  have hBridge26 : ((q11EdgeS004G023082E2U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082E2AtanArgument_exact : q11EdgeS004G023082E2U / q11EdgeS004G023082Y = q11EdgeS004G023082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G023082E2U = N3.frac (13703353450259854001) (365191213166096245000) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13703353450259854001 : Int) * 73038242633219249 * (293852636837500000000 : Int) = (13703353450259854001 : Int) * 365191213166096245000 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082E2U / q11EdgeS004G023082Y) = N3.frac (13703353450259854001) (293852636837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082E2AtanArgument = N3.frac (13703353450259854001) (293852636837500000000) := rfl
  have hInt10 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13703353450259854001 : Int) * 293852636837500000000 = (13703353450259854001 : Int) * 293852636837500000000 := rfl
  have hBridge13 : (q11EdgeS004G023082E2U / q11EdgeS004G023082Y) = q11EdgeS004G023082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082E2LogK : Int := -1
def q11EdgeS004G023082E2LogDown : Rat := ((356723565763 : Rat) / 274877906944)
def q11EdgeS004G023082E2LogUp : Rat := ((1426894263053 : Rat) / 1099511627776)
def q11EdgeS004G023082E2LogY : Rat := ((81845658819 : Rat) / 631601472707)
theorem q11EdgeS004G023082E2LogK_exact : logRed q11EdgeS004G023082E2LogArgument = q11EdgeS004G023082E2LogK := by
  have hBridge1 : q11EdgeS004G023082E2LogArgument = N3.frac (86537154072134410646348516831001835708001) (133364622173725147400178332603100025000000) := rfl
  have hInt2 : (133364622173725147400178332603100025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (26297681425783712229614712052286678292001 : Int) * 86537154072134410646348516831001835708001 + (-17063944486855863136722201401029218013570 : Int) * 133364622173725147400178332603100025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082E2LogArgument.num = (86537154072134410646348516831001835708001 : Int) ∧ q11EdgeS004G023082E2LogArgument.den = (133364622173725147400178332603100025000000 : Nat) := N3.canonical hInt2 (26297681425783712229614712052286678292001) (-17063944486855863136722201401029218013570) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 86537154072134410646348516831001835708001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (86537154072134410646348516831001835708001 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 86537154072134410646348516831001835708001 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 133364622173725147400178332603100025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (133364622173725147400178332603100025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 133364622173725147400178332603100025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66682311086862573700089166301550012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86537154072134410646348516831001835708001 : Int) * 2 * (66682311086862573700089166301550012500000 : Int) = (86537154072134410646348516831001835708001 : Int) * 133364622173725147400178332603100025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G023082E2LogArgument / pow2z (-1 : Int)) = N3.frac (86537154072134410646348516831001835708001) (66682311086862573700089166301550012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (66682311086862573700089166301550012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66682311086862573700089166301550012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (86537154072134410646348516831001835708001 : Int) * 3 ≤ (4 : Int) * 66682311086862573700089166301550012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7117782131047062861311114713194542875997 rfl
  have hBridge43 : (q11EdgeS004G023082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (66682311086862573700089166301550012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66682311086862573700089166301550012499999 rfl
  have hInt46 : (2 : Int) * 66682311086862573700089166301550012500000 ≤ (86537154072134410646348516831001835708001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126246840042678084538867217889905482124003 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G023082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (135 : Int) - 136 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G023082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 86537154072134410646348516831001835708001 : Int) - (Nat.log2 133364622173725147400178332603100025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G023082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G023082E2LogDown_exact : rdn (q11EdgeS004G023082E2LogArgument / pow2z q11EdgeS004G023082E2LogK) = q11EdgeS004G023082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G023082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G023082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G023082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G023082E2LogArgument = N3.frac (86537154072134410646348516831001835708001) (133364622173725147400178332603100025000000) := rfl
  have hInt11 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66682311086862573700089166301550012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (86537154072134410646348516831001835708001 : Int) * 2 * (66682311086862573700089166301550012500000 : Int) = (86537154072134410646348516831001835708001 : Int) * 133364622173725147400178332603100025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082E2LogArgument / pow2z q11EdgeS004G023082E2LogK) = N3.frac (86537154072134410646348516831001835708001) (66682311086862573700089166301550012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (66682311086862573700089166301550012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1426894263052 : Int) * 66682311086862573700089166301550012500000 ≤ (86537154072134410646348516831001835708001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62031513840314194918883988639412787035776 rfl
  have hInt19 : (86537154072134410646348516831001835708001 : Int) * 1099511627776 < ((1426894263052 : Int)+1) * 66682311086862573700089166301550012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4650797246548378781205177662137225464223 rfl
  have hBridge20 : (rdn (q11EdgeS004G023082E2LogArgument / pow2z q11EdgeS004G023082E2LogK)) = N3.frac (1426894263052) 1099511627776 := root129_rdn_cert (1426894263052 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G023082E2LogDown = N3.frac (356723565763) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1426894263052 : Int) * 274877906944 = (356723565763 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G023082E2LogArgument / pow2z q11EdgeS004G023082E2LogK)) = q11EdgeS004G023082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G023082E2LogUp_exact : rup (q11EdgeS004G023082E2LogArgument / pow2z q11EdgeS004G023082E2LogK) = q11EdgeS004G023082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS004G023082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G023082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G023082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G023082E2LogArgument = N3.frac (86537154072134410646348516831001835708001) (133364622173725147400178332603100025000000) := rfl
  have hInt18 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66682311086862573700089166301550012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86537154072134410646348516831001835708001 : Int) * 2 * (66682311086862573700089166301550012500000 : Int) = (86537154072134410646348516831001835708001 : Int) * 133364622173725147400178332603100025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G023082E2LogArgument / pow2z q11EdgeS004G023082E2LogK) = N3.frac (86537154072134410646348516831001835708001) (66682311086862573700089166301550012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (66682311086862573700089166301550012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1426894263053 : Int)-1) * 66682311086862573700089166301550012500000 < (86537154072134410646348516831001835708001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62031513840314194918883988639412787035775 rfl
  have hInt26 : (86537154072134410646348516831001835708001 : Int) * 1099511627776 ≤ (1426894263053 : Int) * 66682311086862573700089166301550012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4650797246548378781205177662137225464224 rfl
  have hBridge27 : (rup (q11EdgeS004G023082E2LogArgument / pow2z q11EdgeS004G023082E2LogK)) = N3.frac (1426894263053) 1099511627776 := root129_rup_cert (1426894263053 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G023082E2LogUp = N3.frac (1426894263053) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1426894263053 : Int) * 1099511627776 = (1426894263053 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G023082E2LogArgument / pow2z q11EdgeS004G023082E2LogK)) = q11EdgeS004G023082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G023082E2LogY_exact : logCoordinate q11EdgeS004G023082E2LogDown = q11EdgeS004G023082E2LogY := by
  have hBridge1 : q11EdgeS004G023082E2LogDown = N3.frac (356723565763) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((356723565763 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (81845658819 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082E2LogDown - (1 : Rat)) = N3.frac (81845658819) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((356723565763 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (631601472707 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082E2LogDown + (1 : Rat)) = N3.frac (631601472707) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81845658819 : Int) * 274877906944 * (631601472707 : Int) = (81845658819 : Int) * 274877906944 * (631601472707 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082E2LogDown - (1 : Rat)) / (q11EdgeS004G023082E2LogDown + (1 : Rat))) = N3.frac (81845658819) (631601472707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082E2LogDown = ((q11EdgeS004G023082E2LogDown - (1 : Rat)) / (q11EdgeS004G023082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082E2LogDown = N3.frac (81845658819) (631601472707) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082E2LogY = N3.frac (81845658819) (631601472707) := rfl
  have hInt23 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81845658819 : Int) * 631601472707 = (81845658819 : Int) * 631601472707 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082E2LogDown = q11EdgeS004G023082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082E2LogH0 : Rat := ((3911477602896467807130680850998441619585545360214511223088525279542096116289308975602036279002792303561415217216043628268 : Rat) / 3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865)
def q11EdgeS004G023082E2LogH1 : Rat := ((9849454530401918186720816903612677219845197971401699350053893067404788515536403331086976925576769 : Rat) / 29250079856059295802387845830260419782995663169164040163414382722833387440533611992535180960909155)
def q11EdgeS004G023082E2LogH2 : Rat := ((4947613495545754092459876595612247403406199757957069297101188728311735648 : Rat) / 24441031649187522256889138331312531386382173053755194213434430908150203865)
def q11EdgeS004G023082E2LogH3 : Rat := ((1773689237070514847871854227545740807455370927975 : Rat) / 12253587634965159532667337392021932381426305123677)
def q11EdgeS004G023082E2LogH4 : Rat := ((4448413030389809297259188 : Rat) / 39493121612239475324877051)
def q11EdgeS004G023082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082E2LogP1 : Rat := ((6698711867516152474761 : Rat) / 398920420325651265907849)
def q11EdgeS004G023082E2LogP2 : Rat := ((44872740684001739104992270754775904742007121 : Rat) / 159137501752794279645030355740544576382159806801)
def q11EdgeS004G023082E2LogP3 : Rat := ((300589560547897322944605788568164029780799223433764677738434773081 : Rat) / 63483199088798759108802956704707873730862787152610894060868651709481049)
def q11EdgeS004G023082E2LogP4 : Rat := ((2013562856493664864670680833831238430180204953469685958787688359024747604999335614708641 : Rat) / 25324744464120602426309823229662701110818755990618216591700764262193409039423040686177645853601)
def q11EdgeS004G023082E2LogP5 : Rat := ((13488277402783836290756472167573098017215354599066529654821930205318591730177932554128327987435417244121109801 : Rat) / 10102557706266700744090198962600089194251275532936021637239084566253284553247458411225646951161155883272860065810814249)
def q11EdgeS004G023082E2LogP6 : Rat := ((90354083910378030758385393208180560135945338584333316779459429860033731310920986787839779184985738467180403333382433769187962232561 : Rat) / 4030116566548059598799621123809924443502130194352848564732494107119991404149212582897140614560601793902496303269181088825722228753156890140401)
theorem q11EdgeS004G023082E2LogH6_exact : hsum (q11EdgeS004G023082E2LogY ^ 2) 6 0 = q11EdgeS004G023082E2LogH6 := by
  have hBridge1 : q11EdgeS004G023082E2LogY = N3.frac (81845658819) (631601472707) := rfl
  have hInt2 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81845658819 : Int) * (81845658819 : Int) * (398920420325651265907849 : Int) = (6698711867516152474761 : Int) * 631601472707 * 631601472707 := rfl
  have hBridge6 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) = N3.frac (6698711867516152474761) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E2LogY ^ 2) = (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) := pow_two q11EdgeS004G023082E2LogY
  have hBridge8 : (q11EdgeS004G023082E2LogY ^ 2) = N3.frac (6698711867516152474761) (398920420325651265907849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082E2LogH5_exact : hsum (q11EdgeS004G023082E2LogY ^ 2) 5 1 = q11EdgeS004G023082E2LogH5 := by
  have hBridge1 : q11EdgeS004G023082E2LogY = N3.frac (81845658819) (631601472707) := rfl
  have hInt2 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81845658819 : Int) * (81845658819 : Int) * (398920420325651265907849 : Int) = (6698711867516152474761 : Int) * 631601472707 * 631601472707 := rfl
  have hBridge6 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) = N3.frac (6698711867516152474761) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E2LogY ^ 2) = (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) := pow_two q11EdgeS004G023082E2LogY
  have hBridge8 : (q11EdgeS004G023082E2LogY ^ 2) = N3.frac (6698711867516152474761) (398920420325651265907849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6698711867516152474761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 398920420325651265907849 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH6)) = q11EdgeS004G023082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082E2LogY ^ 2) 5 0 q11EdgeS004G023082E2LogH6 q11EdgeS004G023082E2LogH5 q11EdgeS004G023082E2LogH6_exact hBridge32
theorem q11EdgeS004G023082E2LogH4_exact : hsum (q11EdgeS004G023082E2LogY ^ 2) 4 2 = q11EdgeS004G023082E2LogH4 := by
  have hBridge1 : q11EdgeS004G023082E2LogY = N3.frac (81845658819) (631601472707) := rfl
  have hInt2 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81845658819 : Int) * (81845658819 : Int) * (398920420325651265907849 : Int) = (6698711867516152474761 : Int) * 631601472707 * 631601472707 := rfl
  have hBridge6 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) = N3.frac (6698711867516152474761) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E2LogY ^ 2) = (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) := pow_two q11EdgeS004G023082E2LogY
  have hBridge8 : (q11EdgeS004G023082E2LogY ^ 2) = N3.frac (6698711867516152474761) (398920420325651265907849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E2LogH4 = N3.frac (4448413030389809297259188) (39493121612239475324877051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4388124623582163924986339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6698711867516152474761 : Int) * (1 : Int) * (4388124623582163924986339 : Int) = (6698711867516152474761 : Int) * 398920420325651265907849 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH5) = N3.frac (6698711867516152474761) (4388124623582163924986339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4388124623582163924986339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39493121612239475324877051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4388124623582163924986339 + (6698711867516152474761 : Int) * 9) * (39493121612239475324877051 : Int) = (4448413030389809297259188 : Int) * 9 * 4388124623582163924986339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH5)) = N3.frac (4448413030389809297259188) (39493121612239475324877051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39493121612239475324877051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39493121612239475324877051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4448413030389809297259188 : Int) * 39493121612239475324877051 = (4448413030389809297259188 : Int) * 39493121612239475324877051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH5)) = q11EdgeS004G023082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082E2LogY ^ 2) 4 1 q11EdgeS004G023082E2LogH5 q11EdgeS004G023082E2LogH4 q11EdgeS004G023082E2LogH5_exact hBridge32
theorem q11EdgeS004G023082E2LogH3_exact : hsum (q11EdgeS004G023082E2LogY ^ 2) 3 3 = q11EdgeS004G023082E2LogH3 := by
  have hBridge1 : q11EdgeS004G023082E2LogY = N3.frac (81845658819) (631601472707) := rfl
  have hInt2 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81845658819 : Int) * (81845658819 : Int) * (398920420325651265907849 : Int) = (6698711867516152474761 : Int) * 631601472707 * 631601472707 := rfl
  have hBridge6 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) = N3.frac (6698711867516152474761) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E2LogY ^ 2) = (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) := pow_two q11EdgeS004G023082E2LogY
  have hBridge8 : (q11EdgeS004G023082E2LogY ^ 2) = N3.frac (6698711867516152474761) (398920420325651265907849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E2LogH3 = N3.frac (1773689237070514847871854227545740807455370927975) (12253587634965159532667337392021932381426305123677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082E2LogH4 = N3.frac (4448413030389809297259188) (39493121612239475324877051) := rfl
  have hInt19 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39493121612239475324877051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1750512519280737076095333913145990340203757874811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6698711867516152474761 : Int) * (4448413030389809297259188 : Int) * (1750512519280737076095333913145990340203757874811 : Int) = (3310959684253967396645759199964352464516150452 : Int) * 398920420325651265907849 * 39493121612239475324877051 := rfl
  have hBridge23 : ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH4) = N3.frac (3310959684253967396645759199964352464516150452) (1750512519280737076095333913145990340203757874811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1750512519280737076095333913145990340203757874811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12253587634965159532667337392021932381426305123677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1750512519280737076095333913145990340203757874811 + (3310959684253967396645759199964352464516150452 : Int) * 7) * (12253587634965159532667337392021932381426305123677 : Int) = (1773689237070514847871854227545740807455370927975 : Int) * 7 * 1750512519280737076095333913145990340203757874811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH4)) = N3.frac (1773689237070514847871854227545740807455370927975) (12253587634965159532667337392021932381426305123677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12253587634965159532667337392021932381426305123677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12253587634965159532667337392021932381426305123677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1773689237070514847871854227545740807455370927975 : Int) * 12253587634965159532667337392021932381426305123677 = (1773689237070514847871854227545740807455370927975 : Int) * 12253587634965159532667337392021932381426305123677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH4)) = q11EdgeS004G023082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082E2LogY ^ 2) 3 2 q11EdgeS004G023082E2LogH4 q11EdgeS004G023082E2LogH3 q11EdgeS004G023082E2LogH4_exact hBridge32
theorem q11EdgeS004G023082E2LogH2_exact : hsum (q11EdgeS004G023082E2LogY ^ 2) 2 4 = q11EdgeS004G023082E2LogH2 := by
  have hBridge1 : q11EdgeS004G023082E2LogY = N3.frac (81845658819) (631601472707) := rfl
  have hInt2 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81845658819 : Int) * (81845658819 : Int) * (398920420325651265907849 : Int) = (6698711867516152474761 : Int) * 631601472707 * 631601472707 := rfl
  have hBridge6 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) = N3.frac (6698711867516152474761) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E2LogY ^ 2) = (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) := pow_two q11EdgeS004G023082E2LogY
  have hBridge8 : (q11EdgeS004G023082E2LogY ^ 2) = N3.frac (6698711867516152474761) (398920420325651265907849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E2LogH2 = N3.frac (4947613495545754092459876595612247403406199757957069297101188728311735648) (24441031649187522256889138331312531386382173053755194213434430908150203865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082E2LogH3 = N3.frac (1773689237070514847871854227545740807455370927975) (12253587634965159532667337392021932381426305123677) := rfl
  have hInt19 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12253587634965159532667337392021932381426305123677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4888206329837504451377827666262506277276434610751038842686886181630040773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6698711867516152474761 : Int) * (1773689237070514847871854227545740807455370927975 : Int) * (4888206329837504451377827666262506277276434610751038842686886181630040773 : Int) = (11881433141649928216409785869948225225953029441206090882860509336338975 : Int) * 398920420325651265907849 * 12253587634965159532667337392021932381426305123677 := rfl
  have hBridge23 : ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH3) = N3.frac (11881433141649928216409785869948225225953029441206090882860509336338975) (4888206329837504451377827666262506277276434610751038842686886181630040773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4888206329837504451377827666262506277276434610751038842686886181630040773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24441031649187522256889138331312531386382173053755194213434430908150203865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4888206329837504451377827666262506277276434610751038842686886181630040773 + (11881433141649928216409785869948225225953029441206090882860509336338975 : Int) * 5) * (24441031649187522256889138331312531386382173053755194213434430908150203865 : Int) = (4947613495545754092459876595612247403406199757957069297101188728311735648 : Int) * 5 * 4888206329837504451377827666262506277276434610751038842686886181630040773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH3)) = N3.frac (4947613495545754092459876595612247403406199757957069297101188728311735648) (24441031649187522256889138331312531386382173053755194213434430908150203865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24441031649187522256889138331312531386382173053755194213434430908150203865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24441031649187522256889138331312531386382173053755194213434430908150203865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4947613495545754092459876595612247403406199757957069297101188728311735648 : Int) * 24441031649187522256889138331312531386382173053755194213434430908150203865 = (4947613495545754092459876595612247403406199757957069297101188728311735648 : Int) * 24441031649187522256889138331312531386382173053755194213434430908150203865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH3)) = q11EdgeS004G023082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082E2LogY ^ 2) 2 3 q11EdgeS004G023082E2LogH3 q11EdgeS004G023082E2LogH2 q11EdgeS004G023082E2LogH3_exact hBridge32
theorem q11EdgeS004G023082E2LogH1_exact : hsum (q11EdgeS004G023082E2LogY ^ 2) 1 5 = q11EdgeS004G023082E2LogH1 := by
  have hBridge1 : q11EdgeS004G023082E2LogY = N3.frac (81845658819) (631601472707) := rfl
  have hInt2 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81845658819 : Int) * (81845658819 : Int) * (398920420325651265907849 : Int) = (6698711867516152474761 : Int) * 631601472707 * 631601472707 := rfl
  have hBridge6 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) = N3.frac (6698711867516152474761) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E2LogY ^ 2) = (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) := pow_two q11EdgeS004G023082E2LogY
  have hBridge8 : (q11EdgeS004G023082E2LogY ^ 2) = N3.frac (6698711867516152474761) (398920420325651265907849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E2LogH1 = N3.frac (9849454530401918186720816903612677219845197971401699350053893067404788515536403331086976925576769) (29250079856059295802387845830260419782995663169164040163414382722833387440533611992535180960909155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082E2LogH2 = N3.frac (4947613495545754092459876595612247403406199757957069297101188728311735648) (24441031649187522256889138331312531386382173053755194213434430908150203865) := rfl
  have hInt19 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24441031649187522256889138331312531386382173053755194213434430908150203865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9750026618686431934129281943420139927665221056388013387804794240944462480177870664178393653636385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6698711867516152474761 : Int) * (4947613495545754092459876595612247403406199757957069297101188728311735648 : Int) * (9750026618686431934129281943420139927665221056388013387804794240944462480177870664178393653636385 : Int) = (33142637238495417530511653397512430726658971671228654083032942153442011786177555636194423980128 : Int) * 398920420325651265907849 * 24441031649187522256889138331312531386382173053755194213434430908150203865 := rfl
  have hBridge23 : ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH2) = N3.frac (33142637238495417530511653397512430726658971671228654083032942153442011786177555636194423980128) (9750026618686431934129281943420139927665221056388013387804794240944462480177870664178393653636385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9750026618686431934129281943420139927665221056388013387804794240944462480177870664178393653636385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29250079856059295802387845830260419782995663169164040163414382722833387440533611992535180960909155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9750026618686431934129281943420139927665221056388013387804794240944462480177870664178393653636385 + (33142637238495417530511653397512430726658971671228654083032942153442011786177555636194423980128 : Int) * 3) * (29250079856059295802387845830260419782995663169164040163414382722833387440533611992535180960909155 : Int) = (9849454530401918186720816903612677219845197971401699350053893067404788515536403331086976925576769 : Int) * 3 * 9750026618686431934129281943420139927665221056388013387804794240944462480177870664178393653636385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH2)) = N3.frac (9849454530401918186720816903612677219845197971401699350053893067404788515536403331086976925576769) (29250079856059295802387845830260419782995663169164040163414382722833387440533611992535180960909155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29250079856059295802387845830260419782995663169164040163414382722833387440533611992535180960909155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29250079856059295802387845830260419782995663169164040163414382722833387440533611992535180960909155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9849454530401918186720816903612677219845197971401699350053893067404788515536403331086976925576769 : Int) * 29250079856059295802387845830260419782995663169164040163414382722833387440533611992535180960909155 = (9849454530401918186720816903612677219845197971401699350053893067404788515536403331086976925576769 : Int) * 29250079856059295802387845830260419782995663169164040163414382722833387440533611992535180960909155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH2)) = q11EdgeS004G023082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082E2LogY ^ 2) 1 4 q11EdgeS004G023082E2LogH2 q11EdgeS004G023082E2LogH1 q11EdgeS004G023082E2LogH2_exact hBridge32
theorem q11EdgeS004G023082E2LogH0_exact : hsum (q11EdgeS004G023082E2LogY ^ 2) 0 6 = q11EdgeS004G023082E2LogH0 := by
  have hBridge1 : q11EdgeS004G023082E2LogY = N3.frac (81845658819) (631601472707) := rfl
  have hInt2 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81845658819 : Int) * (81845658819 : Int) * (398920420325651265907849 : Int) = (6698711867516152474761 : Int) * 631601472707 * 631601472707 := rfl
  have hBridge6 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) = N3.frac (6698711867516152474761) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E2LogY ^ 2) = (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) := pow_two q11EdgeS004G023082E2LogY
  have hBridge8 : (q11EdgeS004G023082E2LogY ^ 2) = N3.frac (6698711867516152474761) (398920420325651265907849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082E2LogH0 = N3.frac (3911477602896467807130680850998441619585545360214511223088525279542096116289308975602036279002792303561415217216043628268) (3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082E2LogH1 = N3.frac (9849454530401918186720816903612677219845197971401699350053893067404788515536403331086976925576769) (29250079856059295802387845830260419782995663169164040163414382722833387440533611992535180960909155) := rfl
  have hInt19 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29250079856059295802387845830260419782995663169164040163414382722833387440533611992535180960909155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6698711867516152474761 : Int) * (9849454530401918186720816903612677219845197971401699350053893067404788515536403331086976925576769 : Int) * (3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865 : Int) = (21992885983788020655954250397407279798804280034142892751477721534581563289037487280162202805747288501364091878880142403 : Int) * 398920420325651265907849 * 29250079856059295802387845830260419782995663169164040163414382722833387440533611992535180960909155 := rfl
  have hBridge23 : ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH1) = N3.frac (21992885983788020655954250397407279798804280034142892751477721534581563289037487280162202805747288501364091878880142403) (3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865 + (21992885983788020655954250397407279798804280034142892751477721534581563289037487280162202805747288501364091878880142403 : Int) * 1) * (3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865 : Int) = (3911477602896467807130680850998441619585545360214511223088525279542096116289308975602036279002792303561415217216043628268 : Int) * 1 * 3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH1)) = N3.frac (3911477602896467807130680850998441619585545360214511223088525279542096116289308975602036279002792303561415217216043628268) (3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3911477602896467807130680850998441619585545360214511223088525279542096116289308975602036279002792303561415217216043628268 : Int) * 3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865 = (3911477602896467807130680850998441619585545360214511223088525279542096116289308975602036279002792303561415217216043628268 : Int) * 3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082E2LogY ^ 2) * q11EdgeS004G023082E2LogH1)) = q11EdgeS004G023082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082E2LogY ^ 2) 0 5 q11EdgeS004G023082E2LogH1 q11EdgeS004G023082E2LogH0 q11EdgeS004G023082E2LogH1_exact hBridge32
theorem q11EdgeS004G023082E2LogP0_exact : (q11EdgeS004G023082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082E2LogP0 := by
  have hBridge1 : q11EdgeS004G023082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082E2LogP1_exact : (q11EdgeS004G023082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082E2LogP1 := by
  have hBridge1 : q11EdgeS004G023082E2LogP1 = N3.frac (6698711867516152474761) (398920420325651265907849) := rfl
  have hBridge2 : q11EdgeS004G023082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082E2LogY = N3.frac (81845658819) (631601472707) := rfl
  have hInt4 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (81845658819 : Int) * (81845658819 : Int) * (398920420325651265907849 : Int) = (6698711867516152474761 : Int) * 631601472707 * 631601472707 := rfl
  have hBridge8 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) = N3.frac (6698711867516152474761) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E2LogY ^ 2) = (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) := pow_two q11EdgeS004G023082E2LogY
  have hBridge10 : (q11EdgeS004G023082E2LogY ^ 2) = N3.frac (6698711867516152474761) (398920420325651265907849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6698711867516152474761 : Int) * (398920420325651265907849 : Int) = (6698711867516152474761 : Int) * 1 * 398920420325651265907849 := rfl
  have hBridge15 : (q11EdgeS004G023082E2LogP0 * (q11EdgeS004G023082E2LogY ^ 2)) = N3.frac (6698711867516152474761) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6698711867516152474761 : Int) * 398920420325651265907849 = (6698711867516152474761 : Int) * 398920420325651265907849 := rfl
  have hBridge19 : (q11EdgeS004G023082E2LogP0 * (q11EdgeS004G023082E2LogY ^ 2)) = q11EdgeS004G023082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E2LogY ^ 2) 0 q11EdgeS004G023082E2LogP0 q11EdgeS004G023082E2LogP1 q11EdgeS004G023082E2LogP0_exact hBridge19
theorem q11EdgeS004G023082E2LogP2_exact : (q11EdgeS004G023082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082E2LogP2 := by
  have hBridge1 : q11EdgeS004G023082E2LogP2 = N3.frac (44872740684001739104992270754775904742007121) (159137501752794279645030355740544576382159806801) := rfl
  have hBridge2 : q11EdgeS004G023082E2LogP1 = N3.frac (6698711867516152474761) (398920420325651265907849) := rfl
  have hBridge3 : q11EdgeS004G023082E2LogY = N3.frac (81845658819) (631601472707) := rfl
  have hInt4 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (81845658819 : Int) * (81845658819 : Int) * (398920420325651265907849 : Int) = (6698711867516152474761 : Int) * 631601472707 * 631601472707 := rfl
  have hBridge8 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) = N3.frac (6698711867516152474761) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E2LogY ^ 2) = (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) := pow_two q11EdgeS004G023082E2LogY
  have hBridge10 : (q11EdgeS004G023082E2LogY ^ 2) = N3.frac (6698711867516152474761) (398920420325651265907849) := hBridge9.trans hBridge8
  have hInt11 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (159137501752794279645030355740544576382159806801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6698711867516152474761 : Int) * (6698711867516152474761 : Int) * (159137501752794279645030355740544576382159806801 : Int) = (44872740684001739104992270754775904742007121 : Int) * 398920420325651265907849 * 398920420325651265907849 := rfl
  have hBridge15 : (q11EdgeS004G023082E2LogP1 * (q11EdgeS004G023082E2LogY ^ 2)) = N3.frac (44872740684001739104992270754775904742007121) (159137501752794279645030355740544576382159806801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (159137501752794279645030355740544576382159806801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (159137501752794279645030355740544576382159806801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44872740684001739104992270754775904742007121 : Int) * 159137501752794279645030355740544576382159806801 = (44872740684001739104992270754775904742007121 : Int) * 159137501752794279645030355740544576382159806801 := rfl
  have hBridge19 : (q11EdgeS004G023082E2LogP1 * (q11EdgeS004G023082E2LogY ^ 2)) = q11EdgeS004G023082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E2LogY ^ 2) 1 q11EdgeS004G023082E2LogP1 q11EdgeS004G023082E2LogP2 q11EdgeS004G023082E2LogP1_exact hBridge19
theorem q11EdgeS004G023082E2LogP3_exact : (q11EdgeS004G023082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082E2LogP3 := by
  have hBridge1 : q11EdgeS004G023082E2LogP3 = N3.frac (300589560547897322944605788568164029780799223433764677738434773081) (63483199088798759108802956704707873730862787152610894060868651709481049) := rfl
  have hBridge2 : q11EdgeS004G023082E2LogP2 = N3.frac (44872740684001739104992270754775904742007121) (159137501752794279645030355740544576382159806801) := rfl
  have hBridge3 : q11EdgeS004G023082E2LogY = N3.frac (81845658819) (631601472707) := rfl
  have hInt4 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (81845658819 : Int) * (81845658819 : Int) * (398920420325651265907849 : Int) = (6698711867516152474761 : Int) * 631601472707 * 631601472707 := rfl
  have hBridge8 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) = N3.frac (6698711867516152474761) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E2LogY ^ 2) = (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) := pow_two q11EdgeS004G023082E2LogY
  have hBridge10 : (q11EdgeS004G023082E2LogY ^ 2) = N3.frac (6698711867516152474761) (398920420325651265907849) := hBridge9.trans hBridge8
  have hInt11 : (159137501752794279645030355740544576382159806801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63483199088798759108802956704707873730862787152610894060868651709481049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44872740684001739104992270754775904742007121 : Int) * (6698711867516152474761 : Int) * (63483199088798759108802956704707873730862787152610894060868651709481049 : Int) = (300589560547897322944605788568164029780799223433764677738434773081 : Int) * 159137501752794279645030355740544576382159806801 * 398920420325651265907849 := rfl
  have hBridge15 : (q11EdgeS004G023082E2LogP2 * (q11EdgeS004G023082E2LogY ^ 2)) = N3.frac (300589560547897322944605788568164029780799223433764677738434773081) (63483199088798759108802956704707873730862787152610894060868651709481049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63483199088798759108802956704707873730862787152610894060868651709481049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63483199088798759108802956704707873730862787152610894060868651709481049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (300589560547897322944605788568164029780799223433764677738434773081 : Int) * 63483199088798759108802956704707873730862787152610894060868651709481049 = (300589560547897322944605788568164029780799223433764677738434773081 : Int) * 63483199088798759108802956704707873730862787152610894060868651709481049 := rfl
  have hBridge19 : (q11EdgeS004G023082E2LogP2 * (q11EdgeS004G023082E2LogY ^ 2)) = q11EdgeS004G023082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E2LogY ^ 2) 2 q11EdgeS004G023082E2LogP2 q11EdgeS004G023082E2LogP3 q11EdgeS004G023082E2LogP2_exact hBridge19
theorem q11EdgeS004G023082E2LogP4_exact : (q11EdgeS004G023082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082E2LogP4 := by
  have hBridge1 : q11EdgeS004G023082E2LogP4 = N3.frac (2013562856493664864670680833831238430180204953469685958787688359024747604999335614708641) (25324744464120602426309823229662701110818755990618216591700764262193409039423040686177645853601) := rfl
  have hBridge2 : q11EdgeS004G023082E2LogP3 = N3.frac (300589560547897322944605788568164029780799223433764677738434773081) (63483199088798759108802956704707873730862787152610894060868651709481049) := rfl
  have hBridge3 : q11EdgeS004G023082E2LogY = N3.frac (81845658819) (631601472707) := rfl
  have hInt4 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (81845658819 : Int) * (81845658819 : Int) * (398920420325651265907849 : Int) = (6698711867516152474761 : Int) * 631601472707 * 631601472707 := rfl
  have hBridge8 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) = N3.frac (6698711867516152474761) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E2LogY ^ 2) = (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) := pow_two q11EdgeS004G023082E2LogY
  have hBridge10 : (q11EdgeS004G023082E2LogY ^ 2) = N3.frac (6698711867516152474761) (398920420325651265907849) := hBridge9.trans hBridge8
  have hInt11 : (63483199088798759108802956704707873730862787152610894060868651709481049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25324744464120602426309823229662701110818755990618216591700764262193409039423040686177645853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (300589560547897322944605788568164029780799223433764677738434773081 : Int) * (6698711867516152474761 : Int) * (25324744464120602426309823229662701110818755990618216591700764262193409039423040686177645853601 : Int) = (2013562856493664864670680833831238430180204953469685958787688359024747604999335614708641 : Int) * 63483199088798759108802956704707873730862787152610894060868651709481049 * 398920420325651265907849 := rfl
  have hBridge15 : (q11EdgeS004G023082E2LogP3 * (q11EdgeS004G023082E2LogY ^ 2)) = N3.frac (2013562856493664864670680833831238430180204953469685958787688359024747604999335614708641) (25324744464120602426309823229662701110818755990618216591700764262193409039423040686177645853601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25324744464120602426309823229662701110818755990618216591700764262193409039423040686177645853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25324744464120602426309823229662701110818755990618216591700764262193409039423040686177645853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2013562856493664864670680833831238430180204953469685958787688359024747604999335614708641 : Int) * 25324744464120602426309823229662701110818755990618216591700764262193409039423040686177645853601 = (2013562856493664864670680833831238430180204953469685958787688359024747604999335614708641 : Int) * 25324744464120602426309823229662701110818755990618216591700764262193409039423040686177645853601 := rfl
  have hBridge19 : (q11EdgeS004G023082E2LogP3 * (q11EdgeS004G023082E2LogY ^ 2)) = q11EdgeS004G023082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E2LogY ^ 2) 3 q11EdgeS004G023082E2LogP3 q11EdgeS004G023082E2LogP4 q11EdgeS004G023082E2LogP3_exact hBridge19
theorem q11EdgeS004G023082E2LogP5_exact : (q11EdgeS004G023082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082E2LogP5 := by
  have hBridge1 : q11EdgeS004G023082E2LogP5 = N3.frac (13488277402783836290756472167573098017215354599066529654821930205318591730177932554128327987435417244121109801) (10102557706266700744090198962600089194251275532936021637239084566253284553247458411225646951161155883272860065810814249) := rfl
  have hBridge2 : q11EdgeS004G023082E2LogP4 = N3.frac (2013562856493664864670680833831238430180204953469685958787688359024747604999335614708641) (25324744464120602426309823229662701110818755990618216591700764262193409039423040686177645853601) := rfl
  have hBridge3 : q11EdgeS004G023082E2LogY = N3.frac (81845658819) (631601472707) := rfl
  have hInt4 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (81845658819 : Int) * (81845658819 : Int) * (398920420325651265907849 : Int) = (6698711867516152474761 : Int) * 631601472707 * 631601472707 := rfl
  have hBridge8 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) = N3.frac (6698711867516152474761) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E2LogY ^ 2) = (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) := pow_two q11EdgeS004G023082E2LogY
  have hBridge10 : (q11EdgeS004G023082E2LogY ^ 2) = N3.frac (6698711867516152474761) (398920420325651265907849) := hBridge9.trans hBridge8
  have hInt11 : (25324744464120602426309823229662701110818755990618216591700764262193409039423040686177645853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10102557706266700744090198962600089194251275532936021637239084566253284553247458411225646951161155883272860065810814249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2013562856493664864670680833831238430180204953469685958787688359024747604999335614708641 : Int) * (6698711867516152474761 : Int) * (10102557706266700744090198962600089194251275532936021637239084566253284553247458411225646951161155883272860065810814249 : Int) = (13488277402783836290756472167573098017215354599066529654821930205318591730177932554128327987435417244121109801 : Int) * 25324744464120602426309823229662701110818755990618216591700764262193409039423040686177645853601 * 398920420325651265907849 := rfl
  have hBridge15 : (q11EdgeS004G023082E2LogP4 * (q11EdgeS004G023082E2LogY ^ 2)) = N3.frac (13488277402783836290756472167573098017215354599066529654821930205318591730177932554128327987435417244121109801) (10102557706266700744090198962600089194251275532936021637239084566253284553247458411225646951161155883272860065810814249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10102557706266700744090198962600089194251275532936021637239084566253284553247458411225646951161155883272860065810814249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10102557706266700744090198962600089194251275532936021637239084566253284553247458411225646951161155883272860065810814249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13488277402783836290756472167573098017215354599066529654821930205318591730177932554128327987435417244121109801 : Int) * 10102557706266700744090198962600089194251275532936021637239084566253284553247458411225646951161155883272860065810814249 = (13488277402783836290756472167573098017215354599066529654821930205318591730177932554128327987435417244121109801 : Int) * 10102557706266700744090198962600089194251275532936021637239084566253284553247458411225646951161155883272860065810814249 := rfl
  have hBridge19 : (q11EdgeS004G023082E2LogP4 * (q11EdgeS004G023082E2LogY ^ 2)) = q11EdgeS004G023082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E2LogY ^ 2) 4 q11EdgeS004G023082E2LogP4 q11EdgeS004G023082E2LogP5 q11EdgeS004G023082E2LogP4_exact hBridge19
theorem q11EdgeS004G023082E2LogP6_exact : (q11EdgeS004G023082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082E2LogP6 := by
  have hBridge1 : q11EdgeS004G023082E2LogP6 = N3.frac (90354083910378030758385393208180560135945338584333316779459429860033731310920986787839779184985738467180403333382433769187962232561) (4030116566548059598799621123809924443502130194352848564732494107119991404149212582897140614560601793902496303269181088825722228753156890140401) := rfl
  have hBridge2 : q11EdgeS004G023082E2LogP5 = N3.frac (13488277402783836290756472167573098017215354599066529654821930205318591730177932554128327987435417244121109801) (10102557706266700744090198962600089194251275532936021637239084566253284553247458411225646951161155883272860065810814249) := rfl
  have hBridge3 : q11EdgeS004G023082E2LogY = N3.frac (81845658819) (631601472707) := rfl
  have hInt4 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (81845658819 : Int) * (81845658819 : Int) * (398920420325651265907849 : Int) = (6698711867516152474761 : Int) * 631601472707 * 631601472707 := rfl
  have hBridge8 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) = N3.frac (6698711867516152474761) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E2LogY ^ 2) = (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) := pow_two q11EdgeS004G023082E2LogY
  have hBridge10 : (q11EdgeS004G023082E2LogY ^ 2) = N3.frac (6698711867516152474761) (398920420325651265907849) := hBridge9.trans hBridge8
  have hInt11 : (10102557706266700744090198962600089194251275532936021637239084566253284553247458411225646951161155883272860065810814249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4030116566548059598799621123809924443502130194352848564732494107119991404149212582897140614560601793902496303269181088825722228753156890140401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13488277402783836290756472167573098017215354599066529654821930205318591730177932554128327987435417244121109801 : Int) * (6698711867516152474761 : Int) * (4030116566548059598799621123809924443502130194352848564732494107119991404149212582897140614560601793902496303269181088825722228753156890140401 : Int) = (90354083910378030758385393208180560135945338584333316779459429860033731310920986787839779184985738467180403333382433769187962232561 : Int) * 10102557706266700744090198962600089194251275532936021637239084566253284553247458411225646951161155883272860065810814249 * 398920420325651265907849 := rfl
  have hBridge15 : (q11EdgeS004G023082E2LogP5 * (q11EdgeS004G023082E2LogY ^ 2)) = N3.frac (90354083910378030758385393208180560135945338584333316779459429860033731310920986787839779184985738467180403333382433769187962232561) (4030116566548059598799621123809924443502130194352848564732494107119991404149212582897140614560601793902496303269181088825722228753156890140401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4030116566548059598799621123809924443502130194352848564732494107119991404149212582897140614560601793902496303269181088825722228753156890140401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4030116566548059598799621123809924443502130194352848564732494107119991404149212582897140614560601793902496303269181088825722228753156890140401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90354083910378030758385393208180560135945338584333316779459429860033731310920986787839779184985738467180403333382433769187962232561 : Int) * 4030116566548059598799621123809924443502130194352848564732494107119991404149212582897140614560601793902496303269181088825722228753156890140401 = (90354083910378030758385393208180560135945338584333316779459429860033731310920986787839779184985738467180403333382433769187962232561 : Int) * 4030116566548059598799621123809924443502130194352848564732494107119991404149212582897140614560601793902496303269181088825722228753156890140401 := rfl
  have hBridge19 : (q11EdgeS004G023082E2LogP5 * (q11EdgeS004G023082E2LogY ^ 2)) = q11EdgeS004G023082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E2LogY ^ 2) 5 q11EdgeS004G023082E2LogP5 q11EdgeS004G023082E2LogP6 q11EdgeS004G023082E2LogP5_exact hBridge19
def q11EdgeS004G023082E2LogPositive : QI := ⟨((-118888281541 : Rat) / 274877906944), ((-475553126149 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082E2LogPositive_exact : logPos q11EdgeS004G023082E2LogArgument q11EdgeS004G023082E2LogK = q11EdgeS004G023082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082E2LogArgument q11EdgeS004G023082E2LogK q11EdgeS004G023082E2LogDown q11EdgeS004G023082E2LogUp q11EdgeS004G023082E2LogY q11EdgeS004G023082E2LogH0 q11EdgeS004G023082E2LogP6 q11EdgeS004G023082E2LogPositive
    q11EdgeS004G023082E2LogDown_exact q11EdgeS004G023082E2LogUp_exact q11EdgeS004G023082E2LogY_exact q11EdgeS004G023082E2LogH0_exact q11EdgeS004G023082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082E2LogDown = N3.frac (356723565763) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G023082E2LogUp = N3.frac (1426894263053) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G023082E2LogY = N3.frac (81845658819) (631601472707) := rfl
  have hBridge7 : q11EdgeS004G023082E2LogH0 = N3.frac (3911477602896467807130680850998441619585545360214511223088525279542096116289308975602036279002792303561415217216043628268) (3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865) := rfl
  have hBridge8 : q11EdgeS004G023082E2LogP6 = N3.frac (90354083910378030758385393208180560135945338584333316779459429860033731310920986787839779184985738467180403333382433769187962232561) (4030116566548059598799621123809924443502130194352848564732494107119991404149212582897140614560601793902496303269181088825722228753156890140401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (356723565763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356723565762 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (631601472707 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 631601472706 rfl
  have hInt15 : (0 : Int) * 631601472707 ≤ (81845658819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81845658819 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G023082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2456604275273417543459347620774801080356785110554016606630581903319844202247706277394918418568258765433501284805665099590359777786555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81845658819 : Int) * (3911477602896467807130680850998441619585545360214511223088525279542096116289308975602036279002792303561415217216043628268 : Int) * (2456604275273417543459347620774801080356785110554016606630581903319844202247706277394918418568258765433501284805665099590359777786555 : Int) = (320137461364824270322634800277995028297288333736165342217749835463258999281919730714398656412922832425606668481059081812241591895492 : Int) * 631601472707 * 3889484716912679786474726600601034339786741080180368330337047558007514553000271488321874076197045015060051125337163485865 := rfl
  have hBridge21 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogH0) = N3.frac (320137461364824270322634800277995028297288333736165342217749835463258999281919730714398656412922832425606668481059081812241591895492) (2456604275273417543459347620774801080356785110554016606630581903319844202247706277394918418568258765433501284805665099590359777786555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2456604275273417543459347620774801080356785110554016606630581903319844202247706277394918418568258765433501284805665099590359777786555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2456604275273417543459347620774801080356785110554016606630581903319844202247706277394918418568258765433501284805665099590359777786555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (320137461364824270322634800277995028297288333736165342217749835463258999281919730714398656412922832425606668481059081812241591895492 : Int) * (2456604275273417543459347620774801080356785110554016606630581903319844202247706277394918418568258765433501284805665099590359777786555 : Int) = (640274922729648540645269600555990056594576667472330684435499670926517998563839461428797312825845664851213336962118163624483183790984 : Int) * 1 * 2456604275273417543459347620774801080356785110554016606630581903319844202247706277394918418568258765433501284805665099590359777786555 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogH0)) = N3.frac (640274922729648540645269600555990056594576667472330684435499670926517998563839461428797312825845664851213336962118163624483183790984) (2456604275273417543459347620774801080356785110554016606630581903319844202247706277394918418568258765433501284805665099590359777786555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4030116566548059598799621123809924443502130194352848564732494107119991404149212582897140614560601793902496303269181088825722228753156890140401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2545427558612632813895048271191974661258342847444911288285594499554185585221823497732249332855739140729002757908438074348199940943400232188101479599535507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81845658819 : Int) * (90354083910378030758385393208180560135945338584333316779459429860033731310920986787839779184985738467180403333382433769187962232561 : Int) * (2545427558612632813895048271191974661258342847444911288285594499554185585221823497732249332855739140729002757908438074348199940943400232188101479599535507 : Int) = (7395089524632097678763898715829905964634894439806781103706284363576581696705156693304341305210640637965611320146828987520822151568045138605459 : Int) * 631601472707 * 4030116566548059598799621123809924443502130194352848564732494107119991404149212582897140614560601793902496303269181088825722228753156890140401 := rfl
  have hBridge31 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogP6) = N3.frac (7395089524632097678763898715829905964634894439806781103706284363576581696705156693304341305210640637965611320146828987520822151568045138605459) (2545427558612632813895048271191974661258342847444911288285594499554185585221823497732249332855739140729002757908438074348199940943400232188101479599535507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (631601472707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (81845658819 : Int) * (81845658819 : Int) * (398920420325651265907849 : Int) = (6698711867516152474761 : Int) * 631601472707 * 631601472707 := rfl
  have hBridge36 : (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) = N3.frac (6698711867516152474761) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G023082E2LogY ^ 2) = (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogY) := pow_two q11EdgeS004G023082E2LogY
  have hBridge38 : (q11EdgeS004G023082E2LogY ^ 2) = N3.frac (6698711867516152474761) (398920420325651265907849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 398920420325651265907849 - (6698711867516152474761 : Int) * 1) * (398920420325651265907849 : Int) = (392221708458135113433088 : Int) * 1 * 398920420325651265907849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G023082E2LogY ^ 2)) = N3.frac (392221708458135113433088) (398920420325651265907849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2545427558612632813895048271191974661258342847444911288285594499554185585221823497732249332855739140729002757908438074348199940943400232188101479599535507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (398920420325651265907849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2502684482735840712221780875128761696907662567112623628423252467003107264844441946198153630908276049727948545773194988938892935721674490114877922721398784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (392221708458135113433088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (7395089524632097678763898715829905964634894439806781103706284363576581696705156693304341305210640637965611320146828987520822151568045138605459 : Int) * 398920420325651265907849 * (2502684482735840712221780875128761696907662567112623628423252467003107264844441946198153630908276049727948545773194988938892935721674490114877922721398784 : Int) = (7395089524632097678763898715829905964634894439806781103706284363576581696705156693304341305210640637965611320146828987520822151568045138605459 : Int) * 2545427558612632813895048271191974661258342847444911288285594499554185585221823497732249332855739140729002757908438074348199940943400232188101479599535507 * (392221708458135113433088 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogP6) / ((1 : Rat) - (q11EdgeS004G023082E2LogY ^ 2))) = N3.frac (7395089524632097678763898715829905964634894439806781103706284363576581696705156693304341305210640637965611320146828987520822151568045138605459) (2502684482735840712221780875128761696907662567112623628423252467003107264844441946198153630908276049727948545773194988938892935721674490114877922721398784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2502684482735840712221780875128761696907662567112623628423252467003107264844441946198153630908276049727948545773194988938892935721674490114877922721398784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1251342241367920356110890437564380848453831283556311814211626233501553632422220973099076815454138024863974272886597494469446467860837245057438961360699392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (7395089524632097678763898715829905964634894439806781103706284363576581696705156693304341305210640637965611320146828987520822151568045138605459 : Int) * (1251342241367920356110890437564380848453831283556311814211626233501553632422220973099076815454138024863974272886597494469446467860837245057438961360699392 : Int) = (7395089524632097678763898715829905964634894439806781103706284363576581696705156693304341305210640637965611320146828987520822151568045138605459 : Int) * 1 * 2502684482735840712221780875128761696907662567112623628423252467003107264844441946198153630908276049727948545773194988938892935721674490114877922721398784 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogP6) / ((1 : Rat) - (q11EdgeS004G023082E2LogY ^ 2)))) = N3.frac (7395089524632097678763898715829905964634894439806781103706284363576581696705156693304341305210640637965611320146828987520822151568045138605459) (1251342241367920356110890437564380848453831283556311814211626233501553632422220973099076815454138024863974272886597494469446467860837245057438961360699392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS004G023082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G023082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS004G023082E2LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge65 : (q11EdgeS004G023082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1426894263053 : Int) * 274877906944 - (356723565763 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G023082E2LogUp - q11EdgeS004G023082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1426894263052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (356723565763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1426894263052 : Int) = (1 : Int) * 1099511627776 * (356723565763 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G023082E2LogUp - q11EdgeS004G023082E2LogDown) / q11EdgeS004G023082E2LogDown) = N3.frac (1) (1426894263052) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2456604275273417543459347620774801080356785110554016606630581903319844202247706277394918418568258765433501284805665099590359777786555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1251342241367920356110890437564380848453831283556311814211626233501553632422220973099076815454138024863974272886597494469446467860837245057438961360699392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((640274922729648540645269600555990056594576667472330684435499670926517998563839461428797312825845664851213336962118163624483183790984 : Int) * 1251342241367920356110890437564380848453831283556311814211626233501553632422220973099076815454138024863974272886597494469446467860837245057438961360699392 - (7395089524632097678763898715829905964634894439806781103706284363576581696705156693304341305210640637965611320146828987520822151568045138605459 : Int) * 2456604275273417543459347620774801080356785110554016606630581903319844202247706277394918418568258765433501284805665099590359777786555) * (481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920 : Int) = (125564862035114489135368768995921838077257192315301056720740568781932363670840756071871144053038226722083195604359297166717284966545775322223500783067737581 : Int) * 2456604275273417543459347620774801080356785110554016606630581903319844202247706277394918418568258765433501284805665099590359777786555 * 1251342241367920356110890437564380848453831283556311814211626233501553632422220973099076815454138024863974272886597494469446467860837245057438961360699392 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogP6) / ((1 : Rat) - (q11EdgeS004G023082E2LogY ^ 2))))) = N3.frac (125564862035114489135368768995921838077257192315301056720740568781932363670840756071871144053038226722083195604359297166717284966545775322223500783067737581) (481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G023082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (45944858830132421217221528860310232797119621674459462020061120977220358703856952156366784472450555760634431368001941239427269947664483961783790600192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((125564862035114489135368768995921838077257192315301056720740568781932363670840756071871144053038226722083195604359297166717284966545775322223500783067737581 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920) * (45944858830132421217221528860310232797119621674459462020061120977220358703856952156366784472450555760634431368001941239427269947664483961783790600192000000000000000000000 : Int) = (-19871750962732704626131347926084136144165982613747119703154720237783963968057252801276324478042476778782316128835811065176968073075489518140624569356826752166535571380131 : Int) * 481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogP6) / ((1 : Rat) - (q11EdgeS004G023082E2LogY ^ 2))))) + ((q11EdgeS004G023082E2LogK : Rat) * L2.hi)) = N3.frac (-19871750962732704626131347926084136144165982613747119703154720237783963968057252801276324478042476778782316128835811065176968073075489518140624569356826752166535571380131) (45944858830132421217221528860310232797119621674459462020061120977220358703856952156366784472450555760634431368001941239427269947664483961783790600192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2456604275273417543459347620774801080356785110554016606630581903319844202247706277394918418568258765433501284805665099590359777786555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1251342241367920356110890437564380848453831283556311814211626233501553632422220973099076815454138024863974272886597494469446467860837245057438961360699392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((640274922729648540645269600555990056594576667472330684435499670926517998563839461428797312825845664851213336962118163624483183790984 : Int) * 1251342241367920356110890437564380848453831283556311814211626233501553632422220973099076815454138024863974272886597494469446467860837245057438961360699392 + (7395089524632097678763898715829905964634894439806781103706284363576581696705156693304341305210640637965611320146828987520822151568045138605459 : Int) * 2456604275273417543459347620774801080356785110554016606630581903319844202247706277394918418568258765433501284805665099590359777786555) * (481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920 : Int) = (125564862040808708069335484208570040088446219908069925439391790231786202630794723978334114706882569527095388895592817883230343286936808378930895539793941011 : Int) * 2456604275273417543459347620774801080356785110554016606630581903319844202247706277394918418568258765433501284805665099590359777786555 * 1251342241367920356110890437564380848453831283556311814211626233501553632422220973099076815454138024863974272886597494469446467860837245057438961360699392 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogP6) / ((1 : Rat) - (q11EdgeS004G023082E2LogY ^ 2))))) = N3.frac (125564862040808708069335484208570040088446219908069925439391790231786202630794723978334114706882569527095388895592817883230343286936808378930895539793941011) (481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1426894263052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((125564862040808708069335484208570040088446219908069925439391790231786202630794723978334114706882569527095388895592817883230343286936808378930895539793941011 : Int) * 1426894263052 + (1 : Int) * 481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920) * (481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920 : Int) = (125564862041146341190023903722403977904021361694343136961360726096327618503697385247981126167760172044994227632911289028222801313121422082689842131586109971 : Int) * 481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920 * 1426894263052 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogP6) / ((1 : Rat) - (q11EdgeS004G023082E2LogY ^ 2))))) + ((q11EdgeS004G023082E2LogUp - q11EdgeS004G023082E2LogDown) / q11EdgeS004G023082E2LogDown)) = N3.frac (125564862041146341190023903722403977904021361694343136961360726096327618503697385247981126167760172044994227632911289028222801313121422082689842131586109971) (481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G023082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (45944858830132421217221528860310232797119621674459462020061120977220358703856952156366784472450555760634431368001941239427269947664483961783790600192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((125564862041146341190023903722403977904021361694343136961360726096327618503697385247981126167760172044994227632911289028222801313121422082689842131586109971 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920) * (45944858830132421217221528860310232797119621674459462020061120977220358703856952156366784472450555760634431368001941239427269947664483961783790600192000000000000000000000 : Int) = (-19871750962157462387596716054917068696134856381837905028464961712072481454502860437155070485656183329613712555751758502360524969129091088667026257108139510674539378436189 : Int) * 481766762926649337102692818462286626654725044169180048471476099898098148482555074643144573949843139572630095061340035370736890126422339347114000123869265920 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogP6) / ((1 : Rat) - (q11EdgeS004G023082E2LogY ^ 2))))) + ((q11EdgeS004G023082E2LogUp - q11EdgeS004G023082E2LogDown) / q11EdgeS004G023082E2LogDown)) + ((q11EdgeS004G023082E2LogK : Rat) * L2.lo)) = N3.frac (-19871750962157462387596716054917068696134856381837905028464961712072481454502860437155070485656183329613712555751758502360524969129091088667026257108139510674539378436189) (45944858830132421217221528860310232797119621674459462020061120977220358703856952156366784472450555760634431368001941239427269947664483961783790600192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (45944858830132421217221528860310232797119621674459462020061120977220358703856952156366784472450555760634431368001941239427269947664483961783790600192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-475553126164 : Int) * 45944858830132421217221528860310232797119621674459462020061120977220358703856952156366784472450555760634431368001941239427269947664483961783790600192000000000000000000000 ≤ (-19871750962732704626131347926084136144165982613747119703154720237783963968057252801276324478042476778782316128835811065176968073075489518140624569356826752166535571380131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39601575271456299854309008146102312386558818882524192047604211176258586331137934863438112779277259050144718716350440992160420001297524656439866970837139277225925325881344 rfl
  have hInt114 : (-19871750962732704626131347926084136144165982613747119703154720237783963968057252801276324478042476778782316128835811065176968073075489518140624569356826752166535571380131 : Int) * 1099511627776 < ((-475553126164 : Int)+1) * 45944858830132421217221528860310232797119621674459462020061120977220358703856952156366784472450555760634431368001941239427269947664483961783790600192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6343283558676121362912520714207920410560802791935269972456909800961772372719017292928671693173296710489712651651500247266849946366959305343923629354860722774074674118655 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogP6) / ((1 : Rat) - (q11EdgeS004G023082E2LogY ^ 2))))) + ((q11EdgeS004G023082E2LogK : Rat) * L2.hi))) = N3.frac (-475553126164) 1099511627776 := root129_rdn_cert (-475553126164 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (45944858830132421217221528860310232797119621674459462020061120977220358703856952156366784472450555760634431368001941239427269947664483961783790600192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-475553126149 : Int)-1) * 45944858830132421217221528860310232797119621674459462020061120977220358703856952156366784472450555760634431368001941239427269947664483961783790600192000000000000000000000 < (-19871750962157462387596716054917068696134856381837905028464961712072481454502860437155070485656183329613712555751758502360524969129091088667026257108139510674539378436189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28859081706325564429038654730844942787918014662054428168154604507523496266685481681295351051546306915759093373375111958773147377160764307987226380137080256614559264014335 rfl
  have hInt118 : (-19871750962157462387596716054917068696134856381837905028464961712072481454502860437155070485656183329613712555751758502360524969129091088667026257108139510674539378436189 : Int) * 1099511627776 ≤ (-475553126149 : Int) * 45944858830132421217221528860310232797119621674459462020061120977220358703856952156366784472450555760634431368001941239427269947664483961783790600192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17085777123806856788182874129465290009201607012405033851906516469696862437171470475071433420904248844875337994626829280654122570503719653796564220054919743385440735985664 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogP6) / ((1 : Rat) - (q11EdgeS004G023082E2LogY ^ 2))))) + ((q11EdgeS004G023082E2LogUp - q11EdgeS004G023082E2LogDown) / q11EdgeS004G023082E2LogDown)) + ((q11EdgeS004G023082E2LogK : Rat) * L2.lo))) = N3.frac (-475553126149) 1099511627776 := root129_rup_cert (-475553126149 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G023082E2LogPositive.lo = N3.frac (-118888281541) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G023082E2LogPositive.hi = N3.frac (-475553126149) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-475553126164 : Int) * 274877906944 = (-118888281541 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogP6) / ((1 : Rat) - (q11EdgeS004G023082E2LogY ^ 2))))) + ((q11EdgeS004G023082E2LogK : Rat) * L2.hi))) = q11EdgeS004G023082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-475553126149 : Int) * 1099511627776 = (-475553126149 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082E2LogY * q11EdgeS004G023082E2LogP6) / ((1 : Rat) - (q11EdgeS004G023082E2LogY ^ 2))))) + ((q11EdgeS004G023082E2LogUp - q11EdgeS004G023082E2LogDown) / q11EdgeS004G023082E2LogDown)) + ((q11EdgeS004G023082E2LogK : Rat) * L2.lo))) = q11EdgeS004G023082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G023082E2LogValue : QI := ⟨((-118888281541 : Rat) / 274877906944), ((-475553126149 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082E2LogValue_exact : logI q11EdgeS004G023082E2LogArgument = q11EdgeS004G023082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082E2LogArgument q11EdgeS004G023082E2LogK q11EdgeS004G023082E2LogPositive q11EdgeS004G023082E2LogValue q11EdgeS004G023082E2LogK_exact q11EdgeS004G023082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082E2LogArgument = N3.frac (86537154072134410646348516831001835708001) (133364622173725147400178332603100025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt7 : (0 : Int) * 133364622173725147400178332603100025000000 < (86537154072134410646348516831001835708001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86537154072134410646348516831001835708000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082E2LogPositive.lo = N3.frac (-118888281541) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G023082E2LogPositive.hi = N3.frac (-475553126149) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G023082E2LogValue.lo = N3.frac (-118888281541) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G023082E2LogValue.hi = N3.frac (-475553126149) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-118888281541 : Int) * 274877906944 = (-118888281541 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G023082E2LogPositive.lo = q11EdgeS004G023082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-475553126149 : Int) * 1099511627776 = (-475553126149 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G023082E2LogPositive.hi = q11EdgeS004G023082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082E2AtanMagnitude : Rat := ((13703353450259854001 : Rat) / 293852636837500000000)
def q11EdgeS004G023082E2AtanReduced : Rat := ((13703353450259854001 : Rat) / 293852636837500000000)
def q11EdgeS004G023082E2AtanRatio : Rat := ((13703353450259854001 : Rat) / 293852636837500000000)
def q11EdgeS004G023082E2AtanDown : Rat := ((25636993801 : Rat) / 549755813888)
def q11EdgeS004G023082E2AtanUp : Rat := ((51273987603 : Rat) / 1099511627776)
def q11EdgeS004G023082E2AtanIndex : Nat := 0
theorem q11EdgeS004G023082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082E2AtanArgument = q11EdgeS004G023082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082E2AtanArgument = N3.frac (13703353450259854001) (293852636837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (0 : Int) * 293852636837500000000 ≤ (13703353450259854001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13703353450259854001 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082E2AtanMagnitude = N3.frac (13703353450259854001) (293852636837500000000) := rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13703353450259854001 : Int) * 293852636837500000000 = (13703353450259854001 : Int) * 293852636837500000000 := rfl
  have hBridge11 : q11EdgeS004G023082E2AtanArgument = q11EdgeS004G023082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082E2AtanMagnitude = q11EdgeS004G023082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G023082E2AtanMagnitude = N3.frac (13703353450259854001) (293852636837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (13703353450259854001 : Int) * 1 ≤ (1 : Int) * 293852636837500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280149283387240145999 rfl
  have hBridge6 : q11EdgeS004G023082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082E2AtanReduced = N3.frac (13703353450259854001) (293852636837500000000) := rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13703353450259854001 : Int) * 293852636837500000000 = (13703353450259854001 : Int) * 293852636837500000000 := rfl
  have hBridge11 : q11EdgeS004G023082E2AtanMagnitude = q11EdgeS004G023082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082E2AtanIndex_exact : atIdx q11EdgeS004G023082E2AtanReduced = q11EdgeS004G023082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G023082E2AtanReduced = N3.frac (13703353450259854001) (293852636837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13703353450259854001 : Int) * 8 < (1 : Int) * 293852636837500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184225809235421167991 rfl
  have hBridge13 : q11EdgeS004G023082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G023082E2AtanIndex]
theorem q11EdgeS004G023082E2AtanRatio_exact : (q11EdgeS004G023082E2AtanReduced - (q11EdgeS004G023082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082E2AtanReduced * ((q11EdgeS004G023082E2AtanIndex : Rat) / 4)) = q11EdgeS004G023082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G023082E2AtanReduced = N3.frac (13703353450259854001) (293852636837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G023082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G023082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G023082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13703353450259854001 : Int) * 1 - (0 : Int) * 293852636837500000000) * (293852636837500000000 : Int) = (13703353450259854001 : Int) * 293852636837500000000 * 1 := rfl
  have hBridge16 : (q11EdgeS004G023082E2AtanReduced - ((q11EdgeS004G023082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (13703353450259854001) (293852636837500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13703353450259854001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 293852636837500000000 * 1 := rfl
  have hBridge22 : (q11EdgeS004G023082E2AtanReduced * ((q11EdgeS004G023082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082E2AtanReduced * ((q11EdgeS004G023082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13703353450259854001 : Int) * 1 * (293852636837500000000 : Int) = (13703353450259854001 : Int) * 293852636837500000000 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082E2AtanReduced - ((q11EdgeS004G023082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082E2AtanReduced * ((q11EdgeS004G023082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13703353450259854001) (293852636837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082E2AtanRatio = N3.frac (13703353450259854001) (293852636837500000000) := rfl
  have hInt35 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13703353450259854001 : Int) * 293852636837500000000 = (13703353450259854001 : Int) * 293852636837500000000 := rfl
  have hBridge38 : ((q11EdgeS004G023082E2AtanReduced - ((q11EdgeS004G023082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082E2AtanReduced * ((q11EdgeS004G023082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082E2AtanDown_exact : rdn q11EdgeS004G023082E2AtanRatio = q11EdgeS004G023082E2AtanDown := by
  have hBridge1 : q11EdgeS004G023082E2AtanRatio = N3.frac (13703353450259854001) (293852636837500000000) := rfl
  have hInt2 : 0 < (293852636837500000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51273987602 : Int) * 293852636837500000000 ≤ (13703353450259854001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64094434148616331776 rfl
  have hInt4 : (13703353450259854001 : Int) * 1099511627776 < ((51273987602 : Int)+1) * 293852636837500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229758202688883668223 rfl
  have hBridge5 : (rdn q11EdgeS004G023082E2AtanRatio) = N3.frac (51273987602) 1099511627776 := root129_rdn_cert (51273987602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082E2AtanDown = N3.frac (25636993801) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51273987602 : Int) * 549755813888 = (25636993801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082E2AtanRatio) = q11EdgeS004G023082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082E2AtanUp_exact : rup q11EdgeS004G023082E2AtanRatio = q11EdgeS004G023082E2AtanUp := by
  have hBridge1 : q11EdgeS004G023082E2AtanRatio = N3.frac (13703353450259854001) (293852636837500000000) := rfl
  have hInt2 : 0 < (293852636837500000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51273987603 : Int)-1) * 293852636837500000000 < (13703353450259854001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64094434148616331775 rfl
  have hInt4 : (13703353450259854001 : Int) * 1099511627776 ≤ (51273987603 : Int) * 293852636837500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229758202688883668224 rfl
  have hBridge5 : (rup q11EdgeS004G023082E2AtanRatio) = N3.frac (51273987603) 1099511627776 := root129_rup_cert (51273987603 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082E2AtanUp = N3.frac (51273987603) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51273987603 : Int) * 1099511627776 = (51273987603 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082E2AtanRatio) = q11EdgeS004G023082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082E2AtanH0 : Rat := ((8731463192994163277985206961008338818226307222005340090153130435039059447854290082888544957793791676560593033714338318997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G023082E2AtanH1 : Rat := ((9624417883768283565126326535742359547162229414285789274549654841301446501153196665627996777178363 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G023082E2AtanH2 : Rat := ((19101973108012583662338898610366931271448236078507506933566315050414643317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G023082E2AtanH3 : Rat := ((9027773064136951068370041245398497322970663764639 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G023082E2AtanH4 : Rat := ((3318630704879857618593575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G023082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082E2AtanP1 : Rat := ((657255451152512427601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G023082E2AtanP2 : Rat := ((431984728069692649795260246674750266615201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G023082E2AtanP3 : Rat := ((283924317338441241537035503824805712640480427742557289838562801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G023082E2AtanP4 : Rat := ((186610805285446304735666572133494584886142604229579885204126591496176833165404270401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G023082E2AtanP5 : Rat := ((122650969017819661685984906343195347120384877977800407746091848579752717149879112876167380298428739738001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G023082E2AtanP6 : Rat := ((80613017976099885810612145229547705277755460305576937514985995397313194226035021877709267957960880393983416036800549220965601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G023082E2AtanH6_exact : hsum (-q11EdgeS004G023082E2AtanDown ^ 2) 6 0 = q11EdgeS004G023082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G023082E2AtanDown = N3.frac (25636993801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25636993801 : Int) * (25636993801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (657255451152512427601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E2AtanDown ^ 2) = (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) := pow_two q11EdgeS004G023082E2AtanDown
  have hBridge8 : (q11EdgeS004G023082E2AtanDown ^ 2) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082E2AtanDown ^ 2)) = N3.frac (-657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082E2AtanH5_exact : hsum (-q11EdgeS004G023082E2AtanDown ^ 2) 5 1 = q11EdgeS004G023082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G023082E2AtanDown = N3.frac (25636993801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25636993801 : Int) * (25636993801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (657255451152512427601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E2AtanDown ^ 2) = (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) := pow_two q11EdgeS004G023082E2AtanDown
  have hBridge8 : (q11EdgeS004G023082E2AtanDown ^ 2) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082E2AtanDown ^ 2)) = N3.frac (-657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-657255451152512427601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH6)) = q11EdgeS004G023082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082E2AtanDown ^ 2) 5 0 q11EdgeS004G023082E2AtanH6 q11EdgeS004G023082E2AtanH5 q11EdgeS004G023082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6d5d8110cf03d100 : q11EdgeS004G023082E2AtanH4 = N3.frac (3318630704879857618593575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E2AtanH4_exact : hsum (-q11EdgeS004G023082E2AtanDown ^ 2) 4 2 = q11EdgeS004G023082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G023082E2AtanDown = N3.frac (25636993801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25636993801 : Int) * (25636993801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (657255451152512427601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E2AtanDown ^ 2) = (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) := pow_two q11EdgeS004G023082E2AtanDown
  have hBridge8 : (q11EdgeS004G023082E2AtanDown ^ 2) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082E2AtanDown ^ 2)) = N3.frac (-657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082E2AtanH4 = N3.frac (3318630704879857618593575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6d5d8110cf03d100
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-657255451152512427601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-657255451152512427601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH5) = N3.frac (-657255451152512427601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-657255451152512427601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318630704879857618593575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH5)) = N3.frac (3318630704879857618593575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318630704879857618593575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318630704879857618593575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH5)) = q11EdgeS004G023082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082E2AtanDown ^ 2) 4 1 q11EdgeS004G023082E2AtanH5 q11EdgeS004G023082E2AtanH4 q11EdgeS004G023082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_24151551f569ef71 : q11EdgeS004G023082E2AtanH3 = N3.frac (9027773064136951068370041245398497322970663764639) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E2AtanH3_exact : hsum (-q11EdgeS004G023082E2AtanDown ^ 2) 3 3 = q11EdgeS004G023082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G023082E2AtanDown = N3.frac (25636993801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25636993801 : Int) * (25636993801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (657255451152512427601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E2AtanDown ^ 2) = (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) := pow_two q11EdgeS004G023082E2AtanDown
  have hBridge8 : (q11EdgeS004G023082E2AtanDown ^ 2) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082E2AtanDown ^ 2)) = N3.frac (-657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082E2AtanH3 = N3.frac (9027773064136951068370041245398497322970663764639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_24151551f569ef71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082E2AtanH4 = N3.frac (3318630704879857618593575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6d5d8110cf03d100
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-657255451152512427601 : Int) * (3318630704879857618593575 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2181188121144391145036951004786265878631263575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH4) = N3.frac (-2181188121144391145036951004786265878631263575) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2181188121144391145036951004786265878631263575 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9027773064136951068370041245398497322970663764639 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH4)) = N3.frac (9027773064136951068370041245398497322970663764639) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9027773064136951068370041245398497322970663764639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9027773064136951068370041245398497322970663764639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH4)) = q11EdgeS004G023082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082E2AtanDown ^ 2) 3 2 q11EdgeS004G023082E2AtanH4 q11EdgeS004G023082E2AtanH3 q11EdgeS004G023082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7da42b52cbe3e08d : q11EdgeS004G023082E2AtanH2 = N3.frac (19101973108012583662338898610366931271448236078507506933566315050414643317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E2AtanH2_exact : hsum (-q11EdgeS004G023082E2AtanDown ^ 2) 2 4 = q11EdgeS004G023082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G023082E2AtanDown = N3.frac (25636993801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25636993801 : Int) * (25636993801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (657255451152512427601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E2AtanDown ^ 2) = (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) := pow_two q11EdgeS004G023082E2AtanDown
  have hBridge8 : (q11EdgeS004G023082E2AtanDown ^ 2) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082E2AtanDown ^ 2)) = N3.frac (-657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082E2AtanH2 = N3.frac (19101973108012583662338898610366931271448236078507506933566315050414643317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7da42b52cbe3e08d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082E2AtanH3 = N3.frac (9027773064136951068370041245398497322970663764639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_24151551f569ef71
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-657255451152512427601 : Int) * (9027773064136951068370041245398497322970663764639 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5933553058171831286048927972996656549247598469760919468840419591401039 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH3) = N3.frac (-5933553058171831286048927972996656549247598469760919468840419591401039) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5933553058171831286048927972996656549247598469760919468840419591401039 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19101973108012583662338898610366931271448236078507506933566315050414643317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH3)) = N3.frac (19101973108012583662338898610366931271448236078507506933566315050414643317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19101973108012583662338898610366931271448236078507506933566315050414643317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19101973108012583662338898610366931271448236078507506933566315050414643317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH3)) = q11EdgeS004G023082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082E2AtanDown ^ 2) 2 3 q11EdgeS004G023082E2AtanH3 q11EdgeS004G023082E2AtanH2 q11EdgeS004G023082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d1731eb9226e0622 : q11EdgeS004G023082E2AtanH1 = N3.frac (9624417883768283565126326535742359547162229414285789274549654841301446501153196665627996777178363) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E2AtanH1_exact : hsum (-q11EdgeS004G023082E2AtanDown ^ 2) 1 5 = q11EdgeS004G023082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G023082E2AtanDown = N3.frac (25636993801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25636993801 : Int) * (25636993801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (657255451152512427601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E2AtanDown ^ 2) = (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) := pow_two q11EdgeS004G023082E2AtanDown
  have hBridge8 : (q11EdgeS004G023082E2AtanDown ^ 2) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082E2AtanDown ^ 2)) = N3.frac (-657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082E2AtanH1 = N3.frac (9624417883768283565126326535742359547162229414285789274549654841301446501153196665627996777178363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d1731eb9226e0622
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082E2AtanH2 = N3.frac (19101973108012583662338898610366931271448236078507506933566315050414643317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7da42b52cbe3e08d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-657255451152512427601 : Int) * (19101973108012583662338898610366931271448236078507506933566315050414643317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-12554875953009970679337802639799407392941379940515214859849287740208902271177690920914200992517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH2) = N3.frac (-12554875953009970679337802639799407392941379940515214859849287740208902271177690920914200992517) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-12554875953009970679337802639799407392941379940515214859849287740208902271177690920914200992517 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9624417883768283565126326535742359547162229414285789274549654841301446501153196665627996777178363 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH2)) = N3.frac (9624417883768283565126326535742359547162229414285789274549654841301446501153196665627996777178363) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9624417883768283565126326535742359547162229414285789274549654841301446501153196665627996777178363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9624417883768283565126326535742359547162229414285789274549654841301446501153196665627996777178363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH2)) = q11EdgeS004G023082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082E2AtanDown ^ 2) 1 4 q11EdgeS004G023082E2AtanH2 q11EdgeS004G023082E2AtanH1 q11EdgeS004G023082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7bd223e4e7f994ab : q11EdgeS004G023082E2AtanH0 = N3.frac (8731463192994163277985206961008338818226307222005340090153130435039059447854290082888544957793791676560593033714338318997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E2AtanH0_exact : hsum (-q11EdgeS004G023082E2AtanDown ^ 2) 0 6 = q11EdgeS004G023082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G023082E2AtanDown = N3.frac (25636993801) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25636993801 : Int) * (25636993801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (657255451152512427601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082E2AtanDown ^ 2) = (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) := pow_two q11EdgeS004G023082E2AtanDown
  have hBridge8 : (q11EdgeS004G023082E2AtanDown ^ 2) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082E2AtanDown ^ 2)) = N3.frac (-657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082E2AtanH0 = N3.frac (8731463192994163277985206961008338818226307222005340090153130435039059447854290082888544957793791676560593033714338318997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7bd223e4e7f994ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082E2AtanH1 = N3.frac (9624417883768283565126326535742359547162229414285789274549654841301446501153196665627996777178363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d1731eb9226e0622
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-657255451152512427601 : Int) * (9624417883768283565126326535742359547162229414285789274549654841301446501153196665627996777178363 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-6325701118276432129792971599508979188175758613077362931083110286471812192931342298682726889487215944684789416101197163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH1) = N3.frac (-6325701118276432129792971599508979188175758613077362931083110286471812192931342298682726889487215944684789416101197163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-6325701118276432129792971599508979188175758613077362931083110286471812192931342298682726889487215944684789416101197163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8731463192994163277985206961008338818226307222005340090153130435039059447854290082888544957793791676560593033714338318997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH1)) = N3.frac (8731463192994163277985206961008338818226307222005340090153130435039059447854290082888544957793791676560593033714338318997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8731463192994163277985206961008338818226307222005340090153130435039059447854290082888544957793791676560593033714338318997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8731463192994163277985206961008338818226307222005340090153130435039059447854290082888544957793791676560593033714338318997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082E2AtanDown ^ 2)) * q11EdgeS004G023082E2AtanH1)) = q11EdgeS004G023082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082E2AtanDown ^ 2) 0 5 q11EdgeS004G023082E2AtanH1 q11EdgeS004G023082E2AtanH0 q11EdgeS004G023082E2AtanH1_exact hBridge33
theorem q11EdgeS004G023082E2AtanP0_exact : (q11EdgeS004G023082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G023082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9f488e375f1e934a : q11EdgeS004G023082E2AtanP1 = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E2AtanP1_exact : (q11EdgeS004G023082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G023082E2AtanP1 = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9f488e375f1e934a
  have hBridge2 : q11EdgeS004G023082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082E2AtanDown = N3.frac (25636993801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25636993801 : Int) * (25636993801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (657255451152512427601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E2AtanDown ^ 2) = (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) := pow_two q11EdgeS004G023082E2AtanDown
  have hBridge10 : (q11EdgeS004G023082E2AtanDown ^ 2) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (657255451152512427601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (657255451152512427601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082E2AtanP0 * (q11EdgeS004G023082E2AtanDown ^ 2)) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (657255451152512427601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (657255451152512427601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082E2AtanP0 * (q11EdgeS004G023082E2AtanDown ^ 2)) = q11EdgeS004G023082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E2AtanDown ^ 2) 0 q11EdgeS004G023082E2AtanP0 q11EdgeS004G023082E2AtanP1 q11EdgeS004G023082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b732eec784dfeac0 : q11EdgeS004G023082E2AtanP2 = N3.frac (431984728069692649795260246674750266615201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E2AtanP2_exact : (q11EdgeS004G023082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G023082E2AtanP2 = N3.frac (431984728069692649795260246674750266615201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b732eec784dfeac0
  have hBridge2 : q11EdgeS004G023082E2AtanP1 = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9f488e375f1e934a
  have hBridge3 : q11EdgeS004G023082E2AtanDown = N3.frac (25636993801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25636993801 : Int) * (25636993801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (657255451152512427601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E2AtanDown ^ 2) = (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) := pow_two q11EdgeS004G023082E2AtanDown
  have hBridge10 : (q11EdgeS004G023082E2AtanDown ^ 2) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (657255451152512427601 : Int) * (657255451152512427601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (431984728069692649795260246674750266615201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082E2AtanP1 * (q11EdgeS004G023082E2AtanDown ^ 2)) = N3.frac (431984728069692649795260246674750266615201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (431984728069692649795260246674750266615201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (431984728069692649795260246674750266615201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082E2AtanP1 * (q11EdgeS004G023082E2AtanDown ^ 2)) = q11EdgeS004G023082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E2AtanDown ^ 2) 1 q11EdgeS004G023082E2AtanP1 q11EdgeS004G023082E2AtanP2 q11EdgeS004G023082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4ffaeb8a04236b51 : q11EdgeS004G023082E2AtanP3 = N3.frac (283924317338441241537035503824805712640480427742557289838562801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E2AtanP3_exact : (q11EdgeS004G023082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G023082E2AtanP3 = N3.frac (283924317338441241537035503824805712640480427742557289838562801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4ffaeb8a04236b51
  have hBridge2 : q11EdgeS004G023082E2AtanP2 = N3.frac (431984728069692649795260246674750266615201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b732eec784dfeac0
  have hBridge3 : q11EdgeS004G023082E2AtanDown = N3.frac (25636993801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25636993801 : Int) * (25636993801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (657255451152512427601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E2AtanDown ^ 2) = (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) := pow_two q11EdgeS004G023082E2AtanDown
  have hBridge10 : (q11EdgeS004G023082E2AtanDown ^ 2) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (431984728069692649795260246674750266615201 : Int) * (657255451152512427601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (283924317338441241537035503824805712640480427742557289838562801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082E2AtanP2 * (q11EdgeS004G023082E2AtanDown ^ 2)) = N3.frac (283924317338441241537035503824805712640480427742557289838562801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (283924317338441241537035503824805712640480427742557289838562801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (283924317338441241537035503824805712640480427742557289838562801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082E2AtanP2 * (q11EdgeS004G023082E2AtanDown ^ 2)) = q11EdgeS004G023082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E2AtanDown ^ 2) 2 q11EdgeS004G023082E2AtanP2 q11EdgeS004G023082E2AtanP3 q11EdgeS004G023082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_53f5a7595d45aed4 : q11EdgeS004G023082E2AtanP4 = N3.frac (186610805285446304735666572133494584886142604229579885204126591496176833165404270401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E2AtanP4_exact : (q11EdgeS004G023082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G023082E2AtanP4 = N3.frac (186610805285446304735666572133494584886142604229579885204126591496176833165404270401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_53f5a7595d45aed4
  have hBridge2 : q11EdgeS004G023082E2AtanP3 = N3.frac (283924317338441241537035503824805712640480427742557289838562801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4ffaeb8a04236b51
  have hBridge3 : q11EdgeS004G023082E2AtanDown = N3.frac (25636993801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25636993801 : Int) * (25636993801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (657255451152512427601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E2AtanDown ^ 2) = (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) := pow_two q11EdgeS004G023082E2AtanDown
  have hBridge10 : (q11EdgeS004G023082E2AtanDown ^ 2) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (283924317338441241537035503824805712640480427742557289838562801 : Int) * (657255451152512427601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (186610805285446304735666572133494584886142604229579885204126591496176833165404270401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082E2AtanP3 * (q11EdgeS004G023082E2AtanDown ^ 2)) = N3.frac (186610805285446304735666572133494584886142604229579885204126591496176833165404270401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (186610805285446304735666572133494584886142604229579885204126591496176833165404270401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (186610805285446304735666572133494584886142604229579885204126591496176833165404270401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082E2AtanP3 * (q11EdgeS004G023082E2AtanDown ^ 2)) = q11EdgeS004G023082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E2AtanDown ^ 2) 3 q11EdgeS004G023082E2AtanP3 q11EdgeS004G023082E2AtanP4 q11EdgeS004G023082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_af4aaa752a39794d : q11EdgeS004G023082E2AtanP5 = N3.frac (122650969017819661685984906343195347120384877977800407746091848579752717149879112876167380298428739738001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E2AtanP5_exact : (q11EdgeS004G023082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G023082E2AtanP5 = N3.frac (122650969017819661685984906343195347120384877977800407746091848579752717149879112876167380298428739738001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af4aaa752a39794d
  have hBridge2 : q11EdgeS004G023082E2AtanP4 = N3.frac (186610805285446304735666572133494584886142604229579885204126591496176833165404270401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_53f5a7595d45aed4
  have hBridge3 : q11EdgeS004G023082E2AtanDown = N3.frac (25636993801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25636993801 : Int) * (25636993801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (657255451152512427601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E2AtanDown ^ 2) = (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) := pow_two q11EdgeS004G023082E2AtanDown
  have hBridge10 : (q11EdgeS004G023082E2AtanDown ^ 2) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (186610805285446304735666572133494584886142604229579885204126591496176833165404270401 : Int) * (657255451152512427601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (122650969017819661685984906343195347120384877977800407746091848579752717149879112876167380298428739738001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082E2AtanP4 * (q11EdgeS004G023082E2AtanDown ^ 2)) = N3.frac (122650969017819661685984906343195347120384877977800407746091848579752717149879112876167380298428739738001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122650969017819661685984906343195347120384877977800407746091848579752717149879112876167380298428739738001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (122650969017819661685984906343195347120384877977800407746091848579752717149879112876167380298428739738001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082E2AtanP4 * (q11EdgeS004G023082E2AtanDown ^ 2)) = q11EdgeS004G023082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E2AtanDown ^ 2) 4 q11EdgeS004G023082E2AtanP4 q11EdgeS004G023082E2AtanP5 q11EdgeS004G023082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1eaabf79136b649e : q11EdgeS004G023082E2AtanP6 = N3.frac (80613017976099885810612145229547705277755460305576937514985995397313194226035021877709267957960880393983416036800549220965601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E2AtanP6_exact : (q11EdgeS004G023082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G023082E2AtanP6 = N3.frac (80613017976099885810612145229547705277755460305576937514985995397313194226035021877709267957960880393983416036800549220965601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1eaabf79136b649e
  have hBridge2 : q11EdgeS004G023082E2AtanP5 = N3.frac (122650969017819661685984906343195347120384877977800407746091848579752717149879112876167380298428739738001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af4aaa752a39794d
  have hBridge3 : q11EdgeS004G023082E2AtanDown = N3.frac (25636993801) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25636993801 : Int) * (25636993801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (657255451152512427601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082E2AtanDown ^ 2) = (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanDown) := pow_two q11EdgeS004G023082E2AtanDown
  have hBridge10 : (q11EdgeS004G023082E2AtanDown ^ 2) = N3.frac (657255451152512427601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122650969017819661685984906343195347120384877977800407746091848579752717149879112876167380298428739738001 : Int) * (657255451152512427601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (80613017976099885810612145229547705277755460305576937514985995397313194226035021877709267957960880393983416036800549220965601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082E2AtanP5 * (q11EdgeS004G023082E2AtanDown ^ 2)) = N3.frac (80613017976099885810612145229547705277755460305576937514985995397313194226035021877709267957960880393983416036800549220965601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80613017976099885810612145229547705277755460305576937514985995397313194226035021877709267957960880393983416036800549220965601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (80613017976099885810612145229547705277755460305576937514985995397313194226035021877709267957960880393983416036800549220965601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082E2AtanP5 * (q11EdgeS004G023082E2AtanDown ^ 2)) = q11EdgeS004G023082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082E2AtanDown ^ 2) 5 q11EdgeS004G023082E2AtanP5 q11EdgeS004G023082E2AtanP6 q11EdgeS004G023082E2AtanP5_exact hBridge19
def q11EdgeS004G023082E2AtanSeries : QI := ⟨((879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519 : Rat) / (45045 * 2 ^ 507)), ((879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G023082E2AtanShifted : QI := ⟨((879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519 : Rat) / (45045 * 2 ^ 507)), ((879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G023082E2AtanPositive : QI := ⟨((879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519 : Rat) / (45045 * 2 ^ 507)), ((879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G023082E2AtanValue : QI := ⟨((25618433961 : Rat) / 549755813888), ((12809216981 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_604c600c7afade0e : q11EdgeS004G023082E2AtanSeries.lo = N3.frac (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a5192587f6a77e5 : q11EdgeS004G023082E2AtanSeries.hi = N3.frac (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E2AtanSeries_exact : atser q11EdgeS004G023082E2AtanRatio = q11EdgeS004G023082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082E2AtanRatio q11EdgeS004G023082E2AtanDown q11EdgeS004G023082E2AtanUp q11EdgeS004G023082E2AtanH0 q11EdgeS004G023082E2AtanP6 q11EdgeS004G023082E2AtanSeries
    q11EdgeS004G023082E2AtanDown_exact q11EdgeS004G023082E2AtanUp_exact q11EdgeS004G023082E2AtanH0_exact q11EdgeS004G023082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082E2AtanDown = N3.frac (25636993801) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G023082E2AtanUp = N3.frac (51273987603) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G023082E2AtanH0 = N3.frac (8731463192994163277985206961008338818226307222005340090153130435039059447854290082888544957793791676560593033714338318997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7bd223e4e7f994ab
  have hBridge7 : q11EdgeS004G023082E2AtanP6 = N3.frac (80613017976099885810612145229547705277755460305576937514985995397313194226035021877709267957960880393983416036800549220965601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1eaabf79136b649e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25636993801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25636993801 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G023082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25636993801 : Int) * (8731463192994163277985206961008338818226307222005340090153130435039059447854290082888544957793791676560593033714338318997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (223848467752451030586888590629072830992175504065672434680152586103840800257510917606269403256869243848269320606218275488942849537597 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanH0) = N3.frac (223848467752451030586888590629072830992175504065672434680152586103840800257510917606269403256869243848269320606218275488942849537597) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25636993801 : Int) * (80613017976099885810612145229547705277755460305576937514985995397313194226035021877709267957960880393983416036800549220965601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2066675442133174338683471427265226242239591719047977512800260308602732892428368848687731882718491019261055274632259668251290492071239401 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanP6) = N3.frac (2066675442133174338683471427265226242239591719047977512800260308602732892428368848687731882718491019261055274632259668251290492071239401) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2066675442133174338683471427265226242239591719047977512800260308602732892428368848687731882718491019261055274632259668251290492071239401 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2066675442133174338683471427265226242239591719047977512800260308602732892428368848687731882718491019261055274632259668251290492071239401 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanP6) / (13 : Rat)) = N3.frac (2066675442133174338683471427265226242239591719047977512800260308602732892428368848687731882718491019261055274632259668251290492071239401) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((223848467752451030586888590629072830992175504065672434680152586103840800257510917606269403256869243848269320606218275488942849537597 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2066675442133174338683471427265226242239591719047977512800260308602732892428368848687731882718491019261055274632259668251290492071239401 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanH0) - ((q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanP6) / (13 : Rat))) = N3.frac (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((223848467752451030586888590629072830992175504065672434680152586103840800257510917606269403256869243848269320606218275488942849537597 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2066675442133174338683471427265226242239591719047977512800260308602732892428368848687731882718491019261055274632259668251290492071239401 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (879502625128109945972663356425498293304605534060659622058181940036653962094805750742698046859549007651818903777585957843323370467080836803368808279149846449 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanH0) + ((q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanP6) / (13 : Rat))) = N3.frac (879502625128109945972663356425498293304605534060659622058181940036653962094805750742698046859549007651818903777585957843323370467080836803368808279149846449) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51273987603 : Int) * 549755813888 - (25636993801 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G023082E2AtanUp - q11EdgeS004G023082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((879502625128109945972663356425498293304605534060659622058181940036653962094805750742698046859549007651818903777585957843323370467080836803368808279149846449 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanH0) + ((q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G023082E2AtanUp - q11EdgeS004G023082E2AtanDown)) = N3.frac (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G023082E2AtanSeries.lo = N3.frac (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_604c600c7afade0e
  have hBridge52 : q11EdgeS004G023082E2AtanSeries.hi = N3.frac (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a5192587f6a77e5
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanH0) - ((q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanP6) / (13 : Rat))) = q11EdgeS004G023082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanH0) + ((q11EdgeS004G023082E2AtanDown * q11EdgeS004G023082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G023082E2AtanUp - q11EdgeS004G023082E2AtanDown)) = q11EdgeS004G023082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_85e29bbcb93ec975 : q11EdgeS004G023082E2AtanShifted.lo = N3.frac (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29b59af797af0989 : q11EdgeS004G023082E2AtanShifted.hi = N3.frac (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E2AtanShifted_exact : atanS q11EdgeS004G023082E2AtanReduced = q11EdgeS004G023082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082E2AtanReduced q11EdgeS004G023082E2AtanRatio q11EdgeS004G023082E2AtanIndex q11EdgeS004G023082E2AtanSeries q11EdgeS004G023082E2AtanShifted
    q11EdgeS004G023082E2AtanIndex_exact q11EdgeS004G023082E2AtanRatio_exact q11EdgeS004G023082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082E2AtanSeries.lo = N3.frac (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_604c600c7afade0e
  have hBridge5 : q11EdgeS004G023082E2AtanSeries.hi = N3.frac (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a5192587f6a77e5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G023082E2AtanSeries.lo) = N3.frac (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G023082E2AtanSeries.hi) = N3.frac (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G023082E2AtanShifted.lo = N3.frac (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85e29bbcb93ec975
  have hBridge17 : q11EdgeS004G023082E2AtanShifted.hi = N3.frac (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29b59af797af0989
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G023082E2AtanSeries.lo) = q11EdgeS004G023082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G023082E2AtanSeries.hi) = q11EdgeS004G023082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G023082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d022587468f28ec8 : q11EdgeS004G023082E2AtanPositive.lo = N3.frac (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7cff6a796d06edcb : q11EdgeS004G023082E2AtanPositive.hi = N3.frac (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G023082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082E2AtanPositive_exact : atanP q11EdgeS004G023082E2AtanMagnitude = q11EdgeS004G023082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082E2AtanMagnitude q11EdgeS004G023082E2AtanReduced q11EdgeS004G023082E2AtanShifted q11EdgeS004G023082E2AtanPositive
    q11EdgeS004G023082E2AtanReduced_exact q11EdgeS004G023082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082E2AtanMagnitude = N3.frac (13703353450259854001) (293852636837500000000) := rfl
  have hInt5 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (13703353450259854001 : Int) * 1 ≤ (1 : Int) * 293852636837500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280149283387240145999 rfl
  have hBridge8 : q11EdgeS004G023082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082E2AtanShifted.lo = N3.frac (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85e29bbcb93ec975
  have hBridge10 : q11EdgeS004G023082E2AtanShifted.hi = N3.frac (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29b59af797af0989
  have hBridge11 : q11EdgeS004G023082E2AtanPositive.lo = N3.frac (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d022587468f28ec8
  have hBridge12 : q11EdgeS004G023082E2AtanPositive.hi = N3.frac (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7cff6a796d06edcb
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G023082E2AtanShifted.lo = q11EdgeS004G023082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G023082E2AtanShifted.hi = q11EdgeS004G023082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G023082E2AtanValue_exact : atanI q11EdgeS004G023082E2AtanArgument = q11EdgeS004G023082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082E2AtanArgument q11EdgeS004G023082E2AtanMagnitude q11EdgeS004G023082E2AtanPositive q11EdgeS004G023082E2AtanValue
    q11EdgeS004G023082E2AtanMagnitude_exact q11EdgeS004G023082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082E2AtanArgument = N3.frac (13703353450259854001) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (0 : Int) * 293852636837500000000 ≤ (13703353450259854001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13703353450259854001 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082E2AtanPositive.lo = N3.frac (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d022587468f28ec8
  have hBridge10 : q11EdgeS004G023082E2AtanPositive.hi = N3.frac (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7cff6a796d06edcb
  have hInt11 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (51236867922 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) ≤ (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15000176579909819078103639015872142828801692041078894492871998388673746714065184380208983290126224408374592787849149434824085422087557607902898667290596737024 rfl
  have hInt13 : (879502625128109931650602542442600126228148543112641763337811327034169798389001812125759102330952886245836956538443194364210317265521335821925698225460797519 : Int) * 1099511627776 < ((51236867922 : Int)+1) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3873408051473439870343609610508555259082934002314366747739183649840217683893031981354780077402780744759703620026171320198019067014446555948260823943123828735 rfl
  have hBridge14 : (rdn q11EdgeS004G023082E2AtanPositive.lo) = N3.frac (51236867922) 1099511627776 := root129_rdn_cert (51236867922 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt16 : ((51236867924 : Int)-1) * ((45045 * 2 ^ 507 : Nat) : Int) < (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15000192327182217767303544524154179992911705283431583605228311956504295641487709405253073717297552960954601803619707537200060567912341112574455610060207816703 rfl
  have hInt17 : (879502625145275371198369395251497322505781458894942532621700449007656247891476267097084807401336017956078546824570138032820899926104940082723488554006028209 : Int) * 1099511627776 ≤ (51236867924 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3873392304201041181143704102226518094972920759961677635382870082009668756470506956310689650231452192179694604255613217822043921189663051276703881173512749056 rfl
  have hBridge18 : (rup q11EdgeS004G023082E2AtanPositive.hi) = N3.frac (51236867924) 1099511627776 := root129_rup_cert (51236867924 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082E2AtanValue.lo = N3.frac (25618433961) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G023082E2AtanValue.hi = N3.frac (12809216981) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (51236867922 : Int) * 549755813888 = (25618433961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082E2AtanPositive.lo) = q11EdgeS004G023082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (51236867924 : Int) * 274877906944 = (12809216981 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082E2AtanPositive.hi) = q11EdgeS004G023082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082E2 : EV := ⟨⟨((-2238035777 : Rat) / 274877906944), ((-4476071553 : Rat) / 549755813888)⟩, ⟨((-118888281541 : Rat) / 549755813888), ((-475553126149 : Rat) / 2199023255552)⟩, ⟨((25618433961 : Rat) / 549755813888), ((12809216981 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G023082E2AtU_exact : edge q11EdgeS004G023082E2U q11EdgeS004G023082Y = q11EdgeS004G023082E2 := by
  refine q11Edge082_exact q11EdgeS004G023082E2U q11EdgeS004G023082Y q11EdgeS004G023082E2LogArgument q11EdgeS004G023082E2AtanArgument q11EdgeS004G023082E2LogValue q11EdgeS004G023082E2AtanValue q11EdgeS004G023082E2
    q11EdgeS004G023082E2LogArgument_exact q11EdgeS004G023082E2AtanArgument_exact q11EdgeS004G023082E2LogValue_exact q11EdgeS004G023082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082E2U = N3.frac (13703353450259854001) (365191213166096245000) := rfl
  have hBridge5 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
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
  have hInt17 : 0 < (365191213166096245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365191213166096244999 rfl
  have hInt18 : (0 : Int) * 365191213166096245000 ≤ (13703353450259854001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13703353450259854001 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082E2LogValue.lo = N3.frac (-118888281541) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G023082E2LogValue.hi = N3.frac (-475553126149) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-118888281541 : Int) * (549755813888 : Int) = (-118888281541 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E2LogValue.lo) = N3.frac (-118888281541) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-475553126149 : Int) * (2199023255552 : Int) = (-475553126149 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E2LogValue.hi) = N3.frac (-475553126149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082E2AtanValue.lo = N3.frac (25618433961) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G023082E2AtanValue.hi = N3.frac (12809216981) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-118888281541 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-668644095429 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E2LogValue.lo) - (1 : Rat)) = N3.frac (-668644095429) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13703353450259854001 : Int) * (-668644095429 : Int) * (200765992618873342497715650560000 : Int) = (-9162666372092866223492251461429 : Int) * 365191213166096245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E2LogValue.lo) - (1 : Rat))) = N3.frac (-9162666372092866223492251461429) (200765992618873342497715650560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (25618433961 : Int) * (1254787453867958390610722816 : Int) = (47050277319295060239609375 : Int) * 73038242633219249 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082E2AtanValue.lo) = N3.frac (47050277319295060239609375) (1254787453867958390610722816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9162666372092866223492251461429 : Int) * 1254787453867958390610722816 + (47050277319295060239609375 : Int) * 200765992618873342497715650560000) * (200765992618873342497715650560000 : Int) = (-1634622001005656585154751461429 : Int) * 200765992618873342497715650560000 * 1254787453867958390610722816 := rfl
  have hBridge57 : ((q11EdgeS004G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082E2AtanValue.lo)) = N3.frac (-1634622001005656585154751461429) (200765992618873342497715650560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-475553126149 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2674576381701 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2674576381701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (13703353450259854001 : Int) * (-2674576381701 : Int) * (803063970475493369990862602240000 : Int) = (-36650665488165914592215108035701 : Int) * 365191213166096245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E2LogValue.hi) - (1 : Rat))) = N3.frac (-36650665488165914592215108035701) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (627393726933979195305361408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (12809216981 : Int) * (627393726933979195305361408 : Int) = (23525138660565819609921875 : Int) * 73038242633219249 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082E2AtanValue.hi) = N3.frac (23525138660565819609921875) (627393726933979195305361408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (627393726933979195305361408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-36650665488165914592215108035701 : Int) * 627393726933979195305361408 + (23525138660565819609921875 : Int) * 803063970475493369990862602240000) * (803063970475493369990862602240000 : Int) = (-6538488002641665491515108035701 : Int) * 803063970475493369990862602240000 * 627393726933979195305361408 := rfl
  have hBridge77 : ((q11EdgeS004G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082E2AtanValue.hi)) = N3.frac (-6538488002641665491515108035701) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (200765992618873342497715650560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-8952143108 : Int) * 200765992618873342497715650560000 ≤ (-1634622001005656585154751461429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19634082838694330687925671428096 rfl
  have hInt80 : (-1634622001005656585154751461429 : Int) * 1099511627776 < ((-8952143108 : Int)+1) * 200765992618873342497715650560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181131909780179011809789979131903 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082E2AtanValue.lo))) = N3.frac (-8952143108) 1099511627776 := root129_rdn_cert (-8952143108 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (803063970475493369990862602240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-8952143106 : Int)-1) * 803063970475493369990862602240000 < (-6538488002641665491515108035701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793854871972437744796794328449023 rfl
  have hInt84 : (-6538488002641665491515108035701 : Int) * 1099511627776 ≤ (-8952143106 : Int) * 803063970475493369990862602240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9209098503055625194068273790976 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082E2AtanValue.hi))) = N3.frac (-8952143106) 1099511627776 := root129_rup_cert (-8952143106 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082E2.g.lo = N3.frac (-2238035777) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-8952143108 : Int) * 274877906944 = (-2238035777 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082E2AtanValue.lo))) = q11EdgeS004G023082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082E2.g.hi = N3.frac (-4476071553) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-8952143106 : Int) * 549755813888 = (-4476071553 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082E2AtanValue.hi))) = q11EdgeS004G023082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082E2.l.lo = N3.frac (-118888281541) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-118888281541 : Int) * 549755813888 = (-118888281541 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E2LogValue.lo) = q11EdgeS004G023082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082E2.l.hi = N3.frac (-475553126149) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-475553126149 : Int) * 2199023255552 = (-475553126149 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082E2LogValue.hi) = q11EdgeS004G023082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082E2.a.lo = N3.frac (25618433961) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (25618433961 : Int) * 549755813888 = (25618433961 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G023082E2AtanValue.lo = q11EdgeS004G023082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082E2.a.hi = N3.frac (12809216981) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (12809216981 : Int) * 274877906944 = (12809216981 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G023082E2AtanValue.hi = q11EdgeS004G023082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082E2_exact : edge (q11EdgeS004G023082X - 2) q11EdgeS004G023082Y = q11EdgeS004G023082E2 := by
  rw [q11EdgeS004G023082E2U_exact]
  exact q11EdgeS004G023082E2AtU_exact

end Li2Lean.P0.Q11Data
end
