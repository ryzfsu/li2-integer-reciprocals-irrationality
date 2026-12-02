/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G029.Coordinates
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
def q11EdgeS003G029082E2U : Rat := ((1671909042726101922929 : Rat) / 5167468587700631605000)
def q11EdgeS003G029082E2LogArgument : Rat := ((7186389950953721504146888450517191455939041 : Rat) / 26702731604872760189284668915924876025000000)
def q11EdgeS003G029082E2AtanArgument : Rat := ((1671909042726101922929 : Rat) / 2095497579050000000000)
theorem q11EdgeS003G029082E2U_exact : q11EdgeS003G029082X - 2 = q11EdgeS003G029082E2U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12006846218127365132929 : Int) * 1 - (2 : Int) * 5167468587700631605000) * (5167468587700631605000 : Int) = (1671909042726101922929 : Int) * 5167468587700631605000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082X - (2 : Rat)) = N3.frac (1671909042726101922929) (5167468587700631605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G029082E2U = N3.frac (1671909042726101922929) (5167468587700631605000) := rfl
  have hInt9 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1671909042726101922929 : Int) * 5167468587700631605000 = (1671909042726101922929 : Int) * 5167468587700631605000 := rfl
  have hBridge12 : (q11EdgeS003G029082X - (2 : Rat)) = q11EdgeS003G029082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G029082E2LogArgument_exact : q11EdgeS003G029082E2U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082E2LogArgument := by
  have hBridge1 : q11EdgeS003G029082E2U = N3.frac (1671909042726101922929) (5167468587700631605000) := rfl
  have hInt2 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1671909042726101922929 : Int) * (1671909042726101922929 : Int) * (26702731604872760189284668915924876025000000 : Int) = (2795279847149310505244388450517191455939041 : Int) * 5167468587700631605000 * 5167468587700631605000 := rfl
  have hBridge6 : (q11EdgeS003G029082E2U * q11EdgeS003G029082E2U) = N3.frac (2795279847149310505244388450517191455939041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E2U ^ 2) = (q11EdgeS003G029082E2U * q11EdgeS003G029082E2U) := pow_two q11EdgeS003G029082E2U
  have hBridge8 : (q11EdgeS003G029082E2U ^ 2) = N3.frac (2795279847149310505244388450517191455939041) (26702731604872760189284668915924876025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt10 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1068109264194910407571386756636995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (419099515810000000 : Int) * (419099515810000000 : Int) * (1068109264194910407571386756636995041 : Int) = (175644404152176439956100000000000000 : Int) * 1033493717540126321 * 1033493717540126321 := rfl
  have hBridge14 : (q11EdgeS003G029082Y * q11EdgeS003G029082Y) = N3.frac (175644404152176439956100000000000000) (1068109264194910407571386756636995041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G029082Y ^ 2) = (q11EdgeS003G029082Y * q11EdgeS003G029082Y) := pow_two q11EdgeS003G029082Y
  have hBridge16 : (q11EdgeS003G029082Y ^ 2) = N3.frac (175644404152176439956100000000000000) (1068109264194910407571386756636995041) := hBridge15.trans hBridge14
  have hInt17 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1068109264194910407571386756636995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2795279847149310505244388450517191455939041 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 26702731604872760189284668915924876025000000) * (26702731604872760189284668915924876025000000 : Int) = (7186389950953721504146888450517191455939041 : Int) * 26702731604872760189284668915924876025000000 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082E2U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (7186389950953721504146888450517191455939041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082E2LogArgument = N3.frac (7186389950953721504146888450517191455939041) (26702731604872760189284668915924876025000000) := rfl
  have hInt23 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7186389950953721504146888450517191455939041 : Int) * 26702731604872760189284668915924876025000000 = (7186389950953721504146888450517191455939041 : Int) * 26702731604872760189284668915924876025000000 := rfl
  have hBridge26 : ((q11EdgeS003G029082E2U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082E2AtanArgument_exact : q11EdgeS003G029082E2U / q11EdgeS003G029082Y = q11EdgeS003G029082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G029082E2U = N3.frac (1671909042726101922929) (5167468587700631605000) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1671909042726101922929 : Int) * 1033493717540126321 * (2095497579050000000000 : Int) = (1671909042726101922929 : Int) * 5167468587700631605000 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082E2U / q11EdgeS003G029082Y) = N3.frac (1671909042726101922929) (2095497579050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082E2AtanArgument = N3.frac (1671909042726101922929) (2095497579050000000000) := rfl
  have hInt10 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1671909042726101922929 : Int) * 2095497579050000000000 = (1671909042726101922929 : Int) * 2095497579050000000000 := rfl
  have hBridge13 : (q11EdgeS003G029082E2U / q11EdgeS003G029082Y) = q11EdgeS003G029082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082E2LogK : Int := -2
def q11EdgeS003G029082E2LogDown : Rat := ((1183627117963 : Rat) / 1099511627776)
def q11EdgeS003G029082E2LogUp : Rat := ((295906779491 : Rat) / 274877906944)
def q11EdgeS003G029082E2LogY : Rat := ((84115490187 : Rat) / 2283138745739)
theorem q11EdgeS003G029082E2LogK_exact : logRed q11EdgeS003G029082E2LogArgument = q11EdgeS003G029082E2LogK := by
  have hBridge1 : q11EdgeS003G029082E2LogArgument = N3.frac (7186389950953721504146888450517191455939041) (26702731604872760189284668915924876025000000) := rfl
  have hInt2 : (26702731604872760189284668915924876025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10475398507718280401424971181488177221921439 : Int) * 7186389950953721504146888450517191455939041 + (2819198413182754034645282987764417365867443 : Int) * 26702731604872760189284668915924876025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082E2LogArgument.num = (7186389950953721504146888450517191455939041 : Int) ∧ q11EdgeS003G029082E2LogArgument.den = (26702731604872760189284668915924876025000000 : Nat) := N3.canonical hInt2 (-10475398507718280401424971181488177221921439) (2819198413182754034645282987764417365867443) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7186389950953721504146888450517191455939041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7186389950953721504146888450517191455939041 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7186389950953721504146888450517191455939041 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26702731604872760189284668915924876025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26702731604872760189284668915924876025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26702731604872760189284668915924876025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7186389950953721504146888450517191455939041 : Int) * 4 * (6675682901218190047321167228981219006250000 : Int) = (7186389950953721504146888450517191455939041 : Int) * 26702731604872760189284668915924876025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G029082E2LogArgument / pow2z (-2 : Int)) = N3.frac (7186389950953721504146888450517191455939041) (6675682901218190047321167228981219006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (6675682901218190047321167228981219006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6675682901218190047321167228981219006249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (7186389950953721504146888450517191455939041 : Int) * 3 ≤ (4 : Int) * 6675682901218190047321167228981219006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5143561752011595676844003564373301657182877 rfl
  have hBridge43 : (q11EdgeS003G029082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (6675682901218190047321167228981219006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6675682901218190047321167228981219006249999 rfl
  have hInt46 : (2 : Int) * 6675682901218190047321167228981219006250000 ≤ (7186389950953721504146888450517191455939041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8207804050424784417798330893589136355317123 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G029082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (142 : Int) - 144 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G029082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7186389950953721504146888450517191455939041 : Int) - (Nat.log2 26702731604872760189284668915924876025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G029082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G029082E2LogDown_exact : rdn (q11EdgeS003G029082E2LogArgument / pow2z q11EdgeS003G029082E2LogK) = q11EdgeS003G029082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G029082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G029082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G029082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G029082E2LogArgument = N3.frac (7186389950953721504146888450517191455939041) (26702731604872760189284668915924876025000000) := rfl
  have hInt11 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7186389950953721504146888450517191455939041 : Int) * 4 * (6675682901218190047321167228981219006250000 : Int) = (7186389950953721504146888450517191455939041 : Int) * 26702731604872760189284668915924876025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082E2LogArgument / pow2z q11EdgeS003G029082E2LogK) = N3.frac (7186389950953721504146888450517191455939041) (6675682901218190047321167228981219006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6675682901218190047321167228981219006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1183627117963 : Int) * 6675682901218190047321167228981219006250000 ≤ (7186389950953721504146888450517191455939041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2450427127556698549448465769167968269652816 rfl
  have hInt19 : (7186389950953721504146888450517191455939041 : Int) * 1099511627776 < ((1183627117963 : Int)+1) * 6675682901218190047321167228981219006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4225255773661491497872701459813250736597183 rfl
  have hBridge20 : (rdn (q11EdgeS003G029082E2LogArgument / pow2z q11EdgeS003G029082E2LogK)) = N3.frac (1183627117963) 1099511627776 := root129_rdn_cert (1183627117963 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G029082E2LogDown = N3.frac (1183627117963) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1183627117963 : Int) * 1099511627776 = (1183627117963 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G029082E2LogArgument / pow2z q11EdgeS003G029082E2LogK)) = q11EdgeS003G029082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G029082E2LogUp_exact : rup (q11EdgeS003G029082E2LogArgument / pow2z q11EdgeS003G029082E2LogK) = q11EdgeS003G029082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G029082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G029082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G029082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G029082E2LogArgument = N3.frac (7186389950953721504146888450517191455939041) (26702731604872760189284668915924876025000000) := rfl
  have hInt18 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6675682901218190047321167228981219006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7186389950953721504146888450517191455939041 : Int) * 4 * (6675682901218190047321167228981219006250000 : Int) = (7186389950953721504146888450517191455939041 : Int) * 26702731604872760189284668915924876025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G029082E2LogArgument / pow2z q11EdgeS003G029082E2LogK) = N3.frac (7186389950953721504146888450517191455939041) (6675682901218190047321167228981219006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6675682901218190047321167228981219006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1183627117964 : Int)-1) * 6675682901218190047321167228981219006250000 < (7186389950953721504146888450517191455939041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2450427127556698549448465769167968269652815 rfl
  have hInt26 : (7186389950953721504146888450517191455939041 : Int) * 1099511627776 ≤ (1183627117964 : Int) * 6675682901218190047321167228981219006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4225255773661491497872701459813250736597184 rfl
  have hBridge27 : (rup (q11EdgeS003G029082E2LogArgument / pow2z q11EdgeS003G029082E2LogK)) = N3.frac (1183627117964) 1099511627776 := root129_rup_cert (1183627117964 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G029082E2LogUp = N3.frac (295906779491) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1183627117964 : Int) * 274877906944 = (295906779491 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G029082E2LogArgument / pow2z q11EdgeS003G029082E2LogK)) = q11EdgeS003G029082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G029082E2LogY_exact : logCoordinate q11EdgeS003G029082E2LogDown = q11EdgeS003G029082E2LogY := by
  have hBridge1 : q11EdgeS003G029082E2LogDown = N3.frac (1183627117963) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1183627117963 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (84115490187 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082E2LogDown - (1 : Rat)) = N3.frac (84115490187) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1183627117963 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2283138745739 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082E2LogDown + (1 : Rat)) = N3.frac (2283138745739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84115490187 : Int) * 1099511627776 * (2283138745739 : Int) = (84115490187 : Int) * 1099511627776 * (2283138745739 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082E2LogDown - (1 : Rat)) / (q11EdgeS003G029082E2LogDown + (1 : Rat))) = N3.frac (84115490187) (2283138745739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082E2LogDown = ((q11EdgeS003G029082E2LogDown - (1 : Rat)) / (q11EdgeS003G029082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082E2LogDown = N3.frac (84115490187) (2283138745739) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082E2LogY = N3.frac (84115490187) (2283138745739) := rfl
  have hInt23 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84115490187 : Int) * 2283138745739 = (84115490187 : Int) * 2283138745739 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082E2LogDown = q11EdgeS003G029082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082E2LogH0 : Rat := ((1482451118916968859378304362269442092276844610378352795926985331567160925913833748682932411655229805363522181141328668242284332 : Rat) / 1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385)
def q11EdgeS003G029082E2LogH1 : Rat := ((284493961460730008255205283396482426024400774428868493450062983313727410520514891492861454631603071489 : Rat) / 852786699497622690975360346690172743953035203919490264202574839641994871922390977535627384592418427555)
def q11EdgeS003G029082E2LogH2 : Rat := ((10917063864905431465604288787158972703362070415544064531768771421635520607072 : Rat) / 54532392891578146574241991509909102158678549140369736171216314287363504930985)
def q11EdgeS003G029082E2LogH3 : Rat := ((299213136145809899162862967664516133018672048893575 : Rat) / 2092280667299314111551091640016238977105621157031357)
def q11EdgeS003G029082E2LogH4 : Rat := ((57403626596445788636872052 : Rat) / 516059530697170754974955979)
def q11EdgeS003G029082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082E2LogP1 : Rat := ((7075415689399293294969 : Rat) / 5212722532294654090656121)
def q11EdgeS003G029082E2LogP2 : Rat := ((50061507177797676808631769872689200840710961 : Rat) / 27172476198692391059105086233977129572800274766641)
def q11EdgeS003G029082E2LogP3 : Rat := ((354205973320765019111681753674814640102318540022218013534244455209 : Rat) / 141642578939164017075953224701062603009554673091869444600561855291853259561)
def q11EdgeS003G029082E2LogP4 : Rat := ((2506154500912688315890127894354714573570566125145550394680496486238770679437319945543521 : Rat) / 738343462768504494350961339125690687405225284778779449526038822200861360971767080117426307006422881)
def q11EdgeS003G029082E2LogP5 : Rat := ((17732084875816290417786815939365358712073840226607279782406588602844184517355108745079768451663705147679845849 : Rat) / 3848779604945842399260468111900407617643095346409808689045425218278305297808456393978506218088044150515818716135594477104601)
def q11EdgeS003G029082E2LogP6 : Rat := ((125461871536110500500523859939185651075556405860697056441363361545811517276189725760073031595256824965568419507440097355561207233681 : Rat) / 20062620168537309968977124078384933093803814221708656609771691914966863095881129718941138150105454150128253311395532508506403152679616426380437912721)
theorem q11EdgeS003G029082E2LogH6_exact : hsum (q11EdgeS003G029082E2LogY ^ 2) 6 0 = q11EdgeS003G029082E2LogH6 := by
  have hBridge1 : q11EdgeS003G029082E2LogY = N3.frac (84115490187) (2283138745739) := rfl
  have hInt2 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84115490187 : Int) * (84115490187 : Int) * (5212722532294654090656121 : Int) = (7075415689399293294969 : Int) * 2283138745739 * 2283138745739 := rfl
  have hBridge6 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) = N3.frac (7075415689399293294969) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E2LogY ^ 2) = (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) := pow_two q11EdgeS003G029082E2LogY
  have hBridge8 : (q11EdgeS003G029082E2LogY ^ 2) = N3.frac (7075415689399293294969) (5212722532294654090656121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082E2LogH5_exact : hsum (q11EdgeS003G029082E2LogY ^ 2) 5 1 = q11EdgeS003G029082E2LogH5 := by
  have hBridge1 : q11EdgeS003G029082E2LogY = N3.frac (84115490187) (2283138745739) := rfl
  have hInt2 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84115490187 : Int) * (84115490187 : Int) * (5212722532294654090656121 : Int) = (7075415689399293294969 : Int) * 2283138745739 * 2283138745739 := rfl
  have hBridge6 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) = N3.frac (7075415689399293294969) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E2LogY ^ 2) = (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) := pow_two q11EdgeS003G029082E2LogY
  have hBridge8 : (q11EdgeS003G029082E2LogY ^ 2) = N3.frac (7075415689399293294969) (5212722532294654090656121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7075415689399293294969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5212722532294654090656121 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH6)) = q11EdgeS003G029082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082E2LogY ^ 2) 5 0 q11EdgeS003G029082E2LogH6 q11EdgeS003G029082E2LogH5 q11EdgeS003G029082E2LogH6_exact hBridge32
theorem q11EdgeS003G029082E2LogH4_exact : hsum (q11EdgeS003G029082E2LogY ^ 2) 4 2 = q11EdgeS003G029082E2LogH4 := by
  have hBridge1 : q11EdgeS003G029082E2LogY = N3.frac (84115490187) (2283138745739) := rfl
  have hInt2 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84115490187 : Int) * (84115490187 : Int) * (5212722532294654090656121 : Int) = (7075415689399293294969 : Int) * 2283138745739 * 2283138745739 := rfl
  have hBridge6 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) = N3.frac (7075415689399293294969) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E2LogY ^ 2) = (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) := pow_two q11EdgeS003G029082E2LogY
  have hBridge8 : (q11EdgeS003G029082E2LogY ^ 2) = N3.frac (7075415689399293294969) (5212722532294654090656121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E2LogH4 = N3.frac (57403626596445788636872052) (516059530697170754974955979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57339947855241194997217331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7075415689399293294969 : Int) * (1 : Int) * (57339947855241194997217331 : Int) = (7075415689399293294969 : Int) * 5212722532294654090656121 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH5) = N3.frac (7075415689399293294969) (57339947855241194997217331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57339947855241194997217331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (516059530697170754974955979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57339947855241194997217331 + (7075415689399293294969 : Int) * 9) * (516059530697170754974955979 : Int) = (57403626596445788636872052 : Int) * 9 * 57339947855241194997217331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH5)) = N3.frac (57403626596445788636872052) (516059530697170754974955979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (516059530697170754974955979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (516059530697170754974955979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57403626596445788636872052 : Int) * 516059530697170754974955979 = (57403626596445788636872052 : Int) * 516059530697170754974955979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH5)) = q11EdgeS003G029082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082E2LogY ^ 2) 4 1 q11EdgeS003G029082E2LogH5 q11EdgeS003G029082E2LogH4 q11EdgeS003G029082E2LogH5_exact hBridge32
theorem q11EdgeS003G029082E2LogH3_exact : hsum (q11EdgeS003G029082E2LogY ^ 2) 3 3 = q11EdgeS003G029082E2LogH3 := by
  have hBridge1 : q11EdgeS003G029082E2LogY = N3.frac (84115490187) (2283138745739) := rfl
  have hInt2 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84115490187 : Int) * (84115490187 : Int) * (5212722532294654090656121 : Int) = (7075415689399293294969 : Int) * 2283138745739 * 2283138745739 := rfl
  have hBridge6 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) = N3.frac (7075415689399293294969) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E2LogY ^ 2) = (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) := pow_two q11EdgeS003G029082E2LogY
  have hBridge8 : (q11EdgeS003G029082E2LogY ^ 2) = N3.frac (7075415689399293294969) (5212722532294654090656121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E2LogH3 = N3.frac (299213136145809899162862967664516133018672048893575) (2092280667299314111551091640016238977105621157031357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082E2LogH4 = N3.frac (57403626596445788636872052) (516059530697170754974955979) := rfl
  have hInt19 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (516059530697170754974955979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (298897238185616301650155948573748425300803022433051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7075415689399293294969 : Int) * (57403626596445788636872052 : Int) * (298897238185616301650155948573748425300803022433051 : Int) = (45128280027656787529574155823958245409860922932 : Int) * 5212722532294654090656121 * 516059530697170754974955979 := rfl
  have hBridge23 : ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH4) = N3.frac (45128280027656787529574155823958245409860922932) (298897238185616301650155948573748425300803022433051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (298897238185616301650155948573748425300803022433051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2092280667299314111551091640016238977105621157031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 298897238185616301650155948573748425300803022433051 + (45128280027656787529574155823958245409860922932 : Int) * 7) * (2092280667299314111551091640016238977105621157031357 : Int) = (299213136145809899162862967664516133018672048893575 : Int) * 7 * 298897238185616301650155948573748425300803022433051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH4)) = N3.frac (299213136145809899162862967664516133018672048893575) (2092280667299314111551091640016238977105621157031357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2092280667299314111551091640016238977105621157031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2092280667299314111551091640016238977105621157031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299213136145809899162862967664516133018672048893575 : Int) * 2092280667299314111551091640016238977105621157031357 = (299213136145809899162862967664516133018672048893575 : Int) * 2092280667299314111551091640016238977105621157031357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH4)) = q11EdgeS003G029082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082E2LogY ^ 2) 3 2 q11EdgeS003G029082E2LogH4 q11EdgeS003G029082E2LogH3 q11EdgeS003G029082E2LogH4_exact hBridge32
theorem q11EdgeS003G029082E2LogH2_exact : hsum (q11EdgeS003G029082E2LogY ^ 2) 2 4 = q11EdgeS003G029082E2LogH2 := by
  have hBridge1 : q11EdgeS003G029082E2LogY = N3.frac (84115490187) (2283138745739) := rfl
  have hInt2 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84115490187 : Int) * (84115490187 : Int) * (5212722532294654090656121 : Int) = (7075415689399293294969 : Int) * 2283138745739 * 2283138745739 := rfl
  have hBridge6 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) = N3.frac (7075415689399293294969) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E2LogY ^ 2) = (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) := pow_two q11EdgeS003G029082E2LogY
  have hBridge8 : (q11EdgeS003G029082E2LogY ^ 2) = N3.frac (7075415689399293294969) (5212722532294654090656121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E2LogH2 = N3.frac (10917063864905431465604288787158972703362070415544064531768771421635520607072) (54532392891578146574241991509909102158678549140369736171216314287363504930985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082E2LogH3 = N3.frac (299213136145809899162862967664516133018672048893575) (2092280667299314111551091640016238977105621157031357) := rfl
  have hInt19 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2092280667299314111551091640016238977105621157031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10906478578315629314848398301981820431735709828073947234243262857472700986197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7075415689399293294969 : Int) * (299213136145809899162862967664516133018672048893575 : Int) * (10906478578315629314848398301981820431735709828073947234243262857472700986197 : Int) = (2117057317960430151178097035430454325272117494023459505101712832563924175 : Int) * 5212722532294654090656121 * 2092280667299314111551091640016238977105621157031357 := rfl
  have hBridge23 : ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH3) = N3.frac (2117057317960430151178097035430454325272117494023459505101712832563924175) (10906478578315629314848398301981820431735709828073947234243262857472700986197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10906478578315629314848398301981820431735709828073947234243262857472700986197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54532392891578146574241991509909102158678549140369736171216314287363504930985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10906478578315629314848398301981820431735709828073947234243262857472700986197 + (2117057317960430151178097035430454325272117494023459505101712832563924175 : Int) * 5) * (54532392891578146574241991509909102158678549140369736171216314287363504930985 : Int) = (10917063864905431465604288787158972703362070415544064531768771421635520607072 : Int) * 5 * 10906478578315629314848398301981820431735709828073947234243262857472700986197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH3)) = N3.frac (10917063864905431465604288787158972703362070415544064531768771421635520607072) (54532392891578146574241991509909102158678549140369736171216314287363504930985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54532392891578146574241991509909102158678549140369736171216314287363504930985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54532392891578146574241991509909102158678549140369736171216314287363504930985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10917063864905431465604288787158972703362070415544064531768771421635520607072 : Int) * 54532392891578146574241991509909102158678549140369736171216314287363504930985 = (10917063864905431465604288787158972703362070415544064531768771421635520607072 : Int) * 54532392891578146574241991509909102158678549140369736171216314287363504930985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH3)) = q11EdgeS003G029082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082E2LogY ^ 2) 2 3 q11EdgeS003G029082E2LogH3 q11EdgeS003G029082E2LogH2 q11EdgeS003G029082E2LogH3_exact hBridge32
theorem q11EdgeS003G029082E2LogH1_exact : hsum (q11EdgeS003G029082E2LogY ^ 2) 1 5 = q11EdgeS003G029082E2LogH1 := by
  have hBridge1 : q11EdgeS003G029082E2LogY = N3.frac (84115490187) (2283138745739) := rfl
  have hInt2 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84115490187 : Int) * (84115490187 : Int) * (5212722532294654090656121 : Int) = (7075415689399293294969 : Int) * 2283138745739 * 2283138745739 := rfl
  have hBridge6 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) = N3.frac (7075415689399293294969) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E2LogY ^ 2) = (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) := pow_two q11EdgeS003G029082E2LogY
  have hBridge8 : (q11EdgeS003G029082E2LogY ^ 2) = N3.frac (7075415689399293294969) (5212722532294654090656121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E2LogH1 = N3.frac (284493961460730008255205283396482426024400774428868493450062983313727410520514891492861454631603071489) (852786699497622690975360346690172743953035203919490264202574839641994871922390977535627384592418427555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082E2LogH2 = N3.frac (10917063864905431465604288787158972703362070415544064531768771421635520607072) (54532392891578146574241991509909102158678549140369736171216314287363504930985) := rfl
  have hInt19 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54532392891578146574241991509909102158678549140369736171216314287363504930985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (284262233165874230325120115563390914651011734639830088067524946547331623974130325845209128197472809185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7075415689399293294969 : Int) * (10917063864905431465604288787158972703362070415544064531768771421635520607072 : Int) * (284262233165874230325120115563390914651011734639830088067524946547331623974130325845209128197472809185 : Int) = (77242764951925976695055944363837124463013263012801794179345588798595515461521882550775478043420768 : Int) * 5212722532294654090656121 * 54532392891578146574241991509909102158678549140369736171216314287363504930985 := rfl
  have hBridge23 : ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH2) = N3.frac (77242764951925976695055944363837124463013263012801794179345588798595515461521882550775478043420768) (284262233165874230325120115563390914651011734639830088067524946547331623974130325845209128197472809185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (284262233165874230325120115563390914651011734639830088067524946547331623974130325845209128197472809185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (852786699497622690975360346690172743953035203919490264202574839641994871922390977535627384592418427555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 284262233165874230325120115563390914651011734639830088067524946547331623974130325845209128197472809185 + (77242764951925976695055944363837124463013263012801794179345588798595515461521882550775478043420768 : Int) * 3) * (852786699497622690975360346690172743953035203919490264202574839641994871922390977535627384592418427555 : Int) = (284493961460730008255205283396482426024400774428868493450062983313727410520514891492861454631603071489 : Int) * 3 * 284262233165874230325120115563390914651011734639830088067524946547331623974130325845209128197472809185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH2)) = N3.frac (284493961460730008255205283396482426024400774428868493450062983313727410520514891492861454631603071489) (852786699497622690975360346690172743953035203919490264202574839641994871922390977535627384592418427555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (852786699497622690975360346690172743953035203919490264202574839641994871922390977535627384592418427555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (852786699497622690975360346690172743953035203919490264202574839641994871922390977535627384592418427555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284493961460730008255205283396482426024400774428868493450062983313727410520514891492861454631603071489 : Int) * 852786699497622690975360346690172743953035203919490264202574839641994871922390977535627384592418427555 = (284493961460730008255205283396482426024400774428868493450062983313727410520514891492861454631603071489 : Int) * 852786699497622690975360346690172743953035203919490264202574839641994871922390977535627384592418427555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH2)) = q11EdgeS003G029082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082E2LogY ^ 2) 1 4 q11EdgeS003G029082E2LogH2 q11EdgeS003G029082E2LogH1 q11EdgeS003G029082E2LogH2_exact hBridge32
theorem q11EdgeS003G029082E2LogH0_exact : hsum (q11EdgeS003G029082E2LogY ^ 2) 0 6 = q11EdgeS003G029082E2LogH0 := by
  have hBridge1 : q11EdgeS003G029082E2LogY = N3.frac (84115490187) (2283138745739) := rfl
  have hInt2 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84115490187 : Int) * (84115490187 : Int) * (5212722532294654090656121 : Int) = (7075415689399293294969 : Int) * 2283138745739 * 2283138745739 := rfl
  have hBridge6 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) = N3.frac (7075415689399293294969) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E2LogY ^ 2) = (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) := pow_two q11EdgeS003G029082E2LogY
  have hBridge8 : (q11EdgeS003G029082E2LogY ^ 2) = N3.frac (7075415689399293294969) (5212722532294654090656121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E2LogH0 = N3.frac (1482451118916968859378304362269442092276844610378352795926985331567160925913833748682932411655229805363522181141328668242284332) (1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082E2LogH1 = N3.frac (284493961460730008255205283396482426024400774428868493450062983313727410520514891492861454631603071489) (852786699497622690975360346690172743953035203919490264202574839641994871922390977535627384592418427555) := rfl
  have hInt19 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (852786699497622690975360346690172743953035203919490264202574839641994871922390977535627384592418427555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7075415689399293294969 : Int) * (284493961460730008255205283396482426024400774428868493450062983313727410520514891492861454631603071489 : Int) * (1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385 : Int) = (670971012819535663024139187785159484252902010576450644496622530013386257578037001207517691332807414931975429124794557012947 : Int) * 5212722532294654090656121 * 852786699497622690975360346690172743953035203919490264202574839641994871922390977535627384592418427555 := rfl
  have hBridge23 : ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH1) = N3.frac (670971012819535663024139187785159484252902010576450644496622530013386257578037001207517691332807414931975429124794557012947) (1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385 + (670971012819535663024139187785159484252902010576450644496622530013386257578037001207517691332807414931975429124794557012947 : Int) * 1) * (1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385 : Int) = (1482451118916968859378304362269442092276844610378352795926985331567160925913833748682932411655229805363522181141328668242284332 : Int) * 1 * 1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH1)) = N3.frac (1482451118916968859378304362269442092276844610378352795926985331567160925913833748682932411655229805363522181141328668242284332) (1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1482451118916968859378304362269442092276844610378352795926985331567160925913833748682932411655229805363522181141328668242284332 : Int) * 1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385 = (1482451118916968859378304362269442092276844610378352795926985331567160925913833748682932411655229805363522181141328668242284332 : Int) * 1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082E2LogY ^ 2) * q11EdgeS003G029082E2LogH1)) = q11EdgeS003G029082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082E2LogY ^ 2) 0 5 q11EdgeS003G029082E2LogH1 q11EdgeS003G029082E2LogH0 q11EdgeS003G029082E2LogH1_exact hBridge32
theorem q11EdgeS003G029082E2LogP0_exact : (q11EdgeS003G029082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082E2LogP0 := by
  have hBridge1 : q11EdgeS003G029082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082E2LogP1_exact : (q11EdgeS003G029082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082E2LogP1 := by
  have hBridge1 : q11EdgeS003G029082E2LogP1 = N3.frac (7075415689399293294969) (5212722532294654090656121) := rfl
  have hBridge2 : q11EdgeS003G029082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082E2LogY = N3.frac (84115490187) (2283138745739) := rfl
  have hInt4 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84115490187 : Int) * (84115490187 : Int) * (5212722532294654090656121 : Int) = (7075415689399293294969 : Int) * 2283138745739 * 2283138745739 := rfl
  have hBridge8 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) = N3.frac (7075415689399293294969) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E2LogY ^ 2) = (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) := pow_two q11EdgeS003G029082E2LogY
  have hBridge10 : (q11EdgeS003G029082E2LogY ^ 2) = N3.frac (7075415689399293294969) (5212722532294654090656121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7075415689399293294969 : Int) * (5212722532294654090656121 : Int) = (7075415689399293294969 : Int) * 1 * 5212722532294654090656121 := rfl
  have hBridge15 : (q11EdgeS003G029082E2LogP0 * (q11EdgeS003G029082E2LogY ^ 2)) = N3.frac (7075415689399293294969) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7075415689399293294969 : Int) * 5212722532294654090656121 = (7075415689399293294969 : Int) * 5212722532294654090656121 := rfl
  have hBridge19 : (q11EdgeS003G029082E2LogP0 * (q11EdgeS003G029082E2LogY ^ 2)) = q11EdgeS003G029082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E2LogY ^ 2) 0 q11EdgeS003G029082E2LogP0 q11EdgeS003G029082E2LogP1 q11EdgeS003G029082E2LogP0_exact hBridge19
theorem q11EdgeS003G029082E2LogP2_exact : (q11EdgeS003G029082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082E2LogP2 := by
  have hBridge1 : q11EdgeS003G029082E2LogP2 = N3.frac (50061507177797676808631769872689200840710961) (27172476198692391059105086233977129572800274766641) := rfl
  have hBridge2 : q11EdgeS003G029082E2LogP1 = N3.frac (7075415689399293294969) (5212722532294654090656121) := rfl
  have hBridge3 : q11EdgeS003G029082E2LogY = N3.frac (84115490187) (2283138745739) := rfl
  have hInt4 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84115490187 : Int) * (84115490187 : Int) * (5212722532294654090656121 : Int) = (7075415689399293294969 : Int) * 2283138745739 * 2283138745739 := rfl
  have hBridge8 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) = N3.frac (7075415689399293294969) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E2LogY ^ 2) = (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) := pow_two q11EdgeS003G029082E2LogY
  have hBridge10 : (q11EdgeS003G029082E2LogY ^ 2) = N3.frac (7075415689399293294969) (5212722532294654090656121) := hBridge9.trans hBridge8
  have hInt11 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27172476198692391059105086233977129572800274766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7075415689399293294969 : Int) * (7075415689399293294969 : Int) * (27172476198692391059105086233977129572800274766641 : Int) = (50061507177797676808631769872689200840710961 : Int) * 5212722532294654090656121 * 5212722532294654090656121 := rfl
  have hBridge15 : (q11EdgeS003G029082E2LogP1 * (q11EdgeS003G029082E2LogY ^ 2)) = N3.frac (50061507177797676808631769872689200840710961) (27172476198692391059105086233977129572800274766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27172476198692391059105086233977129572800274766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27172476198692391059105086233977129572800274766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50061507177797676808631769872689200840710961 : Int) * 27172476198692391059105086233977129572800274766641 = (50061507177797676808631769872689200840710961 : Int) * 27172476198692391059105086233977129572800274766641 := rfl
  have hBridge19 : (q11EdgeS003G029082E2LogP1 * (q11EdgeS003G029082E2LogY ^ 2)) = q11EdgeS003G029082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E2LogY ^ 2) 1 q11EdgeS003G029082E2LogP1 q11EdgeS003G029082E2LogP2 q11EdgeS003G029082E2LogP1_exact hBridge19
theorem q11EdgeS003G029082E2LogP3_exact : (q11EdgeS003G029082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082E2LogP3 := by
  have hBridge1 : q11EdgeS003G029082E2LogP3 = N3.frac (354205973320765019111681753674814640102318540022218013534244455209) (141642578939164017075953224701062603009554673091869444600561855291853259561) := rfl
  have hBridge2 : q11EdgeS003G029082E2LogP2 = N3.frac (50061507177797676808631769872689200840710961) (27172476198692391059105086233977129572800274766641) := rfl
  have hBridge3 : q11EdgeS003G029082E2LogY = N3.frac (84115490187) (2283138745739) := rfl
  have hInt4 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84115490187 : Int) * (84115490187 : Int) * (5212722532294654090656121 : Int) = (7075415689399293294969 : Int) * 2283138745739 * 2283138745739 := rfl
  have hBridge8 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) = N3.frac (7075415689399293294969) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E2LogY ^ 2) = (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) := pow_two q11EdgeS003G029082E2LogY
  have hBridge10 : (q11EdgeS003G029082E2LogY ^ 2) = N3.frac (7075415689399293294969) (5212722532294654090656121) := hBridge9.trans hBridge8
  have hInt11 : (27172476198692391059105086233977129572800274766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (141642578939164017075953224701062603009554673091869444600561855291853259561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50061507177797676808631769872689200840710961 : Int) * (7075415689399293294969 : Int) * (141642578939164017075953224701062603009554673091869444600561855291853259561 : Int) = (354205973320765019111681753674814640102318540022218013534244455209 : Int) * 27172476198692391059105086233977129572800274766641 * 5212722532294654090656121 := rfl
  have hBridge15 : (q11EdgeS003G029082E2LogP2 * (q11EdgeS003G029082E2LogY ^ 2)) = N3.frac (354205973320765019111681753674814640102318540022218013534244455209) (141642578939164017075953224701062603009554673091869444600561855291853259561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (141642578939164017075953224701062603009554673091869444600561855291853259561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (141642578939164017075953224701062603009554673091869444600561855291853259561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (354205973320765019111681753674814640102318540022218013534244455209 : Int) * 141642578939164017075953224701062603009554673091869444600561855291853259561 = (354205973320765019111681753674814640102318540022218013534244455209 : Int) * 141642578939164017075953224701062603009554673091869444600561855291853259561 := rfl
  have hBridge19 : (q11EdgeS003G029082E2LogP2 * (q11EdgeS003G029082E2LogY ^ 2)) = q11EdgeS003G029082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E2LogY ^ 2) 2 q11EdgeS003G029082E2LogP2 q11EdgeS003G029082E2LogP3 q11EdgeS003G029082E2LogP2_exact hBridge19
theorem q11EdgeS003G029082E2LogP4_exact : (q11EdgeS003G029082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082E2LogP4 := by
  have hBridge1 : q11EdgeS003G029082E2LogP4 = N3.frac (2506154500912688315890127894354714573570566125145550394680496486238770679437319945543521) (738343462768504494350961339125690687405225284778779449526038822200861360971767080117426307006422881) := rfl
  have hBridge2 : q11EdgeS003G029082E2LogP3 = N3.frac (354205973320765019111681753674814640102318540022218013534244455209) (141642578939164017075953224701062603009554673091869444600561855291853259561) := rfl
  have hBridge3 : q11EdgeS003G029082E2LogY = N3.frac (84115490187) (2283138745739) := rfl
  have hInt4 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84115490187 : Int) * (84115490187 : Int) * (5212722532294654090656121 : Int) = (7075415689399293294969 : Int) * 2283138745739 * 2283138745739 := rfl
  have hBridge8 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) = N3.frac (7075415689399293294969) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E2LogY ^ 2) = (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) := pow_two q11EdgeS003G029082E2LogY
  have hBridge10 : (q11EdgeS003G029082E2LogY ^ 2) = N3.frac (7075415689399293294969) (5212722532294654090656121) := hBridge9.trans hBridge8
  have hInt11 : (141642578939164017075953224701062603009554673091869444600561855291853259561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (738343462768504494350961339125690687405225284778779449526038822200861360971767080117426307006422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (354205973320765019111681753674814640102318540022218013534244455209 : Int) * (7075415689399293294969 : Int) * (738343462768504494350961339125690687405225284778779449526038822200861360971767080117426307006422881 : Int) = (2506154500912688315890127894354714573570566125145550394680496486238770679437319945543521 : Int) * 141642578939164017075953224701062603009554673091869444600561855291853259561 * 5212722532294654090656121 := rfl
  have hBridge15 : (q11EdgeS003G029082E2LogP3 * (q11EdgeS003G029082E2LogY ^ 2)) = N3.frac (2506154500912688315890127894354714573570566125145550394680496486238770679437319945543521) (738343462768504494350961339125690687405225284778779449526038822200861360971767080117426307006422881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (738343462768504494350961339125690687405225284778779449526038822200861360971767080117426307006422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (738343462768504494350961339125690687405225284778779449526038822200861360971767080117426307006422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2506154500912688315890127894354714573570566125145550394680496486238770679437319945543521 : Int) * 738343462768504494350961339125690687405225284778779449526038822200861360971767080117426307006422881 = (2506154500912688315890127894354714573570566125145550394680496486238770679437319945543521 : Int) * 738343462768504494350961339125690687405225284778779449526038822200861360971767080117426307006422881 := rfl
  have hBridge19 : (q11EdgeS003G029082E2LogP3 * (q11EdgeS003G029082E2LogY ^ 2)) = q11EdgeS003G029082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E2LogY ^ 2) 3 q11EdgeS003G029082E2LogP3 q11EdgeS003G029082E2LogP4 q11EdgeS003G029082E2LogP3_exact hBridge19
theorem q11EdgeS003G029082E2LogP5_exact : (q11EdgeS003G029082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082E2LogP5 := by
  have hBridge1 : q11EdgeS003G029082E2LogP5 = N3.frac (17732084875816290417786815939365358712073840226607279782406588602844184517355108745079768451663705147679845849) (3848779604945842399260468111900407617643095346409808689045425218278305297808456393978506218088044150515818716135594477104601) := rfl
  have hBridge2 : q11EdgeS003G029082E2LogP4 = N3.frac (2506154500912688315890127894354714573570566125145550394680496486238770679437319945543521) (738343462768504494350961339125690687405225284778779449526038822200861360971767080117426307006422881) := rfl
  have hBridge3 : q11EdgeS003G029082E2LogY = N3.frac (84115490187) (2283138745739) := rfl
  have hInt4 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84115490187 : Int) * (84115490187 : Int) * (5212722532294654090656121 : Int) = (7075415689399293294969 : Int) * 2283138745739 * 2283138745739 := rfl
  have hBridge8 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) = N3.frac (7075415689399293294969) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E2LogY ^ 2) = (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) := pow_two q11EdgeS003G029082E2LogY
  have hBridge10 : (q11EdgeS003G029082E2LogY ^ 2) = N3.frac (7075415689399293294969) (5212722532294654090656121) := hBridge9.trans hBridge8
  have hInt11 : (738343462768504494350961339125690687405225284778779449526038822200861360971767080117426307006422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3848779604945842399260468111900407617643095346409808689045425218278305297808456393978506218088044150515818716135594477104601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2506154500912688315890127894354714573570566125145550394680496486238770679437319945543521 : Int) * (7075415689399293294969 : Int) * (3848779604945842399260468111900407617643095346409808689045425218278305297808456393978506218088044150515818716135594477104601 : Int) = (17732084875816290417786815939365358712073840226607279782406588602844184517355108745079768451663705147679845849 : Int) * 738343462768504494350961339125690687405225284778779449526038822200861360971767080117426307006422881 * 5212722532294654090656121 := rfl
  have hBridge15 : (q11EdgeS003G029082E2LogP4 * (q11EdgeS003G029082E2LogY ^ 2)) = N3.frac (17732084875816290417786815939365358712073840226607279782406588602844184517355108745079768451663705147679845849) (3848779604945842399260468111900407617643095346409808689045425218278305297808456393978506218088044150515818716135594477104601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3848779604945842399260468111900407617643095346409808689045425218278305297808456393978506218088044150515818716135594477104601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3848779604945842399260468111900407617643095346409808689045425218278305297808456393978506218088044150515818716135594477104601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17732084875816290417786815939365358712073840226607279782406588602844184517355108745079768451663705147679845849 : Int) * 3848779604945842399260468111900407617643095346409808689045425218278305297808456393978506218088044150515818716135594477104601 = (17732084875816290417786815939365358712073840226607279782406588602844184517355108745079768451663705147679845849 : Int) * 3848779604945842399260468111900407617643095346409808689045425218278305297808456393978506218088044150515818716135594477104601 := rfl
  have hBridge19 : (q11EdgeS003G029082E2LogP4 * (q11EdgeS003G029082E2LogY ^ 2)) = q11EdgeS003G029082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E2LogY ^ 2) 4 q11EdgeS003G029082E2LogP4 q11EdgeS003G029082E2LogP5 q11EdgeS003G029082E2LogP4_exact hBridge19
theorem q11EdgeS003G029082E2LogP6_exact : (q11EdgeS003G029082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082E2LogP6 := by
  have hBridge1 : q11EdgeS003G029082E2LogP6 = N3.frac (125461871536110500500523859939185651075556405860697056441363361545811517276189725760073031595256824965568419507440097355561207233681) (20062620168537309968977124078384933093803814221708656609771691914966863095881129718941138150105454150128253311395532508506403152679616426380437912721) := rfl
  have hBridge2 : q11EdgeS003G029082E2LogP5 = N3.frac (17732084875816290417786815939365358712073840226607279782406588602844184517355108745079768451663705147679845849) (3848779604945842399260468111900407617643095346409808689045425218278305297808456393978506218088044150515818716135594477104601) := rfl
  have hBridge3 : q11EdgeS003G029082E2LogY = N3.frac (84115490187) (2283138745739) := rfl
  have hInt4 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84115490187 : Int) * (84115490187 : Int) * (5212722532294654090656121 : Int) = (7075415689399293294969 : Int) * 2283138745739 * 2283138745739 := rfl
  have hBridge8 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) = N3.frac (7075415689399293294969) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E2LogY ^ 2) = (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) := pow_two q11EdgeS003G029082E2LogY
  have hBridge10 : (q11EdgeS003G029082E2LogY ^ 2) = N3.frac (7075415689399293294969) (5212722532294654090656121) := hBridge9.trans hBridge8
  have hInt11 : (3848779604945842399260468111900407617643095346409808689045425218278305297808456393978506218088044150515818716135594477104601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20062620168537309968977124078384933093803814221708656609771691914966863095881129718941138150105454150128253311395532508506403152679616426380437912721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17732084875816290417786815939365358712073840226607279782406588602844184517355108745079768451663705147679845849 : Int) * (7075415689399293294969 : Int) * (20062620168537309968977124078384933093803814221708656609771691914966863095881129718941138150105454150128253311395532508506403152679616426380437912721 : Int) = (125461871536110500500523859939185651075556405860697056441363361545811517276189725760073031595256824965568419507440097355561207233681 : Int) * 3848779604945842399260468111900407617643095346409808689045425218278305297808456393978506218088044150515818716135594477104601 * 5212722532294654090656121 := rfl
  have hBridge15 : (q11EdgeS003G029082E2LogP5 * (q11EdgeS003G029082E2LogY ^ 2)) = N3.frac (125461871536110500500523859939185651075556405860697056441363361545811517276189725760073031595256824965568419507440097355561207233681) (20062620168537309968977124078384933093803814221708656609771691914966863095881129718941138150105454150128253311395532508506403152679616426380437912721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20062620168537309968977124078384933093803814221708656609771691914966863095881129718941138150105454150128253311395532508506403152679616426380437912721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20062620168537309968977124078384933093803814221708656609771691914966863095881129718941138150105454150128253311395532508506403152679616426380437912721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125461871536110500500523859939185651075556405860697056441363361545811517276189725760073031595256824965568419507440097355561207233681 : Int) * 20062620168537309968977124078384933093803814221708656609771691914966863095881129718941138150105454150128253311395532508506403152679616426380437912721 = (125461871536110500500523859939185651075556405860697056441363361545811517276189725760073031595256824965568419507440097355561207233681 : Int) * 20062620168537309968977124078384933093803814221708656609771691914966863095881129718941138150105454150128253311395532508506403152679616426380437912721 := rfl
  have hBridge19 : (q11EdgeS003G029082E2LogP5 * (q11EdgeS003G029082E2LogY ^ 2)) = q11EdgeS003G029082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E2LogY ^ 2) 5 q11EdgeS003G029082E2LogP5 q11EdgeS003G029082E2LogP6 q11EdgeS003G029082E2LogP5_exact hBridge19
def q11EdgeS003G029082E2LogPositive : QI := ⟨((-180399197533 : Rat) / 137438953472), ((-721596790131 : Rat) / 549755813888)⟩
theorem q11EdgeS003G029082E2LogPositive_exact : logPos q11EdgeS003G029082E2LogArgument q11EdgeS003G029082E2LogK = q11EdgeS003G029082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082E2LogArgument q11EdgeS003G029082E2LogK q11EdgeS003G029082E2LogDown q11EdgeS003G029082E2LogUp q11EdgeS003G029082E2LogY q11EdgeS003G029082E2LogH0 q11EdgeS003G029082E2LogP6 q11EdgeS003G029082E2LogPositive
    q11EdgeS003G029082E2LogDown_exact q11EdgeS003G029082E2LogUp_exact q11EdgeS003G029082E2LogY_exact q11EdgeS003G029082E2LogH0_exact q11EdgeS003G029082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082E2LogDown = N3.frac (1183627117963) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082E2LogUp = N3.frac (295906779491) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G029082E2LogY = N3.frac (84115490187) (2283138745739) := rfl
  have hBridge7 : q11EdgeS003G029082E2LogH0 = N3.frac (1482451118916968859378304362269442092276844610378352795926985331567160925913833748682932411655229805363522181141328668242284332) (1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385) := rfl
  have hBridge8 : q11EdgeS003G029082E2LogP6 = N3.frac (125461871536110500500523859939185651075556405860697056441363361545811517276189725760073031595256824965568419507440097355561207233681) (20062620168537309968977124078384933093803814221708656609771691914966863095881129718941138150105454150128253311395532508506403152679616426380437912721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1183627117963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1183627117962 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2283138745739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2283138745738 rfl
  have hInt15 : (0 : Int) * 2283138745739 ≤ (84115490187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84115490187 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G029082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3383109668346829396541069976075566326913971651673936155892734660791502348049073428774068184772784563844931698273061145371247697586727378515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84115490187 : Int) * (1482451118916968859378304362269442092276844610378352795926985331567160925913833748682932411655229805363522181141328668242284332 : Int) * (3383109668346829396541069976075566326913971651673936155892734660791502348049073428774068184772784563844931698273061145371247697586727378515 : Int) = (124697102545967464158820343505174549362877671311604172963020348225930466195154916694888625446969727120285269995550268053675646266809850084 : Int) * 2283138745739 * 1481780147904149323715280223081656932792591708367776345282488709037147539656255711681724893963896997948590205712203873685271385 := rfl
  have hBridge21 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogH0) = N3.frac (124697102545967464158820343505174549362877671311604172963020348225930466195154916694888625446969727120285269995550268053675646266809850084) (3383109668346829396541069976075566326913971651673936155892734660791502348049073428774068184772784563844931698273061145371247697586727378515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3383109668346829396541069976075566326913971651673936155892734660791502348049073428774068184772784563844931698273061145371247697586727378515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3383109668346829396541069976075566326913971651673936155892734660791502348049073428774068184772784563844931698273061145371247697586727378515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (124697102545967464158820343505174549362877671311604172963020348225930466195154916694888625446969727120285269995550268053675646266809850084 : Int) * (3383109668346829396541069976075566326913971651673936155892734660791502348049073428774068184772784563844931698273061145371247697586727378515 : Int) = (249394205091934928317640687010349098725755342623208345926040696451860932390309833389777250893939454240570539991100536107351292533619700168 : Int) * 1 * 3383109668346829396541069976075566326913971651673936155892734660791502348049073428774068184772784563844931698273061145371247697586727378515 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogH0)) = N3.frac (249394205091934928317640687010349098725755342623208345926040696451860932390309833389777250893939454240570539991100536107351292533619700168) (3383109668346829396541069976075566326913971651673936155892734660791502348049073428774068184772784563844931698273061145371247697586727378515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20062620168537309968977124078384933093803814221708656609771691914966863095881129718941138150105454150128253311395532508506403152679616426380437912721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (45805745447832238672795492069107152464622673234686072717512792649885370850477369003541627747200889298906792471366469487199309642259214764637854447695387092645819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84115490187 : Int) * (125461871536110500500523859939185651075556405860697056441363361545811517276189725760073031595256824965568419507440097355561207233681 : Int) * (45805745447832238672795492069107152464622673234686072717512792649885370850477369003541627747200889298906792471366469487199309642259214764637854447695387092645819 : Int) = (10553286824038357420999473329073933049817170852740452540073284979008041832396917845921644205554166416136047003955176882602033376942567571388347 : Int) * 2283138745739 * 20062620168537309968977124078384933093803814221708656609771691914966863095881129718941138150105454150128253311395532508506403152679616426380437912721 := rfl
  have hBridge31 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogP6) = N3.frac (10553286824038357420999473329073933049817170852740452540073284979008041832396917845921644205554166416136047003955176882602033376942567571388347) (45805745447832238672795492069107152464622673234686072717512792649885370850477369003541627747200889298906792471366469487199309642259214764637854447695387092645819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2283138745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (84115490187 : Int) * (84115490187 : Int) * (5212722532294654090656121 : Int) = (7075415689399293294969 : Int) * 2283138745739 * 2283138745739 := rfl
  have hBridge36 : (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) = N3.frac (7075415689399293294969) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G029082E2LogY ^ 2) = (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogY) := pow_two q11EdgeS003G029082E2LogY
  have hBridge38 : (q11EdgeS003G029082E2LogY ^ 2) = N3.frac (7075415689399293294969) (5212722532294654090656121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5212722532294654090656121 - (7075415689399293294969 : Int) * 1) * (5212722532294654090656121 : Int) = (5205647116605254797361152 : Int) * 1 * 5212722532294654090656121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G029082E2LogY ^ 2)) = N3.frac (5205647116605254797361152) (5212722532294654090656121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (45805745447832238672795492069107152464622673234686072717512792649885370850477369003541627747200889298906792471366469487199309642259214764637854447695387092645819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5212722532294654090656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (45743571662828655305490534211563253996151797315579680002302436936295286589335285304357395848891331545600283251204938434317776553425875666123478001548779877040128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5205647116605254797361152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10553286824038357420999473329073933049817170852740452540073284979008041832396917845921644205554166416136047003955176882602033376942567571388347 : Int) * 5212722532294654090656121 * (45743571662828655305490534211563253996151797315579680002302436936295286589335285304357395848891331545600283251204938434317776553425875666123478001548779877040128 : Int) = (10553286824038357420999473329073933049817170852740452540073284979008041832396917845921644205554166416136047003955176882602033376942567571388347 : Int) * 45805745447832238672795492069107152464622673234686072717512792649885370850477369003541627747200889298906792471366469487199309642259214764637854447695387092645819 * (5205647116605254797361152 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogP6) / ((1 : Rat) - (q11EdgeS003G029082E2LogY ^ 2))) = N3.frac (10553286824038357420999473329073933049817170852740452540073284979008041832396917845921644205554166416136047003955176882602033376942567571388347) (45743571662828655305490534211563253996151797315579680002302436936295286589335285304357395848891331545600283251204938434317776553425875666123478001548779877040128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (45743571662828655305490534211563253996151797315579680002302436936295286589335285304357395848891331545600283251204938434317776553425875666123478001548779877040128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22871785831414327652745267105781626998075898657789840001151218468147643294667642652178697924445665772800141625602469217158888276712937833061739000774389938520064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10553286824038357420999473329073933049817170852740452540073284979008041832396917845921644205554166416136047003955176882602033376942567571388347 : Int) * (22871785831414327652745267105781626998075898657789840001151218468147643294667642652178697924445665772800141625602469217158888276712937833061739000774389938520064 : Int) = (10553286824038357420999473329073933049817170852740452540073284979008041832396917845921644205554166416136047003955176882602033376942567571388347 : Int) * 1 * 45743571662828655305490534211563253996151797315579680002302436936295286589335285304357395848891331545600283251204938434317776553425875666123478001548779877040128 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogP6) / ((1 : Rat) - (q11EdgeS003G029082E2LogY ^ 2)))) = N3.frac (10553286824038357420999473329073933049817170852740452540073284979008041832396917845921644205554166416136047003955176882602033376942567571388347) (22871785831414327652745267105781626998075898657789840001151218468147643294667642652178697924445665772800141625602469217158888276712937833061739000774389938520064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS003G029082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G029082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS003G029082E2LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge65 : (q11EdgeS003G029082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((295906779491 : Int) * 1099511627776 - (1183627117963 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G029082E2LogUp - q11EdgeS003G029082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1183627117963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1183627117963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1183627117963 : Int) = (1 : Int) * 1099511627776 * (1183627117963 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G029082E2LogUp - q11EdgeS003G029082E2LogDown) / q11EdgeS003G029082E2LogDown) = N3.frac (1) (1183627117963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3383109668346829396541069976075566326913971651673936155892734660791502348049073428774068184772784563844931698273061145371247697586727378515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (22871785831414327652745267105781626998075898657789840001151218468147643294667642652178697924445665772800141625602469217158888276712937833061739000774389938520064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((249394205091934928317640687010349098725755342623208345926040696451860932390309833389777250893939454240570539991100536107351292533619700168 : Int) * 22871785831414327652745267105781626998075898657789840001151218468147643294667642652178697924445665772800141625602469217158888276712937833061739000774389938520064 - (10553286824038357420999473329073933049817170852740452540073284979008041832396917845921644205554166416136047003955176882602033376942567571388347 : Int) * 3383109668346829396541069976075566326913971651673936155892734660791502348049073428774068184772784563844931698273061145371247697586727378515) * (8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640 : Int) = (649129112317445302698163388541806441266247530452359779275940976287170659483424547603426210741438114649894095022021182076457698889067771601566978271854248941023173 : Int) * 3383109668346829396541069976075566326913971651673936155892734660791502348049073428774068184772784563844931698273061145371247697586727378515 * 22871785831414327652745267105781626998075898657789840001151218468147643294667642652178697924445665772800141625602469217158888276712937833061739000774389938520064 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogP6) / ((1 : Rat) - (q11EdgeS003G029082E2LogY ^ 2))))) = N3.frac (649129112317445302698163388541806441266247530452359779275940976287170659483424547603426210741438114649894095022021182076457698889067771601566978271854248941023173) (8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G029082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (839771036633922209387486251423447265077516649556073036236116324447330729336456529721145505992086536648564770303435387478463362363288981030346824197591793664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((649129112317445302698163388541806441266247530452359779275940976287170659483424547603426210741438114649894095022021182076457698889067771601566978271854248941023173 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640) * (839771036633922209387486251423447265077516649556073036236116324447330729336456529721145505992086536648564770303435387478463362363288981030346824197591793664000000000000000000000 : Int) = (-1102264076472537896869419006562205424768023372228226761830331151502953397944940505783715095096081963112239124350664707166453496199908905238548560168934594201688829238970650651979 : Int) * 8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogP6) / ((1 : Rat) - (q11EdgeS003G029082E2LogY ^ 2))))) + ((q11EdgeS003G029082E2LogK : Rat) * L2.hi)) = N3.frac (-1102264076472537896869419006562205424768023372228226761830331151502953397944940505783715095096081963112239124350664707166453496199908905238548560168934594201688829238970650651979) (839771036633922209387486251423447265077516649556073036236116324447330729336456529721145505992086536648564770303435387478463362363288981030346824197591793664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3383109668346829396541069976075566326913971651673936155892734660791502348049073428774068184772784563844931698273061145371247697586727378515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (22871785831414327652745267105781626998075898657789840001151218468147643294667642652178697924445665772800141625602469217158888276712937833061739000774389938520064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((249394205091934928317640687010349098725755342623208345926040696451860932390309833389777250893939454240570539991100536107351292533619700168 : Int) * 22871785831414327652745267105781626998075898657789840001151218468147643294667642652178697924445665772800141625602469217158888276712937833061739000774389938520064 + (10553286824038357420999473329073933049817170852740452540073284979008041832396917845921644205554166416136047003955176882602033376942567571388347 : Int) * 3383109668346829396541069976075566326913971651673936155892734660791502348049073428774068184772784563844931698273061145371247697586727378515) * (8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640 : Int) = (649129112317445310824194243051341655435841993839288227635162532897319115339853981439618421687064856009560133298729322501213891934553971205132678517631278910050363 : Int) * 3383109668346829396541069976075566326913971651673936155892734660791502348049073428774068184772784563844931698273061145371247697586727378515 * 22871785831414327652745267105781626998075898657789840001151218468147643294667642652178697924445665772800141625602469217158888276712937833061739000774389938520064 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogP6) / ((1 : Rat) - (q11EdgeS003G029082E2LogY ^ 2))))) = N3.frac (649129112317445310824194243051341655435841993839288227635162532897319115339853981439618421687064856009560133298729322501213891934553971205132678517631278910050363) (8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1183627117963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((649129112317445310824194243051341655435841993839288227635162532897319115339853981439618421687064856009560133298729322501213891934553971205132678517631278910050363 : Int) * 1183627117963 + (1 : Int) * 8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640) * (8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640 : Int) = (649129112324884847660971734836780534702705128456260696294060790533236556902531821342122347334264706621514409083723936598845399030709010252736028131398824789315643 : Int) * 8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640 * 1183627117963 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogP6) / ((1 : Rat) - (q11EdgeS003G029082E2LogY ^ 2))))) + ((q11EdgeS003G029082E2LogUp - q11EdgeS003G029082E2LogDown) / q11EdgeS003G029082E2LogDown)) = N3.frac (649129112324884847660971734836780534702705128456260696294060790533236556902531821342122347334264706621514409083723936598845399030709010252736028131398824789315643) (8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G029082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (839771036633922209387486251423447265077516649556073036236116324447330729336456529721145505992086536648564770303435387478463362363288981030346824197591793664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((649129112324884847660971734836780534702705128456260696294060790533236556902531821342122347334264706621514409083723936598845399030709010252736028131398824789315643 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640) * (839771036633922209387486251423447265077516649556073036236116324447330729336456529721145505992086536648564770303435387478463362363288981030346824197591793664000000000000000000000 : Int) = (-1102264076471828406572061483465628436001441698255586460144364826104263739377512516590831620562073872443198643597383503212954292594890753006532817501487166644721093087218533470901 : Int) * 8805637545094516146306927835725926394259220983249088400443219110236842668447042421088798700911581322528054525856950648606171986534481065728769515298140126330224640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogP6) / ((1 : Rat) - (q11EdgeS003G029082E2LogY ^ 2))))) + ((q11EdgeS003G029082E2LogUp - q11EdgeS003G029082E2LogDown) / q11EdgeS003G029082E2LogDown)) + ((q11EdgeS003G029082E2LogK : Rat) * L2.lo)) = N3.frac (-1102264076471828406572061483465628436001441698255586460144364826104263739377512516590831620562073872443198643597383503212954292594890753006532817501487166644721093087218533470901) (839771036633922209387486251423447265077516649556073036236116324447330729336456529721145505992086536648564770303435387478463362363288981030346824197591793664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (839771036633922209387486251423447265077516649556073036236116324447330729336456529721145505992086536648564770303435387478463362363288981030346824197591793664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1443193580264 : Int) * 839771036633922209387486251423447265077516649556073036236116324447330729336456529721145505992086536648564770303435387478463362363288981030346824197591793664000000000000000000000 ≤ (-1102264076472537896869419006562205424768023372228226761830331151502953397944940505783715095096081963112239124350664707166453496199908905238548560168934594201688829238970650651979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 391409330048847250278012417033423770228492315760855623786706923275207449731581538297519696102611788361471309655998934458542069891951872398336446356814762519676606952734034231296 rfl
  have hInt114 : (-1102264076472537896869419006562205424768023372228226761830331151502953397944940505783715095096081963112239124350664707166453496199908905238548560168934594201688829238970650651979 : Int) * 1099511627776 < ((-1443193580264 : Int)+1) * 839771036633922209387486251423447265077516649556073036236116324447330729336456529721145505992086536648564770303435387478463362363288981030346824197591793664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448361706585074959109473834390023494849024333795217412449409401172123279604874991423625809889474748287093460647436453019921292471337108632010377840777031144323393047265965768703 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogP6) / ((1 : Rat) - (q11EdgeS003G029082E2LogY ^ 2))))) + ((q11EdgeS003G029082E2LogK : Rat) * L2.hi))) = N3.frac (-1443193580264) 1099511627776 := root129_rdn_cert (-1443193580264 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (839771036633922209387486251423447265077516649556073036236116324447330729336456529721145505992086536648564770303435387478463362363288981030346824197591793664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1443193580262 : Int)-1) * 839771036633922209387486251423447265077516649556073036236116324447330729336456529721145505992086536648564770303435387478463362363288981030346824197591793664000000000000000000000 < (-1102264076471828406572061483465628436001441698255586460144364826104263739377512516590831620562073872443198643597383503212954292594890753006532817501487166644721093087218533470901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331731125153773532247407138058659366059646261481334202185149267758289371524970528554253031181021132790721751329519513853234630180059733310646942224657515782329123174102360653823 rfl
  have hInt118 : (-1102264076471828406572061483465628436001441698255586460144364826104263739377512516590831620562073872443198643597383503212954292594890753006532817501487166644721093087218533470901 : Int) * 1099511627776 ≤ (-1443193580262 : Int) * 839771036633922209387486251423447265077516649556073036236116324447330729336456529721145505992086536648564770303435387478463362363288981030346824197591793664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 508039911480148677140079113364787899017870388074738834050967056689041357811486001166892474811065403857843018973915873625228732183229247719699881972934277881670876825897639346176 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogP6) / ((1 : Rat) - (q11EdgeS003G029082E2LogY ^ 2))))) + ((q11EdgeS003G029082E2LogUp - q11EdgeS003G029082E2LogDown) / q11EdgeS003G029082E2LogDown)) + ((q11EdgeS003G029082E2LogK : Rat) * L2.lo))) = N3.frac (-1443193580262) 1099511627776 := root129_rup_cert (-1443193580262 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G029082E2LogPositive.lo = N3.frac (-180399197533) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G029082E2LogPositive.hi = N3.frac (-721596790131) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1443193580264 : Int) * 137438953472 = (-180399197533 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogP6) / ((1 : Rat) - (q11EdgeS003G029082E2LogY ^ 2))))) + ((q11EdgeS003G029082E2LogK : Rat) * L2.hi))) = q11EdgeS003G029082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1443193580262 : Int) * 549755813888 = (-721596790131 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082E2LogY * q11EdgeS003G029082E2LogP6) / ((1 : Rat) - (q11EdgeS003G029082E2LogY ^ 2))))) + ((q11EdgeS003G029082E2LogUp - q11EdgeS003G029082E2LogDown) / q11EdgeS003G029082E2LogDown)) + ((q11EdgeS003G029082E2LogK : Rat) * L2.lo))) = q11EdgeS003G029082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G029082E2LogValue : QI := ⟨((-180399197533 : Rat) / 137438953472), ((-721596790131 : Rat) / 549755813888)⟩
theorem q11EdgeS003G029082E2LogValue_exact : logI q11EdgeS003G029082E2LogArgument = q11EdgeS003G029082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082E2LogArgument q11EdgeS003G029082E2LogK q11EdgeS003G029082E2LogPositive q11EdgeS003G029082E2LogValue q11EdgeS003G029082E2LogK_exact q11EdgeS003G029082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082E2LogArgument = N3.frac (7186389950953721504146888450517191455939041) (26702731604872760189284668915924876025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt7 : (0 : Int) * 26702731604872760189284668915924876025000000 < (7186389950953721504146888450517191455939041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7186389950953721504146888450517191455939040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082E2LogPositive.lo = N3.frac (-180399197533) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G029082E2LogPositive.hi = N3.frac (-721596790131) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G029082E2LogValue.lo = N3.frac (-180399197533) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G029082E2LogValue.hi = N3.frac (-721596790131) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-180399197533 : Int) * 137438953472 = (-180399197533 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G029082E2LogPositive.lo = q11EdgeS003G029082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-721596790131 : Int) * 549755813888 = (-721596790131 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G029082E2LogPositive.hi = q11EdgeS003G029082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082E2AtanMagnitude : Rat := ((1671909042726101922929 : Rat) / 2095497579050000000000)
def q11EdgeS003G029082E2AtanReduced : Rat := ((1671909042726101922929 : Rat) / 2095497579050000000000)
def q11EdgeS003G029082E2AtanRatio : Rat := ((401143433754407691716 : Rat) / 13397717444378305768787)
def q11EdgeS003G029082E2AtanDown : Rat := ((16460336309 : Rat) / 549755813888)
def q11EdgeS003G029082E2AtanUp : Rat := ((32920672619 : Rat) / 1099511627776)
def q11EdgeS003G029082E2AtanIndex : Nat := 3
theorem q11EdgeS003G029082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082E2AtanArgument = q11EdgeS003G029082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082E2AtanArgument = N3.frac (1671909042726101922929) (2095497579050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (0 : Int) * 2095497579050000000000 ≤ (1671909042726101922929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1671909042726101922929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082E2AtanMagnitude = N3.frac (1671909042726101922929) (2095497579050000000000) := rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1671909042726101922929 : Int) * 2095497579050000000000 = (1671909042726101922929 : Int) * 2095497579050000000000 := rfl
  have hBridge11 : q11EdgeS003G029082E2AtanArgument = q11EdgeS003G029082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082E2AtanMagnitude = q11EdgeS003G029082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G029082E2AtanMagnitude = N3.frac (1671909042726101922929) (2095497579050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (1671909042726101922929 : Int) * 1 ≤ (1 : Int) * 2095497579050000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 423588536323898077071 rfl
  have hBridge6 : q11EdgeS003G029082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082E2AtanReduced = N3.frac (1671909042726101922929) (2095497579050000000000) := rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1671909042726101922929 : Int) * 2095497579050000000000 = (1671909042726101922929 : Int) * 2095497579050000000000 := rfl
  have hBridge11 : q11EdgeS003G029082E2AtanMagnitude = q11EdgeS003G029082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082E2AtanIndex_exact : atIdx q11EdgeS003G029082E2AtanReduced = q11EdgeS003G029082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G029082E2AtanReduced = N3.frac (1671909042726101922929) (2095497579050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt12 : (1 : Int) * 2095497579050000000000 ≤ (1671909042726101922929 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11279774762758815383432 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G029082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt24 : (3 : Int) * 2095497579050000000000 ≤ (1671909042726101922929 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7088779604658815383432 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G029082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt36 : (5 : Int) * 2095497579050000000000 ≤ (1671909042726101922929 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2897784446558815383432 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G029082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G029082E2AtanIndex]
theorem q11EdgeS003G029082E2AtanRatio_exact : (q11EdgeS003G029082E2AtanReduced - (q11EdgeS003G029082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082E2AtanReduced * ((q11EdgeS003G029082E2AtanIndex : Rat) / 4)) = q11EdgeS003G029082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G029082E2AtanReduced = N3.frac (1671909042726101922929) (2095497579050000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G029082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G029082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G029082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1671909042726101922929 : Int) * 4 - (3 : Int) * 2095497579050000000000) * (2095497579050000000000 : Int) = (100285858438601922929 : Int) * 2095497579050000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS003G029082E2AtanReduced - ((q11EdgeS003G029082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (100285858438601922929) (2095497579050000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8381990316200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1671909042726101922929 : Int) * (3 : Int) * (8381990316200000000000 : Int) = (5015727128178305768787 : Int) * 2095497579050000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS003G029082E2AtanReduced * ((q11EdgeS003G029082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (5015727128178305768787) (8381990316200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8381990316200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8381990316200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8381990316200000000000 + (5015727128178305768787 : Int) * 1) * (8381990316200000000000 : Int) = (13397717444378305768787 : Int) * 1 * 8381990316200000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082E2AtanReduced * ((q11EdgeS003G029082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13397717444378305768787) (8381990316200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8381990316200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13397717444378305768787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13397717444378305768787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (100285858438601922929 : Int) * 8381990316200000000000 * (13397717444378305768787 : Int) = (401143433754407691716 : Int) * 2095497579050000000000 * (13397717444378305768787 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082E2AtanReduced - ((q11EdgeS003G029082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082E2AtanReduced * ((q11EdgeS003G029082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (401143433754407691716) (13397717444378305768787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082E2AtanRatio = N3.frac (401143433754407691716) (13397717444378305768787) := rfl
  have hInt35 : (13397717444378305768787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13397717444378305768787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (401143433754407691716 : Int) * 13397717444378305768787 = (401143433754407691716 : Int) * 13397717444378305768787 := rfl
  have hBridge38 : ((q11EdgeS003G029082E2AtanReduced - ((q11EdgeS003G029082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082E2AtanReduced * ((q11EdgeS003G029082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082E2AtanDown_exact : rdn q11EdgeS003G029082E2AtanRatio = q11EdgeS003G029082E2AtanDown := by
  have hBridge1 : q11EdgeS003G029082E2AtanRatio = N3.frac (401143433754407691716) (13397717444378305768787) := rfl
  have hInt2 : 0 < (13397717444378305768787 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32920672618 : Int) * 13397717444378305768787 ≤ (401143433754407691716 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4116995377656320729250 rfl
  have hInt4 : (401143433754407691716 : Int) * 1099511627776 < ((32920672618 : Int)+1) * 13397717444378305768787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9280722066721985039536 rfl
  have hBridge5 : (rdn q11EdgeS003G029082E2AtanRatio) = N3.frac (32920672618) 1099511627776 := root129_rdn_cert (32920672618 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082E2AtanDown = N3.frac (16460336309) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32920672618 : Int) * 549755813888 = (16460336309 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082E2AtanRatio) = q11EdgeS003G029082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082E2AtanUp_exact : rup q11EdgeS003G029082E2AtanRatio = q11EdgeS003G029082E2AtanUp := by
  have hBridge1 : q11EdgeS003G029082E2AtanRatio = N3.frac (401143433754407691716) (13397717444378305768787) := rfl
  have hInt2 : 0 < (13397717444378305768787 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32920672619 : Int)-1) * 13397717444378305768787 < (401143433754407691716 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4116995377656320729249 rfl
  have hInt4 : (401143433754407691716 : Int) * 1099511627776 ≤ (32920672619 : Int) * 13397717444378305768787 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9280722066721985039537 rfl
  have hBridge5 : (rup q11EdgeS003G029082E2AtanRatio) = N3.frac (32920672619) 1099511627776 := root129_rup_cert (32920672619 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082E2AtanUp = N3.frac (32920672619) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32920672619 : Int) * 1099511627776 = (32920672619 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082E2AtanRatio) = q11EdgeS003G029082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082E2AtanH0 : Rat := ((8735179230522401370135725872469982690832016959725360433427330781746349710743754491474072851296692449375204526465605435517 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G029082E2AtanH1 : Rat := ((9631792498767268296737097708546363210866217111249241311447942062716539505987604470185325191834203 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G029082E2AtanH2 : Rat := ((19119398680005430590002334323379010714830534745495167949784460272909397517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G029082E2AtanH3 : Rat := ((9036740676182003052535426428504455094967551499279 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G029082E2AtanH4 : Rat := ((3322107519897581776750655 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G029082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082E2AtanP1 : Rat := ((270942671405383743481 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G029082E2AtanP2 : Rat := ((73409931188285749641777934980669209997361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G029082E2AtanP3 : Rat := ((19889882863839537632970498737437143159114396010516112310953641 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G029082E2AtanP4 : Rat := ((5389017997068848814423909366673105850357685663416883837527075501196127909626964321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G029082E2AtanP5 : Rat := ((1460114932377524358013447947750722730454241171447537910511737214669193447060986951940123445705003341401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G029082E2AtanP6 : Rat := ((395607440337257687127431836681802048369010020564982867502406707556484466433538651271342966337020161568262727819750851156881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G029082E2AtanH6_exact : hsum (-q11EdgeS003G029082E2AtanDown ^ 2) 6 0 = q11EdgeS003G029082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G029082E2AtanDown = N3.frac (16460336309) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16460336309 : Int) * (16460336309 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270942671405383743481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E2AtanDown ^ 2) = (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) := pow_two q11EdgeS003G029082E2AtanDown
  have hBridge8 : (q11EdgeS003G029082E2AtanDown ^ 2) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082E2AtanDown ^ 2)) = N3.frac (-270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082E2AtanH5_exact : hsum (-q11EdgeS003G029082E2AtanDown ^ 2) 5 1 = q11EdgeS003G029082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G029082E2AtanDown = N3.frac (16460336309) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16460336309 : Int) * (16460336309 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270942671405383743481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E2AtanDown ^ 2) = (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) := pow_two q11EdgeS003G029082E2AtanDown
  have hBridge8 : (q11EdgeS003G029082E2AtanDown ^ 2) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082E2AtanDown ^ 2)) = N3.frac (-270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-270942671405383743481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH6)) = q11EdgeS003G029082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082E2AtanDown ^ 2) 5 0 q11EdgeS003G029082E2AtanH6 q11EdgeS003G029082E2AtanH5 q11EdgeS003G029082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cfae1dc13a135f35 : q11EdgeS003G029082E2AtanH4 = N3.frac (3322107519897581776750655) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E2AtanH4_exact : hsum (-q11EdgeS003G029082E2AtanDown ^ 2) 4 2 = q11EdgeS003G029082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G029082E2AtanDown = N3.frac (16460336309) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16460336309 : Int) * (16460336309 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270942671405383743481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E2AtanDown ^ 2) = (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) := pow_two q11EdgeS003G029082E2AtanDown
  have hBridge8 : (q11EdgeS003G029082E2AtanDown ^ 2) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082E2AtanDown ^ 2)) = N3.frac (-270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082E2AtanH4 = N3.frac (3322107519897581776750655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cfae1dc13a135f35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-270942671405383743481 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-270942671405383743481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH5) = N3.frac (-270942671405383743481) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-270942671405383743481 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322107519897581776750655 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH5)) = N3.frac (3322107519897581776750655) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322107519897581776750655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322107519897581776750655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH5)) = q11EdgeS003G029082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082E2AtanDown ^ 2) 4 1 q11EdgeS003G029082E2AtanH5 q11EdgeS003G029082E2AtanH4 q11EdgeS003G029082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_75b0be1a8ac5968e : q11EdgeS003G029082E2AtanH3 = N3.frac (9036740676182003052535426428504455094967551499279) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E2AtanH3_exact : hsum (-q11EdgeS003G029082E2AtanDown ^ 2) 3 3 = q11EdgeS003G029082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G029082E2AtanDown = N3.frac (16460336309) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16460336309 : Int) * (16460336309 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270942671405383743481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E2AtanDown ^ 2) = (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) := pow_two q11EdgeS003G029082E2AtanDown
  have hBridge8 : (q11EdgeS003G029082E2AtanDown ^ 2) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082E2AtanDown ^ 2)) = N3.frac (-270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082E2AtanH3 = N3.frac (9036740676182003052535426428504455094967551499279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_75b0be1a8ac5968e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082E2AtanH4 = N3.frac (3322107519897581776750655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cfae1dc13a135f35
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-270942671405383743481 : Int) * (3322107519897581776750655 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-900100686136964835696210561078012736218730055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH4) = N3.frac (-900100686136964835696210561078012736218730055) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-900100686136964835696210561078012736218730055 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036740676182003052535426428504455094967551499279 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH4)) = N3.frac (9036740676182003052535426428504455094967551499279) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036740676182003052535426428504455094967551499279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036740676182003052535426428504455094967551499279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH4)) = q11EdgeS003G029082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082E2AtanDown ^ 2) 3 2 q11EdgeS003G029082E2AtanH4 q11EdgeS003G029082E2AtanH3 q11EdgeS003G029082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c8073b482f147d8b : q11EdgeS003G029082E2AtanH2 = N3.frac (19119398680005430590002334323379010714830534745495167949784460272909397517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E2AtanH2_exact : hsum (-q11EdgeS003G029082E2AtanDown ^ 2) 2 4 = q11EdgeS003G029082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G029082E2AtanDown = N3.frac (16460336309) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16460336309 : Int) * (16460336309 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270942671405383743481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E2AtanDown ^ 2) = (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) := pow_two q11EdgeS003G029082E2AtanDown
  have hBridge8 : (q11EdgeS003G029082E2AtanDown ^ 2) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082E2AtanDown ^ 2)) = N3.frac (-270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082E2AtanH2 = N3.frac (19119398680005430590002334323379010714830534745495167949784460272909397517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c8073b482f147d8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082E2AtanH3 = N3.frac (9036740676182003052535426428504455094967551499279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_75b0be1a8ac5968e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-270942671405383743481 : Int) * (9036740676182003052535426428504455094967551499279 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2448438659602445753361785370580767872787865072228716225211375092450199 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH3) = N3.frac (-2448438659602445753361785370580767872787865072228716225211375092450199) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2448438659602445753361785370580767872787865072228716225211375092450199 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19119398680005430590002334323379010714830534745495167949784460272909397517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH3)) = N3.frac (19119398680005430590002334323379010714830534745495167949784460272909397517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19119398680005430590002334323379010714830534745495167949784460272909397517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19119398680005430590002334323379010714830534745495167949784460272909397517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH3)) = q11EdgeS003G029082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082E2AtanDown ^ 2) 2 3 q11EdgeS003G029082E2AtanH3 q11EdgeS003G029082E2AtanH2 q11EdgeS003G029082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5399937bd2db6cca : q11EdgeS003G029082E2AtanH1 = N3.frac (9631792498767268296737097708546363210866217111249241311447942062716539505987604470185325191834203) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E2AtanH1_exact : hsum (-q11EdgeS003G029082E2AtanDown ^ 2) 1 5 = q11EdgeS003G029082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G029082E2AtanDown = N3.frac (16460336309) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16460336309 : Int) * (16460336309 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270942671405383743481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E2AtanDown ^ 2) = (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) := pow_two q11EdgeS003G029082E2AtanDown
  have hBridge8 : (q11EdgeS003G029082E2AtanDown ^ 2) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082E2AtanDown ^ 2)) = N3.frac (-270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082E2AtanH1 = N3.frac (9631792498767268296737097708546363210866217111249241311447942062716539505987604470185325191834203) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5399937bd2db6cca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082E2AtanH2 = N3.frac (19119398680005430590002334323379010714830534745495167949784460272909397517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c8073b482f147d8b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-270942671405383743481 : Int) * (19119398680005430590002334323379010714830534745495167949784460272909397517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5180260954025239068566629835795743688953682977063177961562066325115897436769886363585786336677 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH2) = N3.frac (-5180260954025239068566629835795743688953682977063177961562066325115897436769886363585786336677) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5180260954025239068566629835795743688953682977063177961562066325115897436769886363585786336677 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631792498767268296737097708546363210866217111249241311447942062716539505987604470185325191834203 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH2)) = N3.frac (9631792498767268296737097708546363210866217111249241311447942062716539505987604470185325191834203) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9631792498767268296737097708546363210866217111249241311447942062716539505987604470185325191834203 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631792498767268296737097708546363210866217111249241311447942062716539505987604470185325191834203 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH2)) = q11EdgeS003G029082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082E2AtanDown ^ 2) 1 4 q11EdgeS003G029082E2AtanH2 q11EdgeS003G029082E2AtanH1 q11EdgeS003G029082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_623d59c283e9e058 : q11EdgeS003G029082E2AtanH0 = N3.frac (8735179230522401370135725872469982690832016959725360433427330781746349710743754491474072851296692449375204526465605435517) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E2AtanH0_exact : hsum (-q11EdgeS003G029082E2AtanDown ^ 2) 0 6 = q11EdgeS003G029082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G029082E2AtanDown = N3.frac (16460336309) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16460336309 : Int) * (16460336309 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270942671405383743481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E2AtanDown ^ 2) = (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) := pow_two q11EdgeS003G029082E2AtanDown
  have hBridge8 : (q11EdgeS003G029082E2AtanDown ^ 2) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082E2AtanDown ^ 2)) = N3.frac (-270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082E2AtanH0 = N3.frac (8735179230522401370135725872469982690832016959725360433427330781746349710743754491474072851296692449375204526465605435517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_623d59c283e9e058
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082E2AtanH1 = N3.frac (9631792498767268296737097708546363210866217111249241311447942062716539505987604470185325191834203) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5399937bd2db6cca
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-270942671405383743481 : Int) * (9631792498767268296737097708546363210866217111249241311447942062716539505987604470185325191834203 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2609663590038339979274060137865106582466020893057019656882763579181549303466933713154833386586443130073296664834080643 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH1) = N3.frac (-2609663590038339979274060137865106582466020893057019656882763579181549303466933713154833386586443130073296664834080643) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2609663590038339979274060137865106582466020893057019656882763579181549303466933713154833386586443130073296664834080643 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735179230522401370135725872469982690832016959725360433427330781746349710743754491474072851296692449375204526465605435517 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH1)) = N3.frac (8735179230522401370135725872469982690832016959725360433427330781746349710743754491474072851296692449375204526465605435517) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735179230522401370135725872469982690832016959725360433427330781746349710743754491474072851296692449375204526465605435517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735179230522401370135725872469982690832016959725360433427330781746349710743754491474072851296692449375204526465605435517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082E2AtanDown ^ 2)) * q11EdgeS003G029082E2AtanH1)) = q11EdgeS003G029082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082E2AtanDown ^ 2) 0 5 q11EdgeS003G029082E2AtanH1 q11EdgeS003G029082E2AtanH0 q11EdgeS003G029082E2AtanH1_exact hBridge33
theorem q11EdgeS003G029082E2AtanP0_exact : (q11EdgeS003G029082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G029082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6360130c90586218 : q11EdgeS003G029082E2AtanP1 = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E2AtanP1_exact : (q11EdgeS003G029082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G029082E2AtanP1 = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6360130c90586218
  have hBridge2 : q11EdgeS003G029082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082E2AtanDown = N3.frac (16460336309) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16460336309 : Int) * (16460336309 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270942671405383743481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E2AtanDown ^ 2) = (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) := pow_two q11EdgeS003G029082E2AtanDown
  have hBridge10 : (q11EdgeS003G029082E2AtanDown ^ 2) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (270942671405383743481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270942671405383743481 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082E2AtanP0 * (q11EdgeS003G029082E2AtanDown ^ 2)) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (270942671405383743481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (270942671405383743481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082E2AtanP0 * (q11EdgeS003G029082E2AtanDown ^ 2)) = q11EdgeS003G029082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E2AtanDown ^ 2) 0 q11EdgeS003G029082E2AtanP0 q11EdgeS003G029082E2AtanP1 q11EdgeS003G029082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bd521bf4d9e82bd7 : q11EdgeS003G029082E2AtanP2 = N3.frac (73409931188285749641777934980669209997361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E2AtanP2_exact : (q11EdgeS003G029082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G029082E2AtanP2 = N3.frac (73409931188285749641777934980669209997361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bd521bf4d9e82bd7
  have hBridge2 : q11EdgeS003G029082E2AtanP1 = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6360130c90586218
  have hBridge3 : q11EdgeS003G029082E2AtanDown = N3.frac (16460336309) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16460336309 : Int) * (16460336309 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270942671405383743481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E2AtanDown ^ 2) = (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) := pow_two q11EdgeS003G029082E2AtanDown
  have hBridge10 : (q11EdgeS003G029082E2AtanDown ^ 2) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (270942671405383743481 : Int) * (270942671405383743481 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (73409931188285749641777934980669209997361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082E2AtanP1 * (q11EdgeS003G029082E2AtanDown ^ 2)) = N3.frac (73409931188285749641777934980669209997361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73409931188285749641777934980669209997361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (73409931188285749641777934980669209997361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082E2AtanP1 * (q11EdgeS003G029082E2AtanDown ^ 2)) = q11EdgeS003G029082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E2AtanDown ^ 2) 1 q11EdgeS003G029082E2AtanP1 q11EdgeS003G029082E2AtanP2 q11EdgeS003G029082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_47fcb2cedf153b36 : q11EdgeS003G029082E2AtanP3 = N3.frac (19889882863839537632970498737437143159114396010516112310953641) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E2AtanP3_exact : (q11EdgeS003G029082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G029082E2AtanP3 = N3.frac (19889882863839537632970498737437143159114396010516112310953641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_47fcb2cedf153b36
  have hBridge2 : q11EdgeS003G029082E2AtanP2 = N3.frac (73409931188285749641777934980669209997361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bd521bf4d9e82bd7
  have hBridge3 : q11EdgeS003G029082E2AtanDown = N3.frac (16460336309) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16460336309 : Int) * (16460336309 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270942671405383743481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E2AtanDown ^ 2) = (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) := pow_two q11EdgeS003G029082E2AtanDown
  have hBridge10 : (q11EdgeS003G029082E2AtanDown ^ 2) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73409931188285749641777934980669209997361 : Int) * (270942671405383743481 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (19889882863839537632970498737437143159114396010516112310953641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082E2AtanP2 * (q11EdgeS003G029082E2AtanDown ^ 2)) = N3.frac (19889882863839537632970498737437143159114396010516112310953641) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19889882863839537632970498737437143159114396010516112310953641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (19889882863839537632970498737437143159114396010516112310953641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082E2AtanP2 * (q11EdgeS003G029082E2AtanDown ^ 2)) = q11EdgeS003G029082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E2AtanDown ^ 2) 2 q11EdgeS003G029082E2AtanP2 q11EdgeS003G029082E2AtanP3 q11EdgeS003G029082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7e7644399bb0b92c : q11EdgeS003G029082E2AtanP4 = N3.frac (5389017997068848814423909366673105850357685663416883837527075501196127909626964321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E2AtanP4_exact : (q11EdgeS003G029082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G029082E2AtanP4 = N3.frac (5389017997068848814423909366673105850357685663416883837527075501196127909626964321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7e7644399bb0b92c
  have hBridge2 : q11EdgeS003G029082E2AtanP3 = N3.frac (19889882863839537632970498737437143159114396010516112310953641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_47fcb2cedf153b36
  have hBridge3 : q11EdgeS003G029082E2AtanDown = N3.frac (16460336309) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16460336309 : Int) * (16460336309 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270942671405383743481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E2AtanDown ^ 2) = (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) := pow_two q11EdgeS003G029082E2AtanDown
  have hBridge10 : (q11EdgeS003G029082E2AtanDown ^ 2) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19889882863839537632970498737437143159114396010516112310953641 : Int) * (270942671405383743481 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5389017997068848814423909366673105850357685663416883837527075501196127909626964321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082E2AtanP3 * (q11EdgeS003G029082E2AtanDown ^ 2)) = N3.frac (5389017997068848814423909366673105850357685663416883837527075501196127909626964321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5389017997068848814423909366673105850357685663416883837527075501196127909626964321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5389017997068848814423909366673105850357685663416883837527075501196127909626964321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082E2AtanP3 * (q11EdgeS003G029082E2AtanDown ^ 2)) = q11EdgeS003G029082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E2AtanDown ^ 2) 3 q11EdgeS003G029082E2AtanP3 q11EdgeS003G029082E2AtanP4 q11EdgeS003G029082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_561a05fb9f6eb70d : q11EdgeS003G029082E2AtanP5 = N3.frac (1460114932377524358013447947750722730454241171447537910511737214669193447060986951940123445705003341401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E2AtanP5_exact : (q11EdgeS003G029082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G029082E2AtanP5 = N3.frac (1460114932377524358013447947750722730454241171447537910511737214669193447060986951940123445705003341401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_561a05fb9f6eb70d
  have hBridge2 : q11EdgeS003G029082E2AtanP4 = N3.frac (5389017997068848814423909366673105850357685663416883837527075501196127909626964321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7e7644399bb0b92c
  have hBridge3 : q11EdgeS003G029082E2AtanDown = N3.frac (16460336309) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16460336309 : Int) * (16460336309 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270942671405383743481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E2AtanDown ^ 2) = (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) := pow_two q11EdgeS003G029082E2AtanDown
  have hBridge10 : (q11EdgeS003G029082E2AtanDown ^ 2) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5389017997068848814423909366673105850357685663416883837527075501196127909626964321 : Int) * (270942671405383743481 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1460114932377524358013447947750722730454241171447537910511737214669193447060986951940123445705003341401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082E2AtanP4 * (q11EdgeS003G029082E2AtanDown ^ 2)) = N3.frac (1460114932377524358013447947750722730454241171447537910511737214669193447060986951940123445705003341401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1460114932377524358013447947750722730454241171447537910511737214669193447060986951940123445705003341401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1460114932377524358013447947750722730454241171447537910511737214669193447060986951940123445705003341401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082E2AtanP4 * (q11EdgeS003G029082E2AtanDown ^ 2)) = q11EdgeS003G029082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E2AtanDown ^ 2) 4 q11EdgeS003G029082E2AtanP4 q11EdgeS003G029082E2AtanP5 q11EdgeS003G029082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_309f61c3dfecf872 : q11EdgeS003G029082E2AtanP6 = N3.frac (395607440337257687127431836681802048369010020564982867502406707556484466433538651271342966337020161568262727819750851156881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E2AtanP6_exact : (q11EdgeS003G029082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G029082E2AtanP6 = N3.frac (395607440337257687127431836681802048369010020564982867502406707556484466433538651271342966337020161568262727819750851156881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_309f61c3dfecf872
  have hBridge2 : q11EdgeS003G029082E2AtanP5 = N3.frac (1460114932377524358013447947750722730454241171447537910511737214669193447060986951940123445705003341401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_561a05fb9f6eb70d
  have hBridge3 : q11EdgeS003G029082E2AtanDown = N3.frac (16460336309) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16460336309 : Int) * (16460336309 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (270942671405383743481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E2AtanDown ^ 2) = (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanDown) := pow_two q11EdgeS003G029082E2AtanDown
  have hBridge10 : (q11EdgeS003G029082E2AtanDown ^ 2) = N3.frac (270942671405383743481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1460114932377524358013447947750722730454241171447537910511737214669193447060986951940123445705003341401 : Int) * (270942671405383743481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (395607440337257687127431836681802048369010020564982867502406707556484466433538651271342966337020161568262727819750851156881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082E2AtanP5 * (q11EdgeS003G029082E2AtanDown ^ 2)) = N3.frac (395607440337257687127431836681802048369010020564982867502406707556484466433538651271342966337020161568262727819750851156881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (395607440337257687127431836681802048369010020564982867502406707556484466433538651271342966337020161568262727819750851156881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (395607440337257687127431836681802048369010020564982867502406707556484466433538651271342966337020161568262727819750851156881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082E2AtanP5 * (q11EdgeS003G029082E2AtanDown ^ 2)) = q11EdgeS003G029082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E2AtanDown ^ 2) 5 q11EdgeS003G029082E2AtanP5 q11EdgeS003G029082E2AtanP6 q11EdgeS003G029082E2AtanP5_exact hBridge19
def q11EdgeS003G029082E2AtanSeries : QI := ⟨((564928569931711842991551798494791900019250969425986401519334148613523129406088058046274515526152326588610398872771063132593799499002215318262272541025707731 : Rat) / (45045 * 2 ^ 507)), ((564928569948877268262384829714847752636914179487073560733543257396727440824994287224471897371366480111224711104879135957638279988251325942051605263763036461 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G029082E2AtanShifted : QI := ⟨((1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G029082E2AtanPositive : QI := ⟨((1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G029082E2AtanValue : QI := ⟨((5784748375 : Rat) / 8589934592), ((370223896001 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ce584cd6c9b00b57 : q11EdgeS003G029082E2AtanSeries.lo = N3.frac (564928569931711842991551798494791900019250969425986401519334148613523129406088058046274515526152326588610398872771063132593799499002215318262272541025707731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5d9f5bc196cfc5b : q11EdgeS003G029082E2AtanSeries.hi = N3.frac (564928569948877268262384829714847752636914179487073560733543257396727440824994287224471897371366480111224711104879135957638279988251325942051605263763036461) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E2AtanSeries_exact : atser q11EdgeS003G029082E2AtanRatio = q11EdgeS003G029082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082E2AtanRatio q11EdgeS003G029082E2AtanDown q11EdgeS003G029082E2AtanUp q11EdgeS003G029082E2AtanH0 q11EdgeS003G029082E2AtanP6 q11EdgeS003G029082E2AtanSeries
    q11EdgeS003G029082E2AtanDown_exact q11EdgeS003G029082E2AtanUp_exact q11EdgeS003G029082E2AtanH0_exact q11EdgeS003G029082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082E2AtanDown = N3.frac (16460336309) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G029082E2AtanUp = N3.frac (32920672619) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G029082E2AtanH0 = N3.frac (8735179230522401370135725872469982690832016959725360433427330781746349710743754491474072851296692449375204526465605435517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_623d59c283e9e058
  have hBridge7 : q11EdgeS003G029082E2AtanP6 = N3.frac (395607440337257687127431836681802048369010020564982867502406707556484466433538651271342966337020161568262727819750851156881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_309f61c3dfecf872
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (16460336309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16460336309 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G029082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16460336309 : Int) * (8735179230522401370135725872469982690832016959725360433427330781746349710743754491474072851296692449375204526465605435517 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (143783987853790564310716436836688359598503770181871141010455870179732794571967069450992512286310104456056823431282956589908233286753 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanH0) = N3.frac (143783987853790564310716436836688359598503770181871141010455870179732794571967069450992512286310104456056823431282956589908233286753) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16460336309 : Int) * (395607440337257687127431836681802048369010020564982867502406707556484466433538651271342966337020161568262727819750851156881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6511831514293913912913028171256024336318989871890624187912801273277145931230467996876575639989017696327121360782829342631262979492229 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanP6) = N3.frac (6511831514293913912913028171256024336318989871890624187912801273277145931230467996876575639989017696327121360782829342631262979492229) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6511831514293913912913028171256024336318989871890624187912801273277145931230467996876575639989017696327121360782829342631262979492229 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6511831514293913912913028171256024336318989871890624187912801273277145931230467996876575639989017696327121360782829342631262979492229 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanP6) / (13 : Rat)) = N3.frac (6511831514293913912913028171256024336318989871890624187912801273277145931230467996876575639989017696327121360782829342631262979492229) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((143783987853790564310716436836688359598503770181871141010455870179732794571967069450992512286310104456056823431282956589908233286753 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6511831514293913912913028171256024336318989871890624187912801273277145931230467996876575639989017696327121360782829342631262979492229 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (564928569931711842991551798494791900019250969425986401519334148613523129406088058046274515526152326588610398872771063132593799499002215318262272541025707731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanH0) - ((q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanP6) / (13 : Rat))) = N3.frac (564928569931711842991551798494791900019250969425986401519334148613523129406088058046274515526152326588610398872771063132593799499002215318262272541025707731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((143783987853790564310716436836688359598503770181871141010455870179732794571967069450992512286310104456056823431282956589908233286753 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6511831514293913912913028171256024336318989871890624187912801273277145931230467996876575639989017696327121360782829342631262979492229 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (564928569931711843036678790888848723435738254652790650170024748425725155028323770870085136829579469806965068057894955768140750529227222662696924988906854701 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanH0) + ((q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanP6) / (13 : Rat))) = N3.frac (564928569931711843036678790888848723435738254652790650170024748425725155028323770870085136829579469806965068057894955768140750529227222662696924988906854701) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32920672619 : Int) * 549755813888 - (16460336309 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G029082E2AtanUp - q11EdgeS003G029082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((564928569931711843036678790888848723435738254652790650170024748425725155028323770870085136829579469806965068057894955768140750529227222662696924988906854701 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (564928569948877268262384829714847752636914179487073560733543257396727440824994287224471897371366480111224711104879135957638279988251325942051605263763036461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanH0) + ((q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G029082E2AtanUp - q11EdgeS003G029082E2AtanDown)) = N3.frac (564928569948877268262384829714847752636914179487073560733543257396727440824994287224471897371366480111224711104879135957638279988251325942051605263763036461) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G029082E2AtanSeries.lo = N3.frac (564928569931711842991551798494791900019250969425986401519334148613523129406088058046274515526152326588610398872771063132593799499002215318262272541025707731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce584cd6c9b00b57
  have hBridge52 : q11EdgeS003G029082E2AtanSeries.hi = N3.frac (564928569948877268262384829714847752636914179487073560733543257396727440824994287224471897371366480111224711104879135957638279988251325942051605263763036461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5d9f5bc196cfc5b
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (564928569931711842991551798494791900019250969425986401519334148613523129406088058046274515526152326588610398872771063132593799499002215318262272541025707731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (564928569931711842991551798494791900019250969425986401519334148613523129406088058046274515526152326588610398872771063132593799499002215318262272541025707731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanH0) - ((q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanP6) / (13 : Rat))) = q11EdgeS003G029082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (564928569948877268262384829714847752636914179487073560733543257396727440824994287224471897371366480111224711104879135957638279988251325942051605263763036461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (564928569948877268262384829714847752636914179487073560733543257396727440824994287224471897371366480111224711104879135957638279988251325942051605263763036461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanH0) + ((q11EdgeS003G029082E2AtanDown * q11EdgeS003G029082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G029082E2AtanUp - q11EdgeS003G029082E2AtanDown)) = q11EdgeS003G029082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9f64ca4d79b7c501 : q11EdgeS003G029082E2AtanShifted.lo = N3.frac (1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_824ae395f62f8145 : q11EdgeS003G029082E2AtanShifted.hi = N3.frac (1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E2AtanShifted_exact : atanS q11EdgeS003G029082E2AtanReduced = q11EdgeS003G029082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082E2AtanReduced q11EdgeS003G029082E2AtanRatio q11EdgeS003G029082E2AtanIndex q11EdgeS003G029082E2AtanSeries q11EdgeS003G029082E2AtanShifted
    q11EdgeS003G029082E2AtanIndex_exact q11EdgeS003G029082E2AtanRatio_exact q11EdgeS003G029082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G029082E2AtanSeries.lo = N3.frac (564928569931711842991551798494791900019250969425986401519334148613523129406088058046274515526152326588610398872771063132593799499002215318262272541025707731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce584cd6c9b00b57
  have hBridge9 : q11EdgeS003G029082E2AtanSeries.hi = N3.frac (564928569948877268262384829714847752636914179487073560733543257396727440824994287224471897371366480111224711104879135957638279988251325942051605263763036461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5d9f5bc196cfc5b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (564928569931711842991551798494791900019250969425986401519334148613523129406088058046274515526152326588610398872771063132593799499002215318262272541025707731 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G029082E2AtanSeries.lo) = N3.frac (1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (564928569948877268262384829714847752636914179487073560733543257396727440824994287224471897371366480111224711104879135957638279988251325942051605263763036461 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G029082E2AtanSeries.hi) = N3.frac (1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G029082E2AtanShifted.lo = N3.frac (1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f64ca4d79b7c501
  have hBridge21 : q11EdgeS003G029082E2AtanShifted.hi = N3.frac (1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_824ae395f62f8145
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G029082E2AtanSeries.lo) = q11EdgeS003G029082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G029082E2AtanSeries.hi) = q11EdgeS003G029082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G029082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ef62b8a0f3e421c2 : q11EdgeS003G029082E2AtanPositive.lo = N3.frac (1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0cdae7bfb30c586 : q11EdgeS003G029082E2AtanPositive.hi = N3.frac (1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E2AtanPositive_exact : atanP q11EdgeS003G029082E2AtanMagnitude = q11EdgeS003G029082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082E2AtanMagnitude q11EdgeS003G029082E2AtanReduced q11EdgeS003G029082E2AtanShifted q11EdgeS003G029082E2AtanPositive
    q11EdgeS003G029082E2AtanReduced_exact q11EdgeS003G029082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082E2AtanMagnitude = N3.frac (1671909042726101922929) (2095497579050000000000) := rfl
  have hInt5 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (1671909042726101922929 : Int) * 1 ≤ (1 : Int) * 2095497579050000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 423588536323898077071 rfl
  have hBridge8 : q11EdgeS003G029082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082E2AtanShifted.lo = N3.frac (1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f64ca4d79b7c501
  have hBridge10 : q11EdgeS003G029082E2AtanShifted.hi = N3.frac (1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_824ae395f62f8145
  have hBridge11 : q11EdgeS003G029082E2AtanPositive.lo = N3.frac (1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef62b8a0f3e421c2
  have hBridge12 : q11EdgeS003G029082E2AtanPositive.hi = N3.frac (1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0cdae7bfb30c586
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS003G029082E2AtanShifted.lo = q11EdgeS003G029082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS003G029082E2AtanShifted.hi = q11EdgeS003G029082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS003G029082E2AtanValue_exact : atanI q11EdgeS003G029082E2AtanArgument = q11EdgeS003G029082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082E2AtanArgument q11EdgeS003G029082E2AtanMagnitude q11EdgeS003G029082E2AtanPositive q11EdgeS003G029082E2AtanValue
    q11EdgeS003G029082E2AtanMagnitude_exact q11EdgeS003G029082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082E2AtanArgument = N3.frac (1671909042726101922929) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (0 : Int) * 2095497579050000000000 ≤ (1671909042726101922929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1671909042726101922929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082E2AtanPositive.lo = N3.frac (1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef62b8a0f3e421c2
  have hBridge10 : q11EdgeS003G029082E2AtanPositive.hi = N3.frac (1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0cdae7bfb30c586
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (740447792000 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1634989008857342456403513458681819449859752280095722473945660652113988101415853968466223641849101366131273418140335584476654153156674478867485877599330689764621507574628352 rfl
  have hInt13 : (1212129708016465240481452078732452784157651718880792194914091784876269647225542051235640299070513907394592020129604180252246829180211032998080426882224938446044080310243427 : Int) * 1099511627776 < ((740447792000 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164936283289651080397562345683405206043551442609475932332108631038970234265891213720261969830834580632174954497920560525911658868586843521273686918045310235378492425371647 rfl
  have hBridge14 : (rdn q11EdgeS003G029082E2AtanPositive.lo) = N3.frac (740447792000) 1099511627776 := root129_rdn_cert (740447792000 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((740447792002 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1634989015568289361906299439271178826823478151230548076621329003863642664131540446107809122536356399364329913306758355842003116878271315062890345932242031232610485170864127 rfl
  have hInt17 : (1212129708018102263004350430006126710660462240835087148956726151372031287074205134428151985990982463787660150203116932592389916271382720255733800334586935372719033722417053 : Int) * 1099511627776 ≤ (740447792002 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164936276578704174894776365094045829079825571474650329656440279289315671550204736078676489143579547399118459331497789160562695146990007325869218585133968767389514829135872 rfl
  have hBridge18 : (rup q11EdgeS003G029082E2AtanPositive.hi) = N3.frac (740447792002) 1099511627776 := root129_rup_cert (740447792002 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082E2AtanValue.lo = N3.frac (5784748375) (8589934592) := rfl
  have hBridge20 : q11EdgeS003G029082E2AtanValue.hi = N3.frac (370223896001) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (740447792000 : Int) * 8589934592 = (5784748375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082E2AtanPositive.lo) = q11EdgeS003G029082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (740447792002 : Int) * 549755813888 = (370223896001 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082E2AtanPositive.hi) = q11EdgeS003G029082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082E2 : EV := ⟨⟨((-72236582129 : Rat) / 274877906944), ((-144473164257 : Rat) / 549755813888)⟩, ⟨((-180399197533 : Rat) / 274877906944), ((-721596790131 : Rat) / 1099511627776)⟩, ⟨((5784748375 : Rat) / 8589934592), ((370223896001 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G029082E2AtU_exact : edge q11EdgeS003G029082E2U q11EdgeS003G029082Y = q11EdgeS003G029082E2 := by
  refine q11Edge082_exact q11EdgeS003G029082E2U q11EdgeS003G029082Y q11EdgeS003G029082E2LogArgument q11EdgeS003G029082E2AtanArgument q11EdgeS003G029082E2LogValue q11EdgeS003G029082E2AtanValue q11EdgeS003G029082E2
    q11EdgeS003G029082E2LogArgument_exact q11EdgeS003G029082E2AtanArgument_exact q11EdgeS003G029082E2LogValue_exact q11EdgeS003G029082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082E2U = N3.frac (1671909042726101922929) (5167468587700631605000) := rfl
  have hBridge5 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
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
  have hInt17 : 0 < (5167468587700631605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5167468587700631604999 rfl
  have hInt18 : (0 : Int) * 5167468587700631605000 ≤ (1671909042726101922929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1671909042726101922929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082E2LogValue.lo = N3.frac (-180399197533) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G029082E2LogValue.hi = N3.frac (-721596790131) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-180399197533 : Int) * (274877906944 : Int) = (-180399197533 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E2LogValue.lo) = N3.frac (-180399197533) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-721596790131 : Int) * (1099511627776 : Int) = (-721596790131 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E2LogValue.hi) = N3.frac (-721596790131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082E2AtanValue.lo = N3.frac (5784748375) (8589934592) := rfl
  have hBridge37 : q11EdgeS003G029082E2AtanValue.hi = N3.frac (370223896001) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-180399197533 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-455277104477 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E2LogValue.lo) - (1 : Rat)) = N3.frac (-455277104477) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1420422949586017317249215365120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1671909042726101922929 : Int) * (-455277104477 : Int) * (1420422949586017317249215365120000 : Int) = (-761181907921252562060296934853133 : Int) * 5167468587700631605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E2LogValue.lo) - (1 : Rat))) = N3.frac (-761181907921252562060296934853133) (1420422949586017317249215365120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (69356589335254751818809344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (5784748375 : Int) * (69356589335254751818809344 : Int) = (18940509711290502412109375 : Int) * 1033493717540126321 * 8589934592 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082E2AtanValue.lo) = N3.frac (18940509711290502412109375) (69356589335254751818809344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1420422949586017317249215365120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (69356589335254751818809344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1420422949586017317249215365120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-761181907921252562060296934853133 : Int) * 69356589335254751818809344 + (18940509711290502412109375 : Int) * 1420422949586017317249215365120000) * (1420422949586017317249215365120000 : Int) = (-373280269034023072660296934853133 : Int) * 1420422949586017317249215365120000 * 69356589335254751818809344 := rfl
  have hBridge57 : ((q11EdgeS003G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082E2AtanValue.lo)) = N3.frac (-373280269034023072660296934853133) (1420422949586017317249215365120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-721596790131 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1821108417907 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1821108417907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1671909042726101922929 : Int) * (-1821108417907 : Int) * (5681691798344069268996861460480000 : Int) = (-3044727631683338339198461637489603 : Int) * 5167468587700631605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E2LogValue.hi) - (1 : Rat))) = N3.frac (-3044727631683338339198461637489603) (5681691798344069268996861460480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (370223896001 : Int) * (4438821717456304116403798016 : Int) = (1212192621525866369342265625 : Int) * 1033493717540126321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082E2AtanValue.hi) = N3.frac (1212192621525866369342265625) (4438821717456304116403798016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3044727631683338339198461637489603 : Int) * 4438821717456304116403798016 + (1212192621525866369342265625 : Int) * 5681691798344069268996861460480000) * (5681691798344069268996861460480000 : Int) = (-1493121076130229386440361637489603 : Int) * 5681691798344069268996861460480000 * 4438821717456304116403798016 := rfl
  have hBridge77 : ((q11EdgeS003G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082E2AtanValue.hi)) = N3.frac (-1493121076130229386440361637489603) (5681691798344069268996861460480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1420422949586017317249215365120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-288946328516 : Int) * 1420422949586017317249215365120000 ≤ (-373280269034023072660296934853133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485150203292570805326715438497792 rfl
  have hInt80 : (-373280269034023072660296934853133 : Int) * 1099511627776 < ((-288946328516 : Int)+1) * 1420422949586017317249215365120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 935272746293446511922499926622207 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082E2AtanValue.lo))) = N3.frac (-288946328516) 1099511627776 := root129_rdn_cert (-288946328516 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5681691798344069268996861460480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-288946328514 : Int)-1) * 5681691798344069268996861460480000 < (-1493121076130229386440361637489603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2705240356171269681498548781187071 rfl
  have hInt84 : (-1493121076130229386440361637489603 : Int) * 1099511627776 ≤ (-288946328514 : Int) * 5681691798344069268996861460480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2976451442172799587498312679292928 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082E2AtanValue.hi))) = N3.frac (-288946328514) 1099511627776 := root129_rup_cert (-288946328514 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082E2.g.lo = N3.frac (-72236582129) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-288946328516 : Int) * 274877906944 = (-72236582129 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082E2AtanValue.lo))) = q11EdgeS003G029082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082E2.g.hi = N3.frac (-144473164257) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-288946328514 : Int) * 549755813888 = (-144473164257 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082E2AtanValue.hi))) = q11EdgeS003G029082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082E2.l.lo = N3.frac (-180399197533) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-180399197533 : Int) * 274877906944 = (-180399197533 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E2LogValue.lo) = q11EdgeS003G029082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082E2.l.hi = N3.frac (-721596790131) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-721596790131 : Int) * 1099511627776 = (-721596790131 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E2LogValue.hi) = q11EdgeS003G029082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082E2.a.lo = N3.frac (5784748375) (8589934592) := rfl
  have hInt107 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5784748375 : Int) * 8589934592 = (5784748375 : Int) * 8589934592 := rfl
  have hBridge110 : q11EdgeS003G029082E2AtanValue.lo = q11EdgeS003G029082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082E2.a.hi = N3.frac (370223896001) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (370223896001 : Int) * 549755813888 = (370223896001 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G029082E2AtanValue.hi = q11EdgeS003G029082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082E2_exact : edge (q11EdgeS003G029082X - 2) q11EdgeS003G029082Y = q11EdgeS003G029082E2 := by
  rw [q11EdgeS003G029082E2U_exact]
  exact q11EdgeS003G029082E2AtU_exact

end Li2Lean.P0.Q11Data
end
