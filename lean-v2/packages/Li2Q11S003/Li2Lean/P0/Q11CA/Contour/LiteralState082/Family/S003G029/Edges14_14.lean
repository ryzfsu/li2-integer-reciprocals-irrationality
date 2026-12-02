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
def q11EdgeS003G029082E0U : Rat := ((12006846218127365132929 : Rat) / 5167468587700631605000)
def q11EdgeS003G029082E0LogArgument : Rat := ((148555466209563821652145983702130021840119041 : Rat) / 26702731604872760189284668915924876025000000)
def q11EdgeS003G029082E0AtanArgument : Rat := ((12006846218127365132929 : Rat) / 2095497579050000000000)
theorem q11EdgeS003G029082E0U_exact : q11EdgeS003G029082X = q11EdgeS003G029082E0U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : q11EdgeS003G029082E0U = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12006846218127365132929 : Int) * 5167468587700631605000 = (12006846218127365132929 : Int) * 5167468587700631605000 := rfl
  have hBridge6 : q11EdgeS003G029082X = q11EdgeS003G029082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G029082E0LogArgument_exact : q11EdgeS003G029082E0U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082E0LogArgument := by
  have hBridge1 : q11EdgeS003G029082E0U = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hInt2 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12006846218127365132929 : Int) * (12006846218127365132929 : Int) * (26702731604872760189284668915924876025000000 : Int) = (144164356105759410653243483702130021840119041 : Int) * 5167468587700631605000 * 5167468587700631605000 := rfl
  have hBridge6 : (q11EdgeS003G029082E0U * q11EdgeS003G029082E0U) = N3.frac (144164356105759410653243483702130021840119041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E0U ^ 2) = (q11EdgeS003G029082E0U * q11EdgeS003G029082E0U) := pow_two q11EdgeS003G029082E0U
  have hBridge8 : (q11EdgeS003G029082E0U ^ 2) = N3.frac (144164356105759410653243483702130021840119041) (26702731604872760189284668915924876025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144164356105759410653243483702130021840119041 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 26702731604872760189284668915924876025000000) * (26702731604872760189284668915924876025000000 : Int) = (148555466209563821652145983702130021840119041 : Int) * 26702731604872760189284668915924876025000000 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082E0U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (148555466209563821652145983702130021840119041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082E0LogArgument = N3.frac (148555466209563821652145983702130021840119041) (26702731604872760189284668915924876025000000) := rfl
  have hInt23 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148555466209563821652145983702130021840119041 : Int) * 26702731604872760189284668915924876025000000 = (148555466209563821652145983702130021840119041 : Int) * 26702731604872760189284668915924876025000000 := rfl
  have hBridge26 : ((q11EdgeS003G029082E0U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082E0AtanArgument_exact : q11EdgeS003G029082E0U / q11EdgeS003G029082Y = q11EdgeS003G029082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G029082E0U = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12006846218127365132929 : Int) * 1033493717540126321 * (2095497579050000000000 : Int) = (12006846218127365132929 : Int) * 5167468587700631605000 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082E0U / q11EdgeS003G029082Y) = N3.frac (12006846218127365132929) (2095497579050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082E0AtanArgument = N3.frac (12006846218127365132929) (2095497579050000000000) := rfl
  have hInt10 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12006846218127365132929 : Int) * 2095497579050000000000 = (12006846218127365132929 : Int) * 2095497579050000000000 := rfl
  have hBridge13 : (q11EdgeS003G029082E0U / q11EdgeS003G029082Y) = q11EdgeS003G029082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082E0LogK : Int := 3
def q11EdgeS003G029082E0LogDown : Rat := ((382307475327 : Rat) / 549755813888)
def q11EdgeS003G029082E0LogUp : Rat := ((764614950655 : Rat) / 1099511627776)
def q11EdgeS003G029082E0LogY : Rat := ((-167448338561 : Rat) / 932063289215)
theorem q11EdgeS003G029082E0LogK_exact : logRed q11EdgeS003G029082E0LogArgument = q11EdgeS003G029082E0LogK := by
  have hBridge1 : q11EdgeS003G029082E0LogArgument = N3.frac (148555466209563821652145983702130021840119041) (26702731604872760189284668915924876025000000) := rfl
  have hInt2 : (26702731604872760189284668915924876025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (968003624419699849901013132448230109298561 : Int) * 148555466209563821652145983702130021840119041 + (-5385300344777264381495872440788166303597330 : Int) * 26702731604872760189284668915924876025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082E0LogArgument.num = (148555466209563821652145983702130021840119041 : Int) ∧ q11EdgeS003G029082E0LogArgument.den = (26702731604872760189284668915924876025000000 : Nat) := N3.canonical hInt2 (968003624419699849901013132448230109298561) (-5385300344777264381495872440788166303597330) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 148555466209563821652145983702130021840119041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (148555466209563821652145983702130021840119041 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 148555466209563821652145983702130021840119041 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26702731604872760189284668915924876025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26702731604872760189284668915924876025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26702731604872760189284668915924876025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (106810926419491040757138675663699504100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148555466209563821652145983702130021840119041 : Int) * 1 * (106810926419491040757138675663699504100000000 : Int) = (148555466209563821652145983702130021840119041 : Int) * 26702731604872760189284668915924876025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G029082E0LogArgument / pow2z (2 : Int)) = N3.frac (148555466209563821652145983702130021840119041) (106810926419491040757138675663699504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (106810926419491040757138675663699504100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106810926419491040757138675663699504099999999 rfl
  have hInt41 : (4 : Int) * 106810926419491040757138675663699504100000000 < (148555466209563821652145983702130021840119041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18422692950727301927883248451592049120357122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G029082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G029082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 148555466209563821652145983702130021840119041 : Int) - (Nat.log2 26702731604872760189284668915924876025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G029082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G029082E0LogDown_exact : rdn (q11EdgeS003G029082E0LogArgument / pow2z q11EdgeS003G029082E0LogK) = q11EdgeS003G029082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G029082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G029082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E0LogArgument = N3.frac (148555466209563821652145983702130021840119041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213621852838982081514277351327399008200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148555466209563821652145983702130021840119041 : Int) * 1 * (213621852838982081514277351327399008200000000 : Int) = (148555466209563821652145983702130021840119041 : Int) * 26702731604872760189284668915924876025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082E0LogArgument / pow2z q11EdgeS003G029082E0LogK) = N3.frac (148555466209563821652145983702130021840119041) (213621852838982081514277351327399008200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (213621852838982081514277351327399008200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (764614950654 : Int) * 213621852838982081514277351327399008200000000 ≤ (148555466209563821652145983702130021840119041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5748219081001602240732978816176228722082816 rfl
  have hInt18 : (148555466209563821652145983702130021840119041 : Int) * 1099511627776 < ((764614950654 : Int)+1) * 213621852838982081514277351327399008200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207873633757980479273544372511222779477917183 rfl
  have hBridge19 : (rdn (q11EdgeS003G029082E0LogArgument / pow2z q11EdgeS003G029082E0LogK)) = N3.frac (764614950654) 1099511627776 := root129_rdn_cert (764614950654 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082E0LogDown = N3.frac (382307475327) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (764614950654 : Int) * 549755813888 = (382307475327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G029082E0LogArgument / pow2z q11EdgeS003G029082E0LogK)) = q11EdgeS003G029082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082E0LogUp_exact : rup (q11EdgeS003G029082E0LogArgument / pow2z q11EdgeS003G029082E0LogK) = q11EdgeS003G029082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G029082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G029082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E0LogArgument = N3.frac (148555466209563821652145983702130021840119041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213621852838982081514277351327399008200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148555466209563821652145983702130021840119041 : Int) * 1 * (213621852838982081514277351327399008200000000 : Int) = (148555466209563821652145983702130021840119041 : Int) * 26702731604872760189284668915924876025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082E0LogArgument / pow2z q11EdgeS003G029082E0LogK) = N3.frac (148555466209563821652145983702130021840119041) (213621852838982081514277351327399008200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (213621852838982081514277351327399008200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((764614950655 : Int)-1) * 213621852838982081514277351327399008200000000 < (148555466209563821652145983702130021840119041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5748219081001602240732978816176228722082815 rfl
  have hInt18 : (148555466209563821652145983702130021840119041 : Int) * 1099511627776 ≤ (764614950655 : Int) * 213621852838982081514277351327399008200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207873633757980479273544372511222779477917184 rfl
  have hBridge19 : (rup (q11EdgeS003G029082E0LogArgument / pow2z q11EdgeS003G029082E0LogK)) = N3.frac (764614950655) 1099511627776 := root129_rup_cert (764614950655 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082E0LogUp = N3.frac (764614950655) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (764614950655 : Int) * 1099511627776 = (764614950655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G029082E0LogArgument / pow2z q11EdgeS003G029082E0LogK)) = q11EdgeS003G029082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082E0LogY_exact : logCoordinate q11EdgeS003G029082E0LogDown = q11EdgeS003G029082E0LogY := by
  have hBridge1 : q11EdgeS003G029082E0LogDown = N3.frac (382307475327) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((382307475327 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-167448338561 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082E0LogDown - (1 : Rat)) = N3.frac (-167448338561) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((382307475327 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (932063289215 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082E0LogDown + (1 : Rat)) = N3.frac (932063289215) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-167448338561 : Int) * 549755813888 * (932063289215 : Int) = (-167448338561 : Int) * 549755813888 * (932063289215 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082E0LogDown - (1 : Rat)) / (q11EdgeS003G029082E0LogDown + (1 : Rat))) = N3.frac (-167448338561) (932063289215) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082E0LogDown = ((q11EdgeS003G029082E0LogDown - (1 : Rat)) / (q11EdgeS003G029082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082E0LogDown = N3.frac (-167448338561) (932063289215) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082E0LogY = N3.frac (-167448338561) (932063289215) := rfl
  have hInt23 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-167448338561 : Int) * 932063289215 = (-167448338561 : Int) * 932063289215 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082E0LogDown = q11EdgeS003G029082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082E0LogH0 : Rat := ((49525427011501312446415816641472895579393401941026501844304216406246258907715458191191109828966047223685399430840609854884 : Rat) / 48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875)
def q11EdgeS003G029082E0LogH1 : Rat := ((19169113558701186935561196950705743322671215028337302136131815376795220175817236834616433246840129 : Rat) / 56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875)
def q11EdgeS003G029082E0LogH2 : Rat := ((13288873704636607301668507948678446799823013451271563463804457429173928224 : Rat) / 64909402621402003441932971516765798171001878349626086531736785417960171875)
def q11EdgeS003G029082E0LogH3 : Rat := ((76641691732561452180453183728286444321700963475183 : Rat) / 523015845178100766690014086463049922585268537683125)
def q11EdgeS003G029082E0LogH4 : Rat := ((9808512240906685604434964 : Rat) / 86005455535126188796306275)
def q11EdgeS003G029082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082E0LogP1 : Rat := ((28038946086839279550721 : Rat) / 868741975102284735316225)
def q11EdgeS003G029082E0LogP2 : Rat := ((786182497660679747544201233020270443611619841 : Rat) / 754712619304618710952401279167460205750748250625)
def q11EdgeS003G029082E0LogP3 : Rat := ((22043728666324447456925318206616446827503578652727167990769529455361 : Rat) / 655650531529313166080131025421876749202039175248748348805422074928890625)
def q11EdgeS003G029082E0LogP4 : Rat := ((618082919627984716719757215307779613141757596758834169438332326083139765623397955904865281 : Rat) / 569591137737638331371374066541150661952603547141793770335562886214608036219730692066497812890625)
def q11EdgeS003G029082E0LogP5 : Rat := ((17330393660645279004030954296531538761779389668255577124188032020310074185467679877924577635969465268055711417601 : Rat) / 494827729998953434593233758811988509157208888180839529539433754425116505153060085200786123166754690752700432990712890625)
def q11EdgeS003G029082E0LogP6 : Rat := ((485925973514534202969776140497030665810121378794796555461214286348506923824919641802123788304479962637503767581937481771448197291640321 : Rat) / 429877619494670878091630618520628348789922739868287940825618704222392336141802653777788560288345980227422666891760989665634504276150293212890625)
theorem q11EdgeS003G029082E0LogH6_exact : hsum (q11EdgeS003G029082E0LogY ^ 2) 6 0 = q11EdgeS003G029082E0LogH6 := by
  have hBridge1 : q11EdgeS003G029082E0LogY = N3.frac (-167448338561) (932063289215) := rfl
  have hInt2 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-167448338561 : Int) * (-167448338561 : Int) * (868741975102284735316225 : Int) = (28038946086839279550721 : Int) * 932063289215 * 932063289215 := rfl
  have hBridge6 : (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) = N3.frac (28038946086839279550721) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E0LogY ^ 2) = (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) := pow_two q11EdgeS003G029082E0LogY
  have hBridge8 : (q11EdgeS003G029082E0LogY ^ 2) = N3.frac (28038946086839279550721) (868741975102284735316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082E0LogH5_exact : hsum (q11EdgeS003G029082E0LogY ^ 2) 5 1 = q11EdgeS003G029082E0LogH5 := by
  have hBridge1 : q11EdgeS003G029082E0LogY = N3.frac (-167448338561) (932063289215) := rfl
  have hInt2 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-167448338561 : Int) * (-167448338561 : Int) * (868741975102284735316225 : Int) = (28038946086839279550721 : Int) * 932063289215 * 932063289215 := rfl
  have hBridge6 : (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) = N3.frac (28038946086839279550721) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E0LogY ^ 2) = (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) := pow_two q11EdgeS003G029082E0LogY
  have hBridge8 : (q11EdgeS003G029082E0LogY ^ 2) = N3.frac (28038946086839279550721) (868741975102284735316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28038946086839279550721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 868741975102284735316225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH6)) = q11EdgeS003G029082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082E0LogY ^ 2) 5 0 q11EdgeS003G029082E0LogH6 q11EdgeS003G029082E0LogH5 q11EdgeS003G029082E0LogH6_exact hBridge32
theorem q11EdgeS003G029082E0LogH4_exact : hsum (q11EdgeS003G029082E0LogY ^ 2) 4 2 = q11EdgeS003G029082E0LogH4 := by
  have hBridge1 : q11EdgeS003G029082E0LogY = N3.frac (-167448338561) (932063289215) := rfl
  have hInt2 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-167448338561 : Int) * (-167448338561 : Int) * (868741975102284735316225 : Int) = (28038946086839279550721 : Int) * 932063289215 * 932063289215 := rfl
  have hBridge6 : (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) = N3.frac (28038946086839279550721) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E0LogY ^ 2) = (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) := pow_two q11EdgeS003G029082E0LogY
  have hBridge8 : (q11EdgeS003G029082E0LogY ^ 2) = N3.frac (28038946086839279550721) (868741975102284735316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E0LogH4 = N3.frac (9808512240906685604434964) (86005455535126188796306275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9556161726125132088478475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28038946086839279550721 : Int) * (1 : Int) * (9556161726125132088478475 : Int) = (28038946086839279550721 : Int) * 868741975102284735316225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH5) = N3.frac (28038946086839279550721) (9556161726125132088478475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9556161726125132088478475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86005455535126188796306275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9556161726125132088478475 + (28038946086839279550721 : Int) * 9) * (86005455535126188796306275 : Int) = (9808512240906685604434964 : Int) * 9 * 9556161726125132088478475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH5)) = N3.frac (9808512240906685604434964) (86005455535126188796306275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86005455535126188796306275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86005455535126188796306275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9808512240906685604434964 : Int) * 86005455535126188796306275 = (9808512240906685604434964 : Int) * 86005455535126188796306275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH5)) = q11EdgeS003G029082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082E0LogY ^ 2) 4 1 q11EdgeS003G029082E0LogH5 q11EdgeS003G029082E0LogH4 q11EdgeS003G029082E0LogH5_exact hBridge32
theorem q11EdgeS003G029082E0LogH3_exact : hsum (q11EdgeS003G029082E0LogY ^ 2) 3 3 = q11EdgeS003G029082E0LogH3 := by
  have hBridge1 : q11EdgeS003G029082E0LogY = N3.frac (-167448338561) (932063289215) := rfl
  have hInt2 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-167448338561 : Int) * (-167448338561 : Int) * (868741975102284735316225 : Int) = (28038946086839279550721 : Int) * 932063289215 * 932063289215 := rfl
  have hBridge6 : (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) = N3.frac (28038946086839279550721) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E0LogY ^ 2) = (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) := pow_two q11EdgeS003G029082E0LogY
  have hBridge8 : (q11EdgeS003G029082E0LogY ^ 2) = N3.frac (28038946086839279550721) (868741975102284735316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E0LogH3 = N3.frac (76641691732561452180453183728286444321700963475183) (523015845178100766690014086463049922585268537683125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082E0LogH4 = N3.frac (9808512240906685604434964) (86005455535126188796306275) := rfl
  have hInt19 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86005455535126188796306275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74716549311157252384287726637578560369324076811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28038946086839279550721 : Int) * (9808512240906685604434964 : Int) * (74716549311157252384287726637578560369324076811875 : Int) = (275020345914885685166493870101126278910983809044 : Int) * 868741975102284735316225 * 86005455535126188796306275 := rfl
  have hBridge23 : ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH4) = N3.frac (275020345914885685166493870101126278910983809044) (74716549311157252384287726637578560369324076811875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74716549311157252384287726637578560369324076811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (523015845178100766690014086463049922585268537683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74716549311157252384287726637578560369324076811875 + (275020345914885685166493870101126278910983809044 : Int) * 7) * (523015845178100766690014086463049922585268537683125 : Int) = (76641691732561452180453183728286444321700963475183 : Int) * 7 * 74716549311157252384287726637578560369324076811875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH4)) = N3.frac (76641691732561452180453183728286444321700963475183) (523015845178100766690014086463049922585268537683125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (523015845178100766690014086463049922585268537683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (523015845178100766690014086463049922585268537683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76641691732561452180453183728286444321700963475183 : Int) * 523015845178100766690014086463049922585268537683125 = (76641691732561452180453183728286444321700963475183 : Int) * 523015845178100766690014086463049922585268537683125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH4)) = q11EdgeS003G029082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082E0LogY ^ 2) 3 2 q11EdgeS003G029082E0LogH4 q11EdgeS003G029082E0LogH3 q11EdgeS003G029082E0LogH4_exact hBridge32
theorem q11EdgeS003G029082E0LogH2_exact : hsum (q11EdgeS003G029082E0LogY ^ 2) 2 4 = q11EdgeS003G029082E0LogH2 := by
  have hBridge1 : q11EdgeS003G029082E0LogY = N3.frac (-167448338561) (932063289215) := rfl
  have hInt2 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-167448338561 : Int) * (-167448338561 : Int) * (868741975102284735316225 : Int) = (28038946086839279550721 : Int) * 932063289215 * 932063289215 := rfl
  have hBridge6 : (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) = N3.frac (28038946086839279550721) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E0LogY ^ 2) = (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) := pow_two q11EdgeS003G029082E0LogY
  have hBridge8 : (q11EdgeS003G029082E0LogY ^ 2) = N3.frac (28038946086839279550721) (868741975102284735316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E0LogH2 = N3.frac (13288873704636607301668507948678446799823013451271563463804457429173928224) (64909402621402003441932971516765798171001878349626086531736785417960171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082E0LogH3 = N3.frac (76641691732561452180453183728286444321700963475183) (523015845178100766690014086463049922585268537683125) := rfl
  have hInt19 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (523015845178100766690014086463049922585268537683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64909402621402003441932971516765798171001878349626086531736785417960171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28038946086839279550721 : Int) * (76641691732561452180453183728286444321700963475183 : Int) * (64909402621402003441932971516765798171001878349626086531736785417960171875 : Int) = (306993180356206613281913645325287165622637781346346157457100345581893849 : Int) * 868741975102284735316225 * 523015845178100766690014086463049922585268537683125 := rfl
  have hBridge23 : ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH3) = N3.frac (306993180356206613281913645325287165622637781346346157457100345581893849) (64909402621402003441932971516765798171001878349626086531736785417960171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64909402621402003441932971516765798171001878349626086531736785417960171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64909402621402003441932971516765798171001878349626086531736785417960171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64909402621402003441932971516765798171001878349626086531736785417960171875 + (306993180356206613281913645325287165622637781346346157457100345581893849 : Int) * 5) * (64909402621402003441932971516765798171001878349626086531736785417960171875 : Int) = (13288873704636607301668507948678446799823013451271563463804457429173928224 : Int) * 5 * 64909402621402003441932971516765798171001878349626086531736785417960171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH3)) = N3.frac (13288873704636607301668507948678446799823013451271563463804457429173928224) (64909402621402003441932971516765798171001878349626086531736785417960171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64909402621402003441932971516765798171001878349626086531736785417960171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64909402621402003441932971516765798171001878349626086531736785417960171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13288873704636607301668507948678446799823013451271563463804457429173928224 : Int) * 64909402621402003441932971516765798171001878349626086531736785417960171875 = (13288873704636607301668507948678446799823013451271563463804457429173928224 : Int) * 64909402621402003441932971516765798171001878349626086531736785417960171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH3)) = q11EdgeS003G029082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082E0LogY ^ 2) 2 3 q11EdgeS003G029082E0LogH3 q11EdgeS003G029082E0LogH2 q11EdgeS003G029082E0LogH3_exact hBridge32
theorem q11EdgeS003G029082E0LogH1_exact : hsum (q11EdgeS003G029082E0LogY ^ 2) 1 5 = q11EdgeS003G029082E0LogH1 := by
  have hBridge1 : q11EdgeS003G029082E0LogY = N3.frac (-167448338561) (932063289215) := rfl
  have hInt2 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-167448338561 : Int) * (-167448338561 : Int) * (868741975102284735316225 : Int) = (28038946086839279550721 : Int) * 932063289215 * 932063289215 := rfl
  have hBridge6 : (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) = N3.frac (28038946086839279550721) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E0LogY ^ 2) = (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) := pow_two q11EdgeS003G029082E0LogY
  have hBridge8 : (q11EdgeS003G029082E0LogY ^ 2) = N3.frac (28038946086839279550721) (868741975102284735316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E0LogH1 = N3.frac (19169113558701186935561196950705743322671215028337302136131815376795220175817236834616433246840129) (56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082E0LogH2 = N3.frac (13288873704636607301668507948678446799823013451271563463804457429173928224) (64909402621402003441932971516765798171001878349626086531736785417960171875) := rfl
  have hInt19 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64909402621402003441932971516765798171001878349626086531736785417960171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28038946086839279550721 : Int) * (13288873704636607301668507948678446799823013451271563463804457429173928224 : Int) * (56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875 : Int) = (372606013359122000305852754847771478235297972658107715058240131713154980566123996422005421449504 : Int) * 868741975102284735316225 * 64909402621402003441932971516765798171001878349626086531736785417960171875 := rfl
  have hBridge23 : ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH2) = N3.frac (372606013359122000305852754847771478235297972658107715058240131713154980566123996422005421449504) (56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875 + (372606013359122000305852754847771478235297972658107715058240131713154980566123996422005421449504 : Int) * 3) * (56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875 : Int) = (19169113558701186935561196950705743322671215028337302136131815376795220175817236834616433246840129 : Int) * 3 * 56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH2)) = N3.frac (19169113558701186935561196950705743322671215028337302136131815376795220175817236834616433246840129) (56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19169113558701186935561196950705743322671215028337302136131815376795220175817236834616433246840129 : Int) * 56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875 = (19169113558701186935561196950705743322671215028337302136131815376795220175817236834616433246840129 : Int) * 56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH2)) = q11EdgeS003G029082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082E0LogY ^ 2) 1 4 q11EdgeS003G029082E0LogH2 q11EdgeS003G029082E0LogH1 q11EdgeS003G029082E0LogH2_exact hBridge32
theorem q11EdgeS003G029082E0LogH0_exact : hsum (q11EdgeS003G029082E0LogY ^ 2) 0 6 = q11EdgeS003G029082E0LogH0 := by
  have hBridge1 : q11EdgeS003G029082E0LogY = N3.frac (-167448338561) (932063289215) := rfl
  have hInt2 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-167448338561 : Int) * (-167448338561 : Int) * (868741975102284735316225 : Int) = (28038946086839279550721 : Int) * 932063289215 * 932063289215 := rfl
  have hBridge6 : (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) = N3.frac (28038946086839279550721) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E0LogY ^ 2) = (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) := pow_two q11EdgeS003G029082E0LogY
  have hBridge8 : (q11EdgeS003G029082E0LogY ^ 2) = N3.frac (28038946086839279550721) (868741975102284735316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082E0LogH0 = N3.frac (49525427011501312446415816641472895579393401941026501844304216406246258907715458191191109828966047223685399430840609854884) (48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082E0LogH1 = N3.frac (19169113558701186935561196950705743322671215028337302136131815376795220175817236834616433246840129) (56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875) := rfl
  have hInt19 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28038946086839279550721 : Int) * (19169113558701186935561196950705743322671215028337302136131815376795220175817236834616433246840129 : Int) * (48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875 : Int) = (537481741604922421685674519086033172829722011123388419900274718159724897562509756313283635457332839168056564760033683009 : Int) * 868741975102284735316225 * 56389522636026194805766032587573915533307751167037583263220725735246195585753338514583283476171875 := rfl
  have hBridge23 : ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH1) = N3.frac (537481741604922421685674519086033172829722011123388419900274718159724897562509756313283635457332839168056564760033683009) (48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875 + (537481741604922421685674519086033172829722011123388419900274718159724897562509756313283635457332839168056564760033683009 : Int) * 1) * (48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875 : Int) = (49525427011501312446415816641472895579393401941026501844304216406246258907715458191191109828966047223685399430840609854884 : Int) * 1 * 48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH1)) = N3.frac (49525427011501312446415816641472895579393401941026501844304216406246258907715458191191109828966047223685399430840609854884) (48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49525427011501312446415816641472895579393401941026501844304216406246258907715458191191109828966047223685399430840609854884 : Int) * 48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875 = (49525427011501312446415816641472895579393401941026501844304216406246258907715458191191109828966047223685399430840609854884 : Int) * 48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082E0LogY ^ 2) * q11EdgeS003G029082E0LogH1)) = q11EdgeS003G029082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082E0LogY ^ 2) 0 5 q11EdgeS003G029082E0LogH1 q11EdgeS003G029082E0LogH0 q11EdgeS003G029082E0LogH1_exact hBridge32
theorem q11EdgeS003G029082E0LogP0_exact : (q11EdgeS003G029082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082E0LogP0 := by
  have hBridge1 : q11EdgeS003G029082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082E0LogP1_exact : (q11EdgeS003G029082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082E0LogP1 := by
  have hBridge1 : q11EdgeS003G029082E0LogP1 = N3.frac (28038946086839279550721) (868741975102284735316225) := rfl
  have hBridge2 : q11EdgeS003G029082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082E0LogY = N3.frac (-167448338561) (932063289215) := rfl
  have hInt4 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-167448338561 : Int) * (-167448338561 : Int) * (868741975102284735316225 : Int) = (28038946086839279550721 : Int) * 932063289215 * 932063289215 := rfl
  have hBridge8 : (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) = N3.frac (28038946086839279550721) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E0LogY ^ 2) = (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) := pow_two q11EdgeS003G029082E0LogY
  have hBridge10 : (q11EdgeS003G029082E0LogY ^ 2) = N3.frac (28038946086839279550721) (868741975102284735316225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28038946086839279550721 : Int) * (868741975102284735316225 : Int) = (28038946086839279550721 : Int) * 1 * 868741975102284735316225 := rfl
  have hBridge15 : (q11EdgeS003G029082E0LogP0 * (q11EdgeS003G029082E0LogY ^ 2)) = N3.frac (28038946086839279550721) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28038946086839279550721 : Int) * 868741975102284735316225 = (28038946086839279550721 : Int) * 868741975102284735316225 := rfl
  have hBridge19 : (q11EdgeS003G029082E0LogP0 * (q11EdgeS003G029082E0LogY ^ 2)) = q11EdgeS003G029082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E0LogY ^ 2) 0 q11EdgeS003G029082E0LogP0 q11EdgeS003G029082E0LogP1 q11EdgeS003G029082E0LogP0_exact hBridge19
theorem q11EdgeS003G029082E0LogP2_exact : (q11EdgeS003G029082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082E0LogP2 := by
  have hBridge1 : q11EdgeS003G029082E0LogP2 = N3.frac (786182497660679747544201233020270443611619841) (754712619304618710952401279167460205750748250625) := rfl
  have hBridge2 : q11EdgeS003G029082E0LogP1 = N3.frac (28038946086839279550721) (868741975102284735316225) := rfl
  have hBridge3 : q11EdgeS003G029082E0LogY = N3.frac (-167448338561) (932063289215) := rfl
  have hInt4 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-167448338561 : Int) * (-167448338561 : Int) * (868741975102284735316225 : Int) = (28038946086839279550721 : Int) * 932063289215 * 932063289215 := rfl
  have hBridge8 : (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) = N3.frac (28038946086839279550721) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E0LogY ^ 2) = (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) := pow_two q11EdgeS003G029082E0LogY
  have hBridge10 : (q11EdgeS003G029082E0LogY ^ 2) = N3.frac (28038946086839279550721) (868741975102284735316225) := hBridge9.trans hBridge8
  have hInt11 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (754712619304618710952401279167460205750748250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28038946086839279550721 : Int) * (28038946086839279550721 : Int) * (754712619304618710952401279167460205750748250625 : Int) = (786182497660679747544201233020270443611619841 : Int) * 868741975102284735316225 * 868741975102284735316225 := rfl
  have hBridge15 : (q11EdgeS003G029082E0LogP1 * (q11EdgeS003G029082E0LogY ^ 2)) = N3.frac (786182497660679747544201233020270443611619841) (754712619304618710952401279167460205750748250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (754712619304618710952401279167460205750748250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (754712619304618710952401279167460205750748250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (786182497660679747544201233020270443611619841 : Int) * 754712619304618710952401279167460205750748250625 = (786182497660679747544201233020270443611619841 : Int) * 754712619304618710952401279167460205750748250625 := rfl
  have hBridge19 : (q11EdgeS003G029082E0LogP1 * (q11EdgeS003G029082E0LogY ^ 2)) = q11EdgeS003G029082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E0LogY ^ 2) 1 q11EdgeS003G029082E0LogP1 q11EdgeS003G029082E0LogP2 q11EdgeS003G029082E0LogP1_exact hBridge19
theorem q11EdgeS003G029082E0LogP3_exact : (q11EdgeS003G029082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082E0LogP3 := by
  have hBridge1 : q11EdgeS003G029082E0LogP3 = N3.frac (22043728666324447456925318206616446827503578652727167990769529455361) (655650531529313166080131025421876749202039175248748348805422074928890625) := rfl
  have hBridge2 : q11EdgeS003G029082E0LogP2 = N3.frac (786182497660679747544201233020270443611619841) (754712619304618710952401279167460205750748250625) := rfl
  have hBridge3 : q11EdgeS003G029082E0LogY = N3.frac (-167448338561) (932063289215) := rfl
  have hInt4 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-167448338561 : Int) * (-167448338561 : Int) * (868741975102284735316225 : Int) = (28038946086839279550721 : Int) * 932063289215 * 932063289215 := rfl
  have hBridge8 : (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) = N3.frac (28038946086839279550721) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E0LogY ^ 2) = (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) := pow_two q11EdgeS003G029082E0LogY
  have hBridge10 : (q11EdgeS003G029082E0LogY ^ 2) = N3.frac (28038946086839279550721) (868741975102284735316225) := hBridge9.trans hBridge8
  have hInt11 : (754712619304618710952401279167460205750748250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (655650531529313166080131025421876749202039175248748348805422074928890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (786182497660679747544201233020270443611619841 : Int) * (28038946086839279550721 : Int) * (655650531529313166080131025421876749202039175248748348805422074928890625 : Int) = (22043728666324447456925318206616446827503578652727167990769529455361 : Int) * 754712619304618710952401279167460205750748250625 * 868741975102284735316225 := rfl
  have hBridge15 : (q11EdgeS003G029082E0LogP2 * (q11EdgeS003G029082E0LogY ^ 2)) = N3.frac (22043728666324447456925318206616446827503578652727167990769529455361) (655650531529313166080131025421876749202039175248748348805422074928890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (655650531529313166080131025421876749202039175248748348805422074928890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (655650531529313166080131025421876749202039175248748348805422074928890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22043728666324447456925318206616446827503578652727167990769529455361 : Int) * 655650531529313166080131025421876749202039175248748348805422074928890625 = (22043728666324447456925318206616446827503578652727167990769529455361 : Int) * 655650531529313166080131025421876749202039175248748348805422074928890625 := rfl
  have hBridge19 : (q11EdgeS003G029082E0LogP2 * (q11EdgeS003G029082E0LogY ^ 2)) = q11EdgeS003G029082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E0LogY ^ 2) 2 q11EdgeS003G029082E0LogP2 q11EdgeS003G029082E0LogP3 q11EdgeS003G029082E0LogP2_exact hBridge19
theorem q11EdgeS003G029082E0LogP4_exact : (q11EdgeS003G029082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082E0LogP4 := by
  have hBridge1 : q11EdgeS003G029082E0LogP4 = N3.frac (618082919627984716719757215307779613141757596758834169438332326083139765623397955904865281) (569591137737638331371374066541150661952603547141793770335562886214608036219730692066497812890625) := rfl
  have hBridge2 : q11EdgeS003G029082E0LogP3 = N3.frac (22043728666324447456925318206616446827503578652727167990769529455361) (655650531529313166080131025421876749202039175248748348805422074928890625) := rfl
  have hBridge3 : q11EdgeS003G029082E0LogY = N3.frac (-167448338561) (932063289215) := rfl
  have hInt4 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-167448338561 : Int) * (-167448338561 : Int) * (868741975102284735316225 : Int) = (28038946086839279550721 : Int) * 932063289215 * 932063289215 := rfl
  have hBridge8 : (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) = N3.frac (28038946086839279550721) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E0LogY ^ 2) = (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) := pow_two q11EdgeS003G029082E0LogY
  have hBridge10 : (q11EdgeS003G029082E0LogY ^ 2) = N3.frac (28038946086839279550721) (868741975102284735316225) := hBridge9.trans hBridge8
  have hInt11 : (655650531529313166080131025421876749202039175248748348805422074928890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (569591137737638331371374066541150661952603547141793770335562886214608036219730692066497812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22043728666324447456925318206616446827503578652727167990769529455361 : Int) * (28038946086839279550721 : Int) * (569591137737638331371374066541150661952603547141793770335562886214608036219730692066497812890625 : Int) = (618082919627984716719757215307779613141757596758834169438332326083139765623397955904865281 : Int) * 655650531529313166080131025421876749202039175248748348805422074928890625 * 868741975102284735316225 := rfl
  have hBridge15 : (q11EdgeS003G029082E0LogP3 * (q11EdgeS003G029082E0LogY ^ 2)) = N3.frac (618082919627984716719757215307779613141757596758834169438332326083139765623397955904865281) (569591137737638331371374066541150661952603547141793770335562886214608036219730692066497812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (569591137737638331371374066541150661952603547141793770335562886214608036219730692066497812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (569591137737638331371374066541150661952603547141793770335562886214608036219730692066497812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (618082919627984716719757215307779613141757596758834169438332326083139765623397955904865281 : Int) * 569591137737638331371374066541150661952603547141793770335562886214608036219730692066497812890625 = (618082919627984716719757215307779613141757596758834169438332326083139765623397955904865281 : Int) * 569591137737638331371374066541150661952603547141793770335562886214608036219730692066497812890625 := rfl
  have hBridge19 : (q11EdgeS003G029082E0LogP3 * (q11EdgeS003G029082E0LogY ^ 2)) = q11EdgeS003G029082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E0LogY ^ 2) 3 q11EdgeS003G029082E0LogP3 q11EdgeS003G029082E0LogP4 q11EdgeS003G029082E0LogP3_exact hBridge19
theorem q11EdgeS003G029082E0LogP5_exact : (q11EdgeS003G029082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082E0LogP5 := by
  have hBridge1 : q11EdgeS003G029082E0LogP5 = N3.frac (17330393660645279004030954296531538761779389668255577124188032020310074185467679877924577635969465268055711417601) (494827729998953434593233758811988509157208888180839529539433754425116505153060085200786123166754690752700432990712890625) := rfl
  have hBridge2 : q11EdgeS003G029082E0LogP4 = N3.frac (618082919627984716719757215307779613141757596758834169438332326083139765623397955904865281) (569591137737638331371374066541150661952603547141793770335562886214608036219730692066497812890625) := rfl
  have hBridge3 : q11EdgeS003G029082E0LogY = N3.frac (-167448338561) (932063289215) := rfl
  have hInt4 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-167448338561 : Int) * (-167448338561 : Int) * (868741975102284735316225 : Int) = (28038946086839279550721 : Int) * 932063289215 * 932063289215 := rfl
  have hBridge8 : (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) = N3.frac (28038946086839279550721) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E0LogY ^ 2) = (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) := pow_two q11EdgeS003G029082E0LogY
  have hBridge10 : (q11EdgeS003G029082E0LogY ^ 2) = N3.frac (28038946086839279550721) (868741975102284735316225) := hBridge9.trans hBridge8
  have hInt11 : (569591137737638331371374066541150661952603547141793770335562886214608036219730692066497812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (494827729998953434593233758811988509157208888180839529539433754425116505153060085200786123166754690752700432990712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (618082919627984716719757215307779613141757596758834169438332326083139765623397955904865281 : Int) * (28038946086839279550721 : Int) * (494827729998953434593233758811988509157208888180839529539433754425116505153060085200786123166754690752700432990712890625 : Int) = (17330393660645279004030954296531538761779389668255577124188032020310074185467679877924577635969465268055711417601 : Int) * 569591137737638331371374066541150661952603547141793770335562886214608036219730692066497812890625 * 868741975102284735316225 := rfl
  have hBridge15 : (q11EdgeS003G029082E0LogP4 * (q11EdgeS003G029082E0LogY ^ 2)) = N3.frac (17330393660645279004030954296531538761779389668255577124188032020310074185467679877924577635969465268055711417601) (494827729998953434593233758811988509157208888180839529539433754425116505153060085200786123166754690752700432990712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (494827729998953434593233758811988509157208888180839529539433754425116505153060085200786123166754690752700432990712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (494827729998953434593233758811988509157208888180839529539433754425116505153060085200786123166754690752700432990712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17330393660645279004030954296531538761779389668255577124188032020310074185467679877924577635969465268055711417601 : Int) * 494827729998953434593233758811988509157208888180839529539433754425116505153060085200786123166754690752700432990712890625 = (17330393660645279004030954296531538761779389668255577124188032020310074185467679877924577635969465268055711417601 : Int) * 494827729998953434593233758811988509157208888180839529539433754425116505153060085200786123166754690752700432990712890625 := rfl
  have hBridge19 : (q11EdgeS003G029082E0LogP4 * (q11EdgeS003G029082E0LogY ^ 2)) = q11EdgeS003G029082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E0LogY ^ 2) 4 q11EdgeS003G029082E0LogP4 q11EdgeS003G029082E0LogP5 q11EdgeS003G029082E0LogP4_exact hBridge19
theorem q11EdgeS003G029082E0LogP6_exact : (q11EdgeS003G029082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082E0LogP6 := by
  have hBridge1 : q11EdgeS003G029082E0LogP6 = N3.frac (485925973514534202969776140497030665810121378794796555461214286348506923824919641802123788304479962637503767581937481771448197291640321) (429877619494670878091630618520628348789922739868287940825618704222392336141802653777788560288345980227422666891760989665634504276150293212890625) := rfl
  have hBridge2 : q11EdgeS003G029082E0LogP5 = N3.frac (17330393660645279004030954296531538761779389668255577124188032020310074185467679877924577635969465268055711417601) (494827729998953434593233758811988509157208888180839529539433754425116505153060085200786123166754690752700432990712890625) := rfl
  have hBridge3 : q11EdgeS003G029082E0LogY = N3.frac (-167448338561) (932063289215) := rfl
  have hInt4 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-167448338561 : Int) * (-167448338561 : Int) * (868741975102284735316225 : Int) = (28038946086839279550721 : Int) * 932063289215 * 932063289215 := rfl
  have hBridge8 : (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) = N3.frac (28038946086839279550721) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E0LogY ^ 2) = (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) := pow_two q11EdgeS003G029082E0LogY
  have hBridge10 : (q11EdgeS003G029082E0LogY ^ 2) = N3.frac (28038946086839279550721) (868741975102284735316225) := hBridge9.trans hBridge8
  have hInt11 : (494827729998953434593233758811988509157208888180839529539433754425116505153060085200786123166754690752700432990712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (429877619494670878091630618520628348789922739868287940825618704222392336141802653777788560288345980227422666891760989665634504276150293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17330393660645279004030954296531538761779389668255577124188032020310074185467679877924577635969465268055711417601 : Int) * (28038946086839279550721 : Int) * (429877619494670878091630618520628348789922739868287940825618704222392336141802653777788560288345980227422666891760989665634504276150293212890625 : Int) = (485925973514534202969776140497030665810121378794796555461214286348506923824919641802123788304479962637503767581937481771448197291640321 : Int) * 494827729998953434593233758811988509157208888180839529539433754425116505153060085200786123166754690752700432990712890625 * 868741975102284735316225 := rfl
  have hBridge15 : (q11EdgeS003G029082E0LogP5 * (q11EdgeS003G029082E0LogY ^ 2)) = N3.frac (485925973514534202969776140497030665810121378794796555461214286348506923824919641802123788304479962637503767581937481771448197291640321) (429877619494670878091630618520628348789922739868287940825618704222392336141802653777788560288345980227422666891760989665634504276150293212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429877619494670878091630618520628348789922739868287940825618704222392336141802653777788560288345980227422666891760989665634504276150293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (429877619494670878091630618520628348789922739868287940825618704222392336141802653777788560288345980227422666891760989665634504276150293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (485925973514534202969776140497030665810121378794796555461214286348506923824919641802123788304479962637503767581937481771448197291640321 : Int) * 429877619494670878091630618520628348789922739868287940825618704222392336141802653777788560288345980227422666891760989665634504276150293212890625 = (485925973514534202969776140497030665810121378794796555461214286348506923824919641802123788304479962637503767581937481771448197291640321 : Int) * 429877619494670878091630618520628348789922739868287940825618704222392336141802653777788560288345980227422666891760989665634504276150293212890625 := rfl
  have hBridge19 : (q11EdgeS003G029082E0LogP5 * (q11EdgeS003G029082E0LogY ^ 2)) = q11EdgeS003G029082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E0LogY ^ 2) 5 q11EdgeS003G029082E0LogP5 q11EdgeS003G029082E0LogP6 q11EdgeS003G029082E0LogP5_exact hBridge19
def q11EdgeS003G029082E0LogPositive : QI := ⟨((1886973642759 : Rat) / 1099511627776), ((471743410921 : Rat) / 274877906944)⟩
theorem q11EdgeS003G029082E0LogPositive_exact : logPos q11EdgeS003G029082E0LogArgument q11EdgeS003G029082E0LogK = q11EdgeS003G029082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082E0LogArgument q11EdgeS003G029082E0LogK q11EdgeS003G029082E0LogDown q11EdgeS003G029082E0LogUp q11EdgeS003G029082E0LogY q11EdgeS003G029082E0LogH0 q11EdgeS003G029082E0LogP6 q11EdgeS003G029082E0LogPositive
    q11EdgeS003G029082E0LogDown_exact q11EdgeS003G029082E0LogUp_exact q11EdgeS003G029082E0LogY_exact q11EdgeS003G029082E0LogH0_exact q11EdgeS003G029082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082E0LogDown = N3.frac (382307475327) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G029082E0LogUp = N3.frac (764614950655) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G029082E0LogY = N3.frac (-167448338561) (932063289215) := rfl
  have hBridge7 : q11EdgeS003G029082E0LogH0 = N3.frac (49525427011501312446415816641472895579393401941026501844304216406246258907715458191191109828966047223685399430840609854884) (48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875) := rfl
  have hBridge8 : q11EdgeS003G029082E0LogP6 = N3.frac (485925973514534202969776140497030665810121378794796555461214286348506923824919641802123788304479962637503767581937481771448197291640321) (429877619494670878091630618520628348789922739868287940825618704222392336141802653777788560288345980227422666891760989665634504276150293212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (382307475327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382307475326 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (932063289215 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 932063289214 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-167448338561 : Int) * 1 < (0 : Int) * 932063289215 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167448338560 rfl
  have hBridge16 : q11EdgeS003G029082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G029082E0LogY) = N3.frac (167448338561) (932063289215) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-167448338561) (932063289215))
  have hInt18 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45659865400144030208704491459346320061365374120819976534619160140608994469052121323442512908590815410999218861970977081980165673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-167448338561 : Int) * (49525427011501312446415816641472895579393401941026501844304216406246258907715458191191109828966047223685399430840609854884 : Int) * (45659865400144030208704491459346320061365374120819976534619160140608994469052121323442512908590815410999218861970977081980165673828125 : Int) = (-8292950469599966207423278835966651372683266623230560236698543338272934276718800098251809626494041480085586862047915143808329111381924 : Int) * 932063289215 * 48987945269896390024730142122386862406563679929903113424403941688086534010152948434877826193508714384517342866080576171875 := rfl
  have hBridge22 : (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogH0) = N3.frac (-8292950469599966207423278835966651372683266623230560236698543338272934276718800098251809626494041480085586862047915143808329111381924) (45659865400144030208704491459346320061365374120819976534619160140608994469052121323442512908590815410999218861970977081980165673828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45659865400144030208704491459346320061365374120819976534619160140608994469052121323442512908590815410999218861970977081980165673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45659865400144030208704491459346320061365374120819976534619160140608994469052121323442512908590815410999218861970977081980165673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8292950469599966207423278835966651372683266623230560236698543338272934276718800098251809626494041480085586862047915143808329111381924 : Int) * (45659865400144030208704491459346320061365374120819976534619160140608994469052121323442512908590815410999218861970977081980165673828125 : Int) = (-16585900939199932414846557671933302745366533246461120473397086676545868553437600196503619252988082960171173724095830287616658222763848 : Int) * 1 * 45659865400144030208704491459346320061365374120819976534619160140608994469052121323442512908590815410999218861970977081980165673828125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogH0)) = N3.frac (-16585900939199932414846557671933302745366533246461120473397086676545868553437600196503619252988082960171173724095830287616658222763848) (45659865400144030208704491459346320061365374120819976534619160140608994469052121323442512908590815410999218861970977081980165673828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (429877619494670878091630618520628348789922739868287940825618704222392336141802653777788560288345980227422666891760989665634504276150293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (400673147986117144797957516461141756101709653967361273996645452194949209680536504139541451211155083162694924645182028411374919105624624969693526175537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167448338561 : Int) * (485925973514534202969776140497030665810121378794796555461214286348506923824919641802123788304479962637503767581937481771448197291640321 : Int) * (400673147986117144797957516461141756101709653967361273996645452194949209680536504139541451211155083162694924645182028411374919105624624969693526175537109375 : Int) = (81367496928645242273097366824326693743772451976935219763986023324654787817487781269100872272840452936765361389973323756001223763363711725846718081 : Int) * 932063289215 * 429877619494670878091630618520628348789922739868287940825618704222392336141802653777788560288345980227422666891760989665634504276150293212890625 := rfl
  have hBridge32 : ((-q11EdgeS003G029082E0LogY) * q11EdgeS003G029082E0LogP6) = N3.frac (81367496928645242273097366824326693743772451976935219763986023324654787817487781269100872272840452936765361389973323756001223763363711725846718081) (400673147986117144797957516461141756101709653967361273996645452194949209680536504139541451211155083162694924645182028411374919105624624969693526175537109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (932063289215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-167448338561 : Int) * (-167448338561 : Int) * (868741975102284735316225 : Int) = (28038946086839279550721 : Int) * 932063289215 * 932063289215 := rfl
  have hBridge37 : (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) = N3.frac (28038946086839279550721) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G029082E0LogY ^ 2) = (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogY) := pow_two q11EdgeS003G029082E0LogY
  have hBridge39 : (q11EdgeS003G029082E0LogY ^ 2) = N3.frac (28038946086839279550721) (868741975102284735316225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 868741975102284735316225 - (28038946086839279550721 : Int) * 1) * (868741975102284735316225 : Int) = (840703029015445455765504 : Int) * 1 * 868741975102284735316225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G029082E0LogY ^ 2)) = N3.frac (840703029015445455765504) (868741975102284735316225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (400673147986117144797957516461141756101709653967361273996645452194949209680536504139541451211155083162694924645182028411374919105624624969693526175537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (868741975102284735316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (387741284306450713778001609607637607753643200455660886395555355083805444969929703196336873173908540377818375437522543871308854277263813261236633600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (840703029015445455765504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (81367496928645242273097366824326693743772451976935219763986023324654787817487781269100872272840452936765361389973323756001223763363711725846718081 : Int) * 868741975102284735316225 * (387741284306450713778001609607637607753643200455660886395555355083805444969929703196336873173908540377818375437522543871308854277263813261236633600000000000 : Int) = (81367496928645242273097366824326693743772451976935219763986023324654787817487781269100872272840452936765361389973323756001223763363711725846718081 : Int) * 400673147986117144797957516461141756101709653967361273996645452194949209680536504139541451211155083162694924645182028411374919105624624969693526175537109375 * (840703029015445455765504 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G029082E0LogY) * q11EdgeS003G029082E0LogP6) / ((1 : Rat) - (q11EdgeS003G029082E0LogY ^ 2))) = N3.frac (81367496928645242273097366824326693743772451976935219763986023324654787817487781269100872272840452936765361389973323756001223763363711725846718081) (387741284306450713778001609607637607753643200455660886395555355083805444969929703196336873173908540377818375437522543871308854277263813261236633600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (387741284306450713778001609607637607753643200455660886395555355083805444969929703196336873173908540377818375437522543871308854277263813261236633600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (193870642153225356889000804803818803876821600227830443197777677541902722484964851598168436586954270188909187718761271935654427138631906630618316800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (81367496928645242273097366824326693743772451976935219763986023324654787817487781269100872272840452936765361389973323756001223763363711725846718081 : Int) * (193870642153225356889000804803818803876821600227830443197777677541902722484964851598168436586954270188909187718761271935654427138631906630618316800000000000 : Int) = (81367496928645242273097366824326693743772451976935219763986023324654787817487781269100872272840452936765361389973323756001223763363711725846718081 : Int) * 1 * 387741284306450713778001609607637607753643200455660886395555355083805444969929703196336873173908540377818375437522543871308854277263813261236633600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G029082E0LogY) * q11EdgeS003G029082E0LogP6) / ((1 : Rat) - (q11EdgeS003G029082E0LogY ^ 2)))) = N3.frac (81367496928645242273097366824326693743772451976935219763986023324654787817487781269100872272840452936765361389973323756001223763363711725846718081) (193870642153225356889000804803818803876821600227830443197777677541902722484964851598168436586954270188909187718761271935654427138631906630618316800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G029082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G029082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G029082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G029082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((764614950655 : Int) * 549755813888 - (382307475327 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G029082E0LogUp - q11EdgeS003G029082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (764614950654 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (382307475327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (764614950654 : Int) = (1 : Int) * 1099511627776 * (382307475327 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G029082E0LogUp - q11EdgeS003G029082E0LogDown) / q11EdgeS003G029082E0LogDown) = N3.frac (1) (764614950654) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (45659865400144030208704491459346320061365374120819976534619160140608994469052121323442512908590815410999218861970977081980165673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (193870642153225356889000804803818803876821600227830443197777677541902722484964851598168436586954270188909187718761271935654427138631906630618316800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1279546238211287355467405311705204105587022561503680925105332671776557968400768020547911681473898183246800638943824394775319219114970583762080890880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-16585900939199932414846557671933302745366533246461120473397086676545868553437600196503619252988082960171173724095830287616658222763848 : Int) * 193870642153225356889000804803818803876821600227830443197777677541902722484964851598168436586954270188909187718761271935654427138631906630618316800000000000 - (81367496928645242273097366824326693743772451976935219763986023324654787817487781269100872272840452936765361389973323756001223763363711725846718081 : Int) * 45659865400144030208704491459346320061365374120819976534619160140608994469052121323442512908590815410999218861970977081980165673828125) * (1279546238211287355467405311705204105587022561503680925105332671776557968400768020547911681473898183246800638943824394775319219114970583762080890880000000000 : Int) = (-464793905821542306963866245992288447898059848381552641223510000461243151161784634765825757233518528829168979778303215955985419843628023025446274926236895981 : Int) * 45659865400144030208704491459346320061365374120819976534619160140608994469052121323442512908590815410999218861970977081980165673828125 * 193870642153225356889000804803818803876821600227830443197777677541902722484964851598168436586954270188909187718761271935654427138631906630618316800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082E0LogY) * q11EdgeS003G029082E0LogP6) / ((1 : Rat) - (q11EdgeS003G029082E0LogY ^ 2))))) = N3.frac (-464793905821542306963866245992288447898059848381552641223510000461243151161784634765825757233518528829168979778303215955985419843628023025446274926236895981) (1279546238211287355467405311705204105587022561503680925105332671776557968400768020547911681473898183246800638943824394775319219114970583762080890880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G029082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1279546238211287355467405311705204105587022561503680925105332671776557968400768020547911681473898183246800638943824394775319219114970583762080890880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (62477843662660515403681899985605669218116336010921920171158821864089744550818751003316000071967684728847687448428925526138633745848173035257856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-464793905821542306963866245992288447898059848381552641223510000461243151161784634765825757233518528829168979778303215955985419843628023025446274926236895981 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1279546238211287355467405311705204105587022561503680925105332671776557968400768020547911681473898183246800638943824394775319219114970583762080890880000000000) * (62477843662660515403681899985605669218116336010921920171158821864089744550818751003316000071967684728847687448428925526138633745848173035257856000000000000000000000 : Int) = (107224008614022053695192164835031689707075219008915947129343907125378711191050386678480968127586466807276969503021426042544506034459984363003480452850427748327824231 : Int) * 1279546238211287355467405311705204105587022561503680925105332671776557968400768020547911681473898183246800638943824394775319219114970583762080890880000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082E0LogY) * q11EdgeS003G029082E0LogP6) / ((1 : Rat) - (q11EdgeS003G029082E0LogY ^ 2))))) + ((q11EdgeS003G029082E0LogK : Rat) * L2.lo)) = N3.frac (107224008614022053695192164835031689707075219008915947129343907125378711191050386678480968127586466807276969503021426042544506034459984363003480452850427748327824231) (62477843662660515403681899985605669218116336010921920171158821864089744550818751003316000071967684728847687448428925526138633745848173035257856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (45659865400144030208704491459346320061365374120819976534619160140608994469052121323442512908590815410999218861970977081980165673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (193870642153225356889000804803818803876821600227830443197777677541902722484964851598168436586954270188909187718761271935654427138631906630618316800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6397731191056436777337026558526020527935112807518404625526663358882789842003840102739558407369490916234003194719121973876596095574852918810404454400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-16585900939199932414846557671933302745366533246461120473397086676545868553437600196503619252988082960171173724095830287616658222763848 : Int) * 193870642153225356889000804803818803876821600227830443197777677541902722484964851598168436586954270188909187718761271935654427138631906630618316800000000000 + (81367496928645242273097366824326693743772451976935219763986023324654787817487781269100872272840452936765361389973323756001223763363711725846718081 : Int) * 45659865400144030208704491459346320061365374120819976534619160140608994469052121323442512908590815410999218861970977081980165673828125) * (6397731191056436777337026558526020527935112807518404625526663358882789842003840102739558407369490916234003194719121973876596095574852918810404454400000000000 : Int) = (-2323969523737456737528745239937016029084737454818781375639825497883138216381707177874935222406935074138375005065002228041687731322059346745226400725301086559 : Int) * 45659865400144030208704491459346320061365374120819976534619160140608994469052121323442512908590815410999218861970977081980165673828125 * 193870642153225356889000804803818803876821600227830443197777677541902722484964851598168436586954270188909187718761271935654427138631906630618316800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082E0LogY) * q11EdgeS003G029082E0LogP6) / ((1 : Rat) - (q11EdgeS003G029082E0LogY ^ 2))))) = N3.frac (-2323969523737456737528745239937016029084737454818781375639825497883138216381707177874935222406935074138375005065002228041687731322059346745226400725301086559) (6397731191056436777337026558526020527935112807518404625526663358882789842003840102739558407369490916234003194719121973876596095574852918810404454400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6397731191056436777337026558526020527935112807518404625526663358882789842003840102739558407369490916234003194719121973876596095574852918810404454400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (764614950654 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6397731191056436777337026558526020527935112807518404625526663358882789842003840102739558407369490916234003194719121973876596095574852918810404454400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2323969523737456737528745239937016029084737454818781375639825497883138216381707177874935222406935074138375005065002228041687731322059346745226400725301086559 : Int) * 764614950654 + (1 : Int) * 6397731191056436777337026558526020527935112807518404625526663358882789842003840102739558407369490916234003194719121973876596095574852918810404454400000000000) * (6397731191056436777337026558526020527935112807518404625526663358882789842003840102739558407369490916234003194719121973876596095574852918810404454400000000000 : Int) = (-2323969523729089478707054335897079097016632761135516821188381165001232010317967342450166209278247721345694241773857078444089366109546479652330247125301086559 : Int) * 6397731191056436777337026558526020527935112807518404625526663358882789842003840102739558407369490916234003194719121973876596095574852918810404454400000000000 * 764614950654 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082E0LogY) * q11EdgeS003G029082E0LogP6) / ((1 : Rat) - (q11EdgeS003G029082E0LogY ^ 2))))) + ((q11EdgeS003G029082E0LogUp - q11EdgeS003G029082E0LogDown) / q11EdgeS003G029082E0LogDown)) = N3.frac (-2323969523729089478707054335897079097016632761135516821188381165001232010317967342450166209278247721345694241773857078444089366109546479652330247125301086559) (6397731191056436777337026558526020527935112807518404625526663358882789842003840102739558407369490916234003194719121973876596095574852918810404454400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G029082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6397731191056436777337026558526020527935112807518404625526663358882789842003840102739558407369490916234003194719121973876596095574852918810404454400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (62477843662660515403681899985605669218116336010921920171158821864089744550818751003316000071967684728847687448428925526138633745848173035257856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2323969523729089478707054335897079097016632761135516821188381165001232010317967342450166209278247721345694241773857078444089366109546479652330247125301086559 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 6397731191056436777337026558526020527935112807518404625526663358882789842003840102739558407369490916234003194719121973876596095574852918810404454400000000000) * (62477843662660515403681899985605669218116336010921920171158821864089744550818751003316000071967684728847687448428925526138633745848173035257856000000000000000000000 : Int) = (107224008666547659712101052409616967566505663935164232739822170560217958841123978684883418776173932072007138764151967781651339459193880861016477677387614780578129049 : Int) * 6397731191056436777337026558526020527935112807518404625526663358882789842003840102739558407369490916234003194719121973876596095574852918810404454400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082E0LogY) * q11EdgeS003G029082E0LogP6) / ((1 : Rat) - (q11EdgeS003G029082E0LogY ^ 2))))) + ((q11EdgeS003G029082E0LogUp - q11EdgeS003G029082E0LogDown) / q11EdgeS003G029082E0LogDown)) + ((q11EdgeS003G029082E0LogK : Rat) * L2.hi)) = N3.frac (107224008666547659712101052409616967566505663935164232739822170560217958841123978684883418776173932072007138764151967781651339459193880861016477677387614780578129049) (62477843662660515403681899985605669218116336010921920171158821864089744550818751003316000071967684728847687448428925526138633745848173035257856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (62477843662660515403681899985605669218116336010921920171158821864089744550818751003316000071967684728847687448428925526138633745848173035257856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1886973642759 : Int) * 62477843662660515403681899985605669218116336010921920171158821864089744550818751003316000071967684728847687448428925526138633745848173035257856000000000000000000000 ≤ (107224008614022053695192164835031689707075219008915947129343907125378711191050386678480968127586466807276969503021426042544506034459984363003480452850427748327824231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13418455921146686174360348939040797789483970055110875112711577376569603401056472809002755732718463308386346680769268228499691615988985874706728621804482299225440256 rfl
  have hInt115 : (107224008614022053695192164835031689707075219008915947129343907125378711191050386678480968127586466807276969503021426042544506034459984363003480452850427748327824231 : Int) * 1099511627776 < ((1886973642759 : Int)+1) * 62477843662660515403681899985605669218116336010921920171158821864089744550818751003316000071967684728847687448428925526138633745848173035257856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49059387741513829229321551046564871428632365955811045058447244487520141149762278194313244339249221420461340767659657297638942129859187160551127378195517700774559743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082E0LogY) * q11EdgeS003G029082E0LogP6) / ((1 : Rat) - (q11EdgeS003G029082E0LogY ^ 2))))) + ((q11EdgeS003G029082E0LogK : Rat) * L2.lo))) = N3.frac (1886973642759) 1099511627776 := root129_rdn_cert (1886973642759 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (62477843662660515403681899985605669218116336010921920171158821864089744550818751003316000071967684728847687448428925526138633745848173035257856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1886973643684 : Int)-1) * 62477843662660515403681899985605669218116336010921920171158821864089744550818751003316000071967684728847687448428925526138633745848173035257856000000000000000000000 < (107224008666547659712101052409616967566505663935164232739822170560217958841123978684883418776173932072007138764151967781651339459193880861016477677387614780578129049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36405483195181210185924229587023853361162276269569948067802267581243631595390872128929577567904939574764297926506417270453428625653629251900466695495741010580865023 rfl
  have hInt119 : (107224008666547659712101052409616967566505663935164232739822170560217958841123978684883418776173932072007138764151967781651339459193880861016477677387614780578129049 : Int) * 1099511627776 ≤ (1886973643684 : Int) * 62477843662660515403681899985605669218116336010921920171158821864089744550818751003316000071967684728847687448428925526138633745848173035257856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26072360467479305217757670398581815856954059741351972103356554282846112955427878874386422504062745154083389521922508255685205120194543783357389304504258989419134976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082E0LogY) * q11EdgeS003G029082E0LogP6) / ((1 : Rat) - (q11EdgeS003G029082E0LogY ^ 2))))) + ((q11EdgeS003G029082E0LogUp - q11EdgeS003G029082E0LogDown) / q11EdgeS003G029082E0LogDown)) + ((q11EdgeS003G029082E0LogK : Rat) * L2.hi))) = N3.frac (1886973643684) 1099511627776 := root129_rup_cert (1886973643684 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G029082E0LogPositive.lo = N3.frac (1886973642759) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G029082E0LogPositive.hi = N3.frac (471743410921) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1886973642759 : Int) * 1099511627776 = (1886973642759 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082E0LogY) * q11EdgeS003G029082E0LogP6) / ((1 : Rat) - (q11EdgeS003G029082E0LogY ^ 2))))) + ((q11EdgeS003G029082E0LogK : Rat) * L2.lo))) = q11EdgeS003G029082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1886973643684 : Int) * 274877906944 = (471743410921 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G029082E0LogY * q11EdgeS003G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082E0LogY) * q11EdgeS003G029082E0LogP6) / ((1 : Rat) - (q11EdgeS003G029082E0LogY ^ 2))))) + ((q11EdgeS003G029082E0LogUp - q11EdgeS003G029082E0LogDown) / q11EdgeS003G029082E0LogDown)) + ((q11EdgeS003G029082E0LogK : Rat) * L2.hi))) = q11EdgeS003G029082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G029082E0LogValue : QI := ⟨((1886973642759 : Rat) / 1099511627776), ((471743410921 : Rat) / 274877906944)⟩
theorem q11EdgeS003G029082E0LogValue_exact : logI q11EdgeS003G029082E0LogArgument = q11EdgeS003G029082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082E0LogArgument q11EdgeS003G029082E0LogK q11EdgeS003G029082E0LogPositive q11EdgeS003G029082E0LogValue q11EdgeS003G029082E0LogK_exact q11EdgeS003G029082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082E0LogArgument = N3.frac (148555466209563821652145983702130021840119041) (26702731604872760189284668915924876025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt7 : (0 : Int) * 26702731604872760189284668915924876025000000 < (148555466209563821652145983702130021840119041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148555466209563821652145983702130021840119040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082E0LogPositive.lo = N3.frac (1886973642759) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G029082E0LogPositive.hi = N3.frac (471743410921) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G029082E0LogValue.lo = N3.frac (1886973642759) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G029082E0LogValue.hi = N3.frac (471743410921) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1886973642759 : Int) * 1099511627776 = (1886973642759 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G029082E0LogPositive.lo = q11EdgeS003G029082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (471743410921 : Int) * 274877906944 = (471743410921 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G029082E0LogPositive.hi = q11EdgeS003G029082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082E0AtanMagnitude : Rat := ((12006846218127365132929 : Rat) / 2095497579050000000000)
def q11EdgeS003G029082E0AtanReduced : Rat := ((2095497579050000000000 : Rat) / 12006846218127365132929)
def q11EdgeS003G029082E0AtanRatio : Rat := ((-3624855901927365132929 : Rat) / 50122882451559460531716)
def q11EdgeS003G029082E0AtanDown : Rat := ((-79516001839 : Rat) / 1099511627776)
def q11EdgeS003G029082E0AtanUp : Rat := ((-39758000919 : Rat) / 549755813888)
def q11EdgeS003G029082E0AtanIndex : Nat := 1
theorem q11EdgeS003G029082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082E0AtanArgument = q11EdgeS003G029082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082E0AtanArgument = N3.frac (12006846218127365132929) (2095497579050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (0 : Int) * 2095497579050000000000 ≤ (12006846218127365132929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12006846218127365132929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082E0AtanMagnitude = N3.frac (12006846218127365132929) (2095497579050000000000) := rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12006846218127365132929 : Int) * 2095497579050000000000 = (12006846218127365132929 : Int) * 2095497579050000000000 := rfl
  have hBridge11 : q11EdgeS003G029082E0AtanArgument = q11EdgeS003G029082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082E0AtanMagnitude = q11EdgeS003G029082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G029082E0AtanMagnitude = N3.frac (12006846218127365132929) (2095497579050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (1 : Int) * 2095497579050000000000 < (12006846218127365132929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9911348639077365132928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G029082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12006846218127365132929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12006846218127365132929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2095497579050000000000 * (12006846218127365132929 : Int) = (2095497579050000000000 : Int) * 1 * (12006846218127365132929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G029082E0AtanMagnitude) = N3.frac (2095497579050000000000) (12006846218127365132929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G029082E0AtanReduced = N3.frac (2095497579050000000000) (12006846218127365132929) := rfl
  have hInt14 : (12006846218127365132929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12006846218127365132929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2095497579050000000000 : Int) * 12006846218127365132929 = (2095497579050000000000 : Int) * 12006846218127365132929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G029082E0AtanMagnitude) = q11EdgeS003G029082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G029082E0AtanIndex_exact : atIdx q11EdgeS003G029082E0AtanReduced = q11EdgeS003G029082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G029082E0AtanReduced = N3.frac (2095497579050000000000) (12006846218127365132929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12006846218127365132929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12006846218127365132928 rfl
  have hInt12 : (1 : Int) * 12006846218127365132929 ≤ (2095497579050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4757134414272634867071 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G029082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12006846218127365132929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12006846218127365132928 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2095497579050000000000 : Int) * 8 < (3 : Int) * 12006846218127365132929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19256558021982095398786 rfl
  have hBridge25 : q11EdgeS003G029082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G029082E0AtanIndex]
theorem q11EdgeS003G029082E0AtanRatio_exact : (q11EdgeS003G029082E0AtanReduced - (q11EdgeS003G029082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082E0AtanReduced * ((q11EdgeS003G029082E0AtanIndex : Rat) / 4)) = q11EdgeS003G029082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G029082E0AtanReduced = N3.frac (2095497579050000000000) (12006846218127365132929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G029082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G029082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G029082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12006846218127365132929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48027384872509460531716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2095497579050000000000 : Int) * 4 - (1 : Int) * 12006846218127365132929) * (48027384872509460531716 : Int) = (-3624855901927365132929 : Int) * 12006846218127365132929 * 4 := rfl
  have hBridge16 : (q11EdgeS003G029082E0AtanReduced - ((q11EdgeS003G029082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3624855901927365132929) (48027384872509460531716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12006846218127365132929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12006846218127365132929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2095497579050000000000 : Int) * (1 : Int) * (12006846218127365132929 : Int) = (523874394762500000000 : Int) * 12006846218127365132929 * 4 := rfl
  have hBridge22 : (q11EdgeS003G029082E0AtanReduced * ((q11EdgeS003G029082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (523874394762500000000) (12006846218127365132929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12006846218127365132929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12006846218127365132929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12006846218127365132929 + (523874394762500000000 : Int) * 1) * (12006846218127365132929 : Int) = (12530720612889865132929 : Int) * 1 * 12006846218127365132929 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082E0AtanReduced * ((q11EdgeS003G029082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12530720612889865132929) (12006846218127365132929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (48027384872509460531716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12006846218127365132929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50122882451559460531716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12530720612889865132929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3624855901927365132929 : Int) * 12006846218127365132929 * (50122882451559460531716 : Int) = (-3624855901927365132929 : Int) * 48027384872509460531716 * (12530720612889865132929 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082E0AtanReduced - ((q11EdgeS003G029082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082E0AtanReduced * ((q11EdgeS003G029082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3624855901927365132929) (50122882451559460531716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082E0AtanRatio = N3.frac (-3624855901927365132929) (50122882451559460531716) := rfl
  have hInt35 : (50122882451559460531716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50122882451559460531716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3624855901927365132929 : Int) * 50122882451559460531716 = (-3624855901927365132929 : Int) * 50122882451559460531716 := rfl
  have hBridge38 : ((q11EdgeS003G029082E0AtanReduced - ((q11EdgeS003G029082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082E0AtanReduced * ((q11EdgeS003G029082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082E0AtanDown_exact : rdn q11EdgeS003G029082E0AtanRatio = q11EdgeS003G029082E0AtanDown := by
  have hBridge1 : q11EdgeS003G029082E0AtanRatio = N3.frac (-3624855901927365132929) (50122882451559460531716) := rfl
  have hInt2 : 0 < (50122882451559460531716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-79516001839 : Int) * 50122882451559460531716 ≤ (-3624855901927365132929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12585039032305965189820 rfl
  have hInt4 : (-3624855901927365132929 : Int) * 1099511627776 < ((-79516001839 : Int)+1) * 50122882451559460531716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37537843419253495341895 rfl
  have hBridge5 : (rdn q11EdgeS003G029082E0AtanRatio) = N3.frac (-79516001839) 1099511627776 := root129_rdn_cert (-79516001839 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082E0AtanDown = N3.frac (-79516001839) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79516001839 : Int) * 1099511627776 = (-79516001839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082E0AtanRatio) = q11EdgeS003G029082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082E0AtanUp_exact : rup q11EdgeS003G029082E0AtanRatio = q11EdgeS003G029082E0AtanUp := by
  have hBridge1 : q11EdgeS003G029082E0AtanRatio = N3.frac (-3624855901927365132929) (50122882451559460531716) := rfl
  have hInt2 : 0 < (50122882451559460531716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-79516001838 : Int)-1) * 50122882451559460531716 < (-3624855901927365132929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12585039032305965189819 rfl
  have hInt4 : (-3624855901927365132929 : Int) * 1099511627776 ≤ (-79516001838 : Int) * 50122882451559460531716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37537843419253495341896 rfl
  have hBridge5 : (rup q11EdgeS003G029082E0AtanRatio) = N3.frac (-79516001838) 1099511627776 := root129_rup_cert (-79516001838 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082E0AtanUp = N3.frac (-39758000919) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79516001838 : Int) * 549755813888 = (-39758000919 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082E0AtanRatio) = q11EdgeS003G029082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082E0AtanH0 : Rat := ((8931945849879967246888792732362988027074818569139652703665757717755430963799691645270849207081114417307526813794976755599973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G029082E0AtanH1 : Rat := ((2459352043149778434536370482228359680432820326880356815566344040797273784396377727835651054842916027 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G029082E0AtanH2 : Rat := ((1219869359941719241665181344142052633877643632674142275036428307417324998693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G029082E0AtanH3 : Rat := ((144102608895011333423761980836089263195601402524415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G029082E0AtanH4 : Rat := ((13241278864824782259330647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G029082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082E0AtanP1 : Rat := ((6322794548459851381921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G029082E0AtanP2 : Rat := ((39977730902033615925212192426870653405650241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G029082E0AtanP3 : Rat := ((252770979007173083686023650172150035727097616891794556313436692961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G029082E0AtanP4 : Rat := ((1598218968075413510428310702212182463338449891424086687748834060843319695106864023358081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G029082E0AtanP5 : Rat := ((10105210178592353797663497537311211239391386869794995366883085063283443013878016880721907001456239570872653601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G029082E0AtanP6 : Rat := ((63893167828244735771581706471902464767170924485579058986473593104979767531607298478131099136893474378013570916769201126328186947521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G029082E0AtanH6_exact : hsum (-q11EdgeS003G029082E0AtanDown ^ 2) 6 0 = q11EdgeS003G029082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G029082E0AtanDown = N3.frac (-79516001839) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79516001839 : Int) * (-79516001839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6322794548459851381921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E0AtanDown ^ 2) = (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) := pow_two q11EdgeS003G029082E0AtanDown
  have hBridge8 : (q11EdgeS003G029082E0AtanDown ^ 2) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082E0AtanDown ^ 2)) = N3.frac (-6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082E0AtanH5_exact : hsum (-q11EdgeS003G029082E0AtanDown ^ 2) 5 1 = q11EdgeS003G029082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G029082E0AtanDown = N3.frac (-79516001839) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79516001839 : Int) * (-79516001839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6322794548459851381921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E0AtanDown ^ 2) = (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) := pow_two q11EdgeS003G029082E0AtanDown
  have hBridge8 : (q11EdgeS003G029082E0AtanDown ^ 2) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082E0AtanDown ^ 2)) = N3.frac (-6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6322794548459851381921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH6)) = q11EdgeS003G029082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082E0AtanDown ^ 2) 5 0 q11EdgeS003G029082E0AtanH6 q11EdgeS003G029082E0AtanH5 q11EdgeS003G029082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2d281575008d34b3 : q11EdgeS003G029082E0AtanH4 = N3.frac (13241278864824782259330647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E0AtanH4_exact : hsum (-q11EdgeS003G029082E0AtanDown ^ 2) 4 2 = q11EdgeS003G029082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G029082E0AtanDown = N3.frac (-79516001839) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79516001839 : Int) * (-79516001839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6322794548459851381921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E0AtanDown ^ 2) = (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) := pow_two q11EdgeS003G029082E0AtanDown
  have hBridge8 : (q11EdgeS003G029082E0AtanDown ^ 2) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082E0AtanDown ^ 2)) = N3.frac (-6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082E0AtanH4 = N3.frac (13241278864824782259330647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2d281575008d34b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6322794548459851381921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6322794548459851381921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH5) = N3.frac (-6322794548459851381921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6322794548459851381921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13241278864824782259330647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH5)) = N3.frac (13241278864824782259330647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13241278864824782259330647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13241278864824782259330647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH5)) = q11EdgeS003G029082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082E0AtanDown ^ 2) 4 1 q11EdgeS003G029082E0AtanH5 q11EdgeS003G029082E0AtanH4 q11EdgeS003G029082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_75ac6ce6f77f7d16 : q11EdgeS003G029082E0AtanH3 = N3.frac (144102608895011333423761980836089263195601402524415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E0AtanH3_exact : hsum (-q11EdgeS003G029082E0AtanDown ^ 2) 3 3 = q11EdgeS003G029082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G029082E0AtanDown = N3.frac (-79516001839) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79516001839 : Int) * (-79516001839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6322794548459851381921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E0AtanDown ^ 2) = (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) := pow_two q11EdgeS003G029082E0AtanDown
  have hBridge8 : (q11EdgeS003G029082E0AtanDown ^ 2) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082E0AtanDown ^ 2)) = N3.frac (-6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082E0AtanH3 = N3.frac (144102608895011333423761980836089263195601402524415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75ac6ce6f77f7d16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082E0AtanH4 = N3.frac (13241278864824782259330647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2d281575008d34b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6322794548459851381921 : Int) * (13241278864824782259330647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-83721885821150782628973943260393678619417032887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH4) = N3.frac (-83721885821150782628973943260393678619417032887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-83721885821150782628973943260393678619417032887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144102608895011333423761980836089263195601402524415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH4)) = N3.frac (144102608895011333423761980836089263195601402524415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144102608895011333423761980836089263195601402524415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144102608895011333423761980836089263195601402524415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH4)) = q11EdgeS003G029082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082E0AtanDown ^ 2) 3 2 q11EdgeS003G029082E0AtanH4 q11EdgeS003G029082E0AtanH3 q11EdgeS003G029082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1300282e7260e0c5 : q11EdgeS003G029082E0AtanH2 = N3.frac (1219869359941719241665181344142052633877643632674142275036428307417324998693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E0AtanH2_exact : hsum (-q11EdgeS003G029082E0AtanDown ^ 2) 2 4 = q11EdgeS003G029082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G029082E0AtanDown = N3.frac (-79516001839) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79516001839 : Int) * (-79516001839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6322794548459851381921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E0AtanDown ^ 2) = (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) := pow_two q11EdgeS003G029082E0AtanDown
  have hBridge8 : (q11EdgeS003G029082E0AtanDown ^ 2) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082E0AtanDown ^ 2)) = N3.frac (-6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082E0AtanH2 = N3.frac (1219869359941719241665181344142052633877643632674142275036428307417324998693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1300282e7260e0c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082E0AtanH3 = N3.frac (144102608895011333423761980836089263195601402524415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75ac6ce6f77f7d16
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6322794548459851381921 : Int) * (144102608895011333423761980836089263195601402524415 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-911131189940219747208764774557979518160541572132332588368958015692101215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH3) = N3.frac (-911131189940219747208764774557979518160541572132332588368958015692101215) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-911131189940219747208764774557979518160541572132332588368958015692101215 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219869359941719241665181344142052633877643632674142275036428307417324998693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH3)) = N3.frac (1219869359941719241665181344142052633877643632674142275036428307417324998693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219869359941719241665181344142052633877643632674142275036428307417324998693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219869359941719241665181344142052633877643632674142275036428307417324998693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH3)) = q11EdgeS003G029082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082E0AtanDown ^ 2) 2 3 q11EdgeS003G029082E0AtanH3 q11EdgeS003G029082E0AtanH2 q11EdgeS003G029082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e2856a418bb62b2e : q11EdgeS003G029082E0AtanH1 = N3.frac (2459352043149778434536370482228359680432820326880356815566344040797273784396377727835651054842916027) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E0AtanH1_exact : hsum (-q11EdgeS003G029082E0AtanDown ^ 2) 1 5 = q11EdgeS003G029082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G029082E0AtanDown = N3.frac (-79516001839) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79516001839 : Int) * (-79516001839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6322794548459851381921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E0AtanDown ^ 2) = (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) := pow_two q11EdgeS003G029082E0AtanDown
  have hBridge8 : (q11EdgeS003G029082E0AtanDown ^ 2) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082E0AtanDown ^ 2)) = N3.frac (-6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082E0AtanH1 = N3.frac (2459352043149778434536370482228359680432820326880356815566344040797273784396377727835651054842916027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2856a418bb62b2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082E0AtanH2 = N3.frac (1219869359941719241665181344142052633877643632674142275036428307417324998693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1300282e7260e0c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6322794548459851381921 : Int) * (1219869359941719241665181344142052633877643632674142275036428307417324998693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7712983338872710629879588397473011933303396441577133722489016237389998880262107440870155568829253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH2) = N3.frac (-7712983338872710629879588397473011933303396441577133722489016237389998880262107440870155568829253) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7712983338872710629879588397473011933303396441577133722489016237389998880262107440870155568829253 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459352043149778434536370482228359680432820326880356815566344040797273784396377727835651054842916027 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH2)) = N3.frac (2459352043149778434536370482228359680432820326880356815566344040797273784396377727835651054842916027) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459352043149778434536370482228359680432820326880356815566344040797273784396377727835651054842916027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459352043149778434536370482228359680432820326880356815566344040797273784396377727835651054842916027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH2)) = q11EdgeS003G029082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082E0AtanDown ^ 2) 1 4 q11EdgeS003G029082E0AtanH2 q11EdgeS003G029082E0AtanH1 q11EdgeS003G029082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9d7c87867415d9f8 : q11EdgeS003G029082E0AtanH0 = N3.frac (8931945849879967246888792732362988027074818569139652703665757717755430963799691645270849207081114417307526813794976755599973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E0AtanH0_exact : hsum (-q11EdgeS003G029082E0AtanDown ^ 2) 0 6 = q11EdgeS003G029082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G029082E0AtanDown = N3.frac (-79516001839) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-79516001839 : Int) * (-79516001839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6322794548459851381921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082E0AtanDown ^ 2) = (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) := pow_two q11EdgeS003G029082E0AtanDown
  have hBridge8 : (q11EdgeS003G029082E0AtanDown ^ 2) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082E0AtanDown ^ 2)) = N3.frac (-6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082E0AtanH0 = N3.frac (8931945849879967246888792732362988027074818569139652703665757717755430963799691645270849207081114417307526813794976755599973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d7c87867415d9f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082E0AtanH1 = N3.frac (2459352043149778434536370482228359680432820326880356815566344040797273784396377727835651054842916027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2856a418bb62b2e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6322794548459851381921 : Int) * (2459352043149778434536370482228359680432820326880356815566344040797273784396377727835651054842916027 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-15549977691171016268967198627448117477612003013606768292476952657913046488663094120871942034563168617877677090593308947867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH1) = N3.frac (-15549977691171016268967198627448117477612003013606768292476952657913046488663094120871942034563168617877677090593308947867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-15549977691171016268967198627448117477612003013606768292476952657913046488663094120871942034563168617877677090593308947867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8931945849879967246888792732362988027074818569139652703665757717755430963799691645270849207081114417307526813794976755599973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH1)) = N3.frac (8931945849879967246888792732362988027074818569139652703665757717755430963799691645270849207081114417307526813794976755599973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8931945849879967246888792732362988027074818569139652703665757717755430963799691645270849207081114417307526813794976755599973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8931945849879967246888792732362988027074818569139652703665757717755430963799691645270849207081114417307526813794976755599973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082E0AtanDown ^ 2)) * q11EdgeS003G029082E0AtanH1)) = q11EdgeS003G029082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082E0AtanDown ^ 2) 0 5 q11EdgeS003G029082E0AtanH1 q11EdgeS003G029082E0AtanH0 q11EdgeS003G029082E0AtanH1_exact hBridge33
theorem q11EdgeS003G029082E0AtanP0_exact : (q11EdgeS003G029082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G029082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0f06ccf6fba1ee05 : q11EdgeS003G029082E0AtanP1 = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E0AtanP1_exact : (q11EdgeS003G029082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G029082E0AtanP1 = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f06ccf6fba1ee05
  have hBridge2 : q11EdgeS003G029082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082E0AtanDown = N3.frac (-79516001839) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79516001839 : Int) * (-79516001839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6322794548459851381921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E0AtanDown ^ 2) = (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) := pow_two q11EdgeS003G029082E0AtanDown
  have hBridge10 : (q11EdgeS003G029082E0AtanDown ^ 2) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6322794548459851381921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6322794548459851381921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082E0AtanP0 * (q11EdgeS003G029082E0AtanDown ^ 2)) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6322794548459851381921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6322794548459851381921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082E0AtanP0 * (q11EdgeS003G029082E0AtanDown ^ 2)) = q11EdgeS003G029082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E0AtanDown ^ 2) 0 q11EdgeS003G029082E0AtanP0 q11EdgeS003G029082E0AtanP1 q11EdgeS003G029082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3a51365716881ab4 : q11EdgeS003G029082E0AtanP2 = N3.frac (39977730902033615925212192426870653405650241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E0AtanP2_exact : (q11EdgeS003G029082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G029082E0AtanP2 = N3.frac (39977730902033615925212192426870653405650241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a51365716881ab4
  have hBridge2 : q11EdgeS003G029082E0AtanP1 = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f06ccf6fba1ee05
  have hBridge3 : q11EdgeS003G029082E0AtanDown = N3.frac (-79516001839) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79516001839 : Int) * (-79516001839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6322794548459851381921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E0AtanDown ^ 2) = (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) := pow_two q11EdgeS003G029082E0AtanDown
  have hBridge10 : (q11EdgeS003G029082E0AtanDown ^ 2) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6322794548459851381921 : Int) * (6322794548459851381921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (39977730902033615925212192426870653405650241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082E0AtanP1 * (q11EdgeS003G029082E0AtanDown ^ 2)) = N3.frac (39977730902033615925212192426870653405650241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39977730902033615925212192426870653405650241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (39977730902033615925212192426870653405650241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082E0AtanP1 * (q11EdgeS003G029082E0AtanDown ^ 2)) = q11EdgeS003G029082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E0AtanDown ^ 2) 1 q11EdgeS003G029082E0AtanP1 q11EdgeS003G029082E0AtanP2 q11EdgeS003G029082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_11fd9c5a83ba1755 : q11EdgeS003G029082E0AtanP3 = N3.frac (252770979007173083686023650172150035727097616891794556313436692961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E0AtanP3_exact : (q11EdgeS003G029082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G029082E0AtanP3 = N3.frac (252770979007173083686023650172150035727097616891794556313436692961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_11fd9c5a83ba1755
  have hBridge2 : q11EdgeS003G029082E0AtanP2 = N3.frac (39977730902033615925212192426870653405650241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a51365716881ab4
  have hBridge3 : q11EdgeS003G029082E0AtanDown = N3.frac (-79516001839) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79516001839 : Int) * (-79516001839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6322794548459851381921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E0AtanDown ^ 2) = (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) := pow_two q11EdgeS003G029082E0AtanDown
  have hBridge10 : (q11EdgeS003G029082E0AtanDown ^ 2) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39977730902033615925212192426870653405650241 : Int) * (6322794548459851381921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (252770979007173083686023650172150035727097616891794556313436692961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082E0AtanP2 * (q11EdgeS003G029082E0AtanDown ^ 2)) = N3.frac (252770979007173083686023650172150035727097616891794556313436692961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (252770979007173083686023650172150035727097616891794556313436692961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (252770979007173083686023650172150035727097616891794556313436692961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082E0AtanP2 * (q11EdgeS003G029082E0AtanDown ^ 2)) = q11EdgeS003G029082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E0AtanDown ^ 2) 2 q11EdgeS003G029082E0AtanP2 q11EdgeS003G029082E0AtanP3 q11EdgeS003G029082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_759fac2cece2a32f : q11EdgeS003G029082E0AtanP4 = N3.frac (1598218968075413510428310702212182463338449891424086687748834060843319695106864023358081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E0AtanP4_exact : (q11EdgeS003G029082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G029082E0AtanP4 = N3.frac (1598218968075413510428310702212182463338449891424086687748834060843319695106864023358081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_759fac2cece2a32f
  have hBridge2 : q11EdgeS003G029082E0AtanP3 = N3.frac (252770979007173083686023650172150035727097616891794556313436692961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_11fd9c5a83ba1755
  have hBridge3 : q11EdgeS003G029082E0AtanDown = N3.frac (-79516001839) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79516001839 : Int) * (-79516001839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6322794548459851381921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E0AtanDown ^ 2) = (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) := pow_two q11EdgeS003G029082E0AtanDown
  have hBridge10 : (q11EdgeS003G029082E0AtanDown ^ 2) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (252770979007173083686023650172150035727097616891794556313436692961 : Int) * (6322794548459851381921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1598218968075413510428310702212182463338449891424086687748834060843319695106864023358081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082E0AtanP3 * (q11EdgeS003G029082E0AtanDown ^ 2)) = N3.frac (1598218968075413510428310702212182463338449891424086687748834060843319695106864023358081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1598218968075413510428310702212182463338449891424086687748834060843319695106864023358081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1598218968075413510428310702212182463338449891424086687748834060843319695106864023358081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082E0AtanP3 * (q11EdgeS003G029082E0AtanDown ^ 2)) = q11EdgeS003G029082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E0AtanDown ^ 2) 3 q11EdgeS003G029082E0AtanP3 q11EdgeS003G029082E0AtanP4 q11EdgeS003G029082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1bd86c1acf240b26 : q11EdgeS003G029082E0AtanP5 = N3.frac (10105210178592353797663497537311211239391386869794995366883085063283443013878016880721907001456239570872653601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E0AtanP5_exact : (q11EdgeS003G029082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G029082E0AtanP5 = N3.frac (10105210178592353797663497537311211239391386869794995366883085063283443013878016880721907001456239570872653601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1bd86c1acf240b26
  have hBridge2 : q11EdgeS003G029082E0AtanP4 = N3.frac (1598218968075413510428310702212182463338449891424086687748834060843319695106864023358081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_759fac2cece2a32f
  have hBridge3 : q11EdgeS003G029082E0AtanDown = N3.frac (-79516001839) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79516001839 : Int) * (-79516001839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6322794548459851381921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E0AtanDown ^ 2) = (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) := pow_two q11EdgeS003G029082E0AtanDown
  have hBridge10 : (q11EdgeS003G029082E0AtanDown ^ 2) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1598218968075413510428310702212182463338449891424086687748834060843319695106864023358081 : Int) * (6322794548459851381921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10105210178592353797663497537311211239391386869794995366883085063283443013878016880721907001456239570872653601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082E0AtanP4 * (q11EdgeS003G029082E0AtanDown ^ 2)) = N3.frac (10105210178592353797663497537311211239391386869794995366883085063283443013878016880721907001456239570872653601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10105210178592353797663497537311211239391386869794995366883085063283443013878016880721907001456239570872653601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10105210178592353797663497537311211239391386869794995366883085063283443013878016880721907001456239570872653601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082E0AtanP4 * (q11EdgeS003G029082E0AtanDown ^ 2)) = q11EdgeS003G029082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E0AtanDown ^ 2) 4 q11EdgeS003G029082E0AtanP4 q11EdgeS003G029082E0AtanP5 q11EdgeS003G029082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_02f15e3181736917 : q11EdgeS003G029082E0AtanP6 = N3.frac (63893167828244735771581706471902464767170924485579058986473593104979767531607298478131099136893474378013570916769201126328186947521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E0AtanP6_exact : (q11EdgeS003G029082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G029082E0AtanP6 = N3.frac (63893167828244735771581706471902464767170924485579058986473593104979767531607298478131099136893474378013570916769201126328186947521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_02f15e3181736917
  have hBridge2 : q11EdgeS003G029082E0AtanP5 = N3.frac (10105210178592353797663497537311211239391386869794995366883085063283443013878016880721907001456239570872653601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1bd86c1acf240b26
  have hBridge3 : q11EdgeS003G029082E0AtanDown = N3.frac (-79516001839) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-79516001839 : Int) * (-79516001839 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6322794548459851381921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082E0AtanDown ^ 2) = (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanDown) := pow_two q11EdgeS003G029082E0AtanDown
  have hBridge10 : (q11EdgeS003G029082E0AtanDown ^ 2) = N3.frac (6322794548459851381921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10105210178592353797663497537311211239391386869794995366883085063283443013878016880721907001456239570872653601 : Int) * (6322794548459851381921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (63893167828244735771581706471902464767170924485579058986473593104979767531607298478131099136893474378013570916769201126328186947521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082E0AtanP5 * (q11EdgeS003G029082E0AtanDown ^ 2)) = N3.frac (63893167828244735771581706471902464767170924485579058986473593104979767531607298478131099136893474378013570916769201126328186947521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63893167828244735771581706471902464767170924485579058986473593104979767531607298478131099136893474378013570916769201126328186947521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (63893167828244735771581706471902464767170924485579058986473593104979767531607298478131099136893474378013570916769201126328186947521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082E0AtanP5 * (q11EdgeS003G029082E0AtanDown ^ 2)) = q11EdgeS003G029082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082E0AtanDown ^ 2) 5 q11EdgeS003G029082E0AtanP5 q11EdgeS003G029082E0AtanP6 q11EdgeS003G029082E0AtanP5_exact hBridge19
def q11EdgeS003G029082E0AtanSeries : QI := ⟨((-11162041220510191883759034331158019828639311507431114972687185343864741452478052767442053137419136962429347161806296751419445996392283699451103282252672190087271 : Rat) / (45045 * 2 ^ 520)), ((-11162041220369537512242344286504198698164091924405358902228989835516628123348449056140135144587253432658797017437550119967532974561339236652846209694717185654681 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G029082E0AtanShifted : QI := ⟨((2547712243345655809017233946775197131999852413636624725556956292991051206130388120753878444849087480091894245830724913169843428944611573494818497738154010522118448419965784649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2547712243359069655207296932696523239510092902120089674967404102348033296250300966157638476122741554440192399076874152889316822783262631505734180769942096521905530815936441783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G029082E0AtanPositive : QI := ⟨((20613660735101427274765671695168875217419339911811836882920378224324583857934400686450967471577145797046484426920978941520912392676469463901369591208672847621579388916209570377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20613660735114841121029459621056542180196952465242101434236625354163570874775450961692672676280324154057141030821538357619816631858383493611590369901015637386410063074811948471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G029082E0AtanValue : QI := ⟨((192141218423 : Rat) / 137438953472), ((768564873693 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0e8114675c1560df : q11EdgeS003G029082E0AtanSeries.lo = N3.frac (-11162041220510191883759034331158019828639311507431114972687185343864741452478052767442053137419136962429347161806296751419445996392283699451103282252672190087271) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77aef48bd990033e : q11EdgeS003G029082E0AtanSeries.hi = N3.frac (-11162041220369537512242344286504198698164091924405358902228989835516628123348449056140135144587253432658797017437550119967532974561339236652846209694717185654681) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E0AtanSeries_exact : atser q11EdgeS003G029082E0AtanRatio = q11EdgeS003G029082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082E0AtanRatio q11EdgeS003G029082E0AtanDown q11EdgeS003G029082E0AtanUp q11EdgeS003G029082E0AtanH0 q11EdgeS003G029082E0AtanP6 q11EdgeS003G029082E0AtanSeries
    q11EdgeS003G029082E0AtanDown_exact q11EdgeS003G029082E0AtanUp_exact q11EdgeS003G029082E0AtanH0_exact q11EdgeS003G029082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082E0AtanDown = N3.frac (-79516001839) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082E0AtanUp = N3.frac (-39758000919) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G029082E0AtanH0 = N3.frac (8931945849879967246888792732362988027074818569139652703665757717755430963799691645270849207081114417307526813794976755599973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d7c87867415d9f8
  have hBridge7 : q11EdgeS003G029082E0AtanP6 = N3.frac (63893167828244735771581706471902464767170924485579058986473593104979767531607298478131099136893474378013570916769201126328186947521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_02f15e3181736917
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-79516001839 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79516001838 rfl
  have hBridge11 : q11EdgeS003G029082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-79516001839 : Int) * (8931945849879967246888792732362988027074818569139652703665757717755430963799691645270849207081114417307526813794976755599973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-710232622624903893532869009935065190776416255134299973032507712726369291469733823292989781203353585828794715554263182267249706616350347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanH0) = N3.frac (-710232622624903893532869009935065190776416255134299973032507712726369291469733823292989781203353585828794715554263182267249706616350347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G029082E0AtanDown) = N3.frac (79516001839) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-79516001839) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (79516001839 : Int) * (63893167828244735771581706471902464767170924485579058986473593104979767531607298478131099136893474378013570916769201126328186947521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5080529250530244045755160055758554590254995938222634583348323705460508915101078436412894380252312821389226486184776712699672984636615632491119 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G029082E0AtanDown) * q11EdgeS003G029082E0AtanP6) = N3.frac (5080529250530244045755160055758554590254995938222634583348323705460508915101078436412894380252312821389226486184776712699672984636615632491119) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5080529250530244045755160055758554590254995938222634583348323705460508915101078436412894380252312821389226486184776712699672984636615632491119 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5080529250530244045755160055758554590254995938222634583348323705460508915101078436412894380252312821389226486184776712699672984636615632491119 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G029082E0AtanDown) * q11EdgeS003G029082E0AtanP6) / (13 : Rat)) = N3.frac (5080529250530244045755160055758554590254995938222634583348323705460508915101078436412894380252312821389226486184776712699672984636615632491119) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-710232622624903893532869009935065190776416255134299973032507712726369291469733823292989781203353585828794715554263182267249706616350347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5080529250530244045755160055758554590254995938222634583348323705460508915101078436412894380252312821389226486184776712699672984636615632491119 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11162041220510191883759034331158019828639311507431114972687185343864741452478052767442053137419136962429347161806296751419445996392283699451103282252672190087271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanH0) - (((-q11EdgeS003G029082E0AtanDown) * q11EdgeS003G029082E0AtanP6) / (13 : Rat))) = N3.frac (-11162041220510191883759034331158019828639311507431114972687185343864741452478052767442053137419136962429347161806296751419445996392283699451103282252672190087271) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-710232622624903893532869009935065190776416255134299973032507712726369291469733823292989781203353585828794715554263182267249706616350347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5080529250530244045755160055758554590254995938222634583348323705460508915101078436412894380252312821389226486184776712699672984636615632491119 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11162041220510156675691328156566782745380125100647804505565333461007078848594773926115271486945572621071292013278444524079896735889664690717319750506339026632601 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanH0) + (((-q11EdgeS003G029082E0AtanDown) * q11EdgeS003G029082E0AtanP6) / (13 : Rat))) = N3.frac (-11162041220510156675691328156566782745380125100647804505565333461007078848594773926115271486945572621071292013278444524079896735889664690717319750506339026632601) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-39758000919 : Int) * 1099511627776 - (-79516001839 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G029082E0AtanUp - q11EdgeS003G029082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-11162041220510156675691328156566782745380125100647804505565333461007078848594773926115271486945572621071292013278444524079896735889664690717319750506339026632601 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11162041220369537512242344286504198698164091924405358902228989835516628123348449056140135144587253432658797017437550119967532974561339236652846209694717185654681 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanH0) + (((-q11EdgeS003G029082E0AtanDown) * q11EdgeS003G029082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G029082E0AtanUp - q11EdgeS003G029082E0AtanDown)) = N3.frac (-11162041220369537512242344286504198698164091924405358902228989835516628123348449056140135144587253432658797017437550119967532974561339236652846209694717185654681) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G029082E0AtanSeries.lo = N3.frac (-11162041220510191883759034331158019828639311507431114972687185343864741452478052767442053137419136962429347161806296751419445996392283699451103282252672190087271) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e8114675c1560df
  have hBridge53 : q11EdgeS003G029082E0AtanSeries.hi = N3.frac (-11162041220369537512242344286504198698164091924405358902228989835516628123348449056140135144587253432658797017437550119967532974561339236652846209694717185654681) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77aef48bd990033e
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-11162041220510191883759034331158019828639311507431114972687185343864741452478052767442053137419136962429347161806296751419445996392283699451103282252672190087271 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11162041220510191883759034331158019828639311507431114972687185343864741452478052767442053137419136962429347161806296751419445996392283699451103282252672190087271 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanH0) - (((-q11EdgeS003G029082E0AtanDown) * q11EdgeS003G029082E0AtanP6) / (13 : Rat))) = q11EdgeS003G029082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-11162041220369537512242344286504198698164091924405358902228989835516628123348449056140135144587253432658797017437550119967532974561339236652846209694717185654681 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11162041220369537512242344286504198698164091924405358902228989835516628123348449056140135144587253432658797017437550119967532974561339236652846209694717185654681 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G029082E0AtanDown * q11EdgeS003G029082E0AtanH0) + (((-q11EdgeS003G029082E0AtanDown) * q11EdgeS003G029082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G029082E0AtanUp - q11EdgeS003G029082E0AtanDown)) = q11EdgeS003G029082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_09ce6529a2b510fd : q11EdgeS003G029082E0AtanShifted.lo = N3.frac (2547712243345655809017233946775197131999852413636624725556956292991051206130388120753878444849087480091894245830724913169843428944611573494818497738154010522118448419965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28da4884f5d6dc57 : q11EdgeS003G029082E0AtanShifted.hi = N3.frac (2547712243359069655207296932696523239510092902120089674967404102348033296250300966157638476122741554440192399076874152889316822783262631505734180769942096521905530815936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E0AtanShifted_exact : atanS q11EdgeS003G029082E0AtanReduced = q11EdgeS003G029082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082E0AtanReduced q11EdgeS003G029082E0AtanRatio q11EdgeS003G029082E0AtanIndex q11EdgeS003G029082E0AtanSeries q11EdgeS003G029082E0AtanShifted
    q11EdgeS003G029082E0AtanIndex_exact q11EdgeS003G029082E0AtanRatio_exact q11EdgeS003G029082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G029082E0AtanSeries.lo = N3.frac (-11162041220510191883759034331158019828639311507431114972687185343864741452478052767442053137419136962429347161806296751419445996392283699451103282252672190087271) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e8114675c1560df
  have hBridge9 : q11EdgeS003G029082E0AtanSeries.hi = N3.frac (-11162041220369537512242344286504198698164091924405358902228989835516628123348449056140135144587253432658797017437550119967532974561339236652846209694717185654681) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77aef48bd990033e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11162041220510191883759034331158019828639311507431114972687185343864741452478052767442053137419136962429347161806296751419445996392283699451103282252672190087271 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2547712243345655809017233946775197131999852413636624725556956292991051206130388120753878444849087480091894245830724913169843428944611573494818497738154010522118448419965784649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G029082E0AtanSeries.lo) = N3.frac (2547712243345655809017233946775197131999852413636624725556956292991051206130388120753878444849087480091894245830724913169843428944611573494818497738154010522118448419965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11162041220369537512242344286504198698164091924405358902228989835516628123348449056140135144587253432658797017437550119967532974561339236652846209694717185654681 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2547712243359069655207296932696523239510092902120089674967404102348033296250300966157638476122741554440192399076874152889316822783262631505734180769942096521905530815936441783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G029082E0AtanSeries.hi) = N3.frac (2547712243359069655207296932696523239510092902120089674967404102348033296250300966157638476122741554440192399076874152889316822783262631505734180769942096521905530815936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G029082E0AtanShifted.lo = N3.frac (2547712243345655809017233946775197131999852413636624725556956292991051206130388120753878444849087480091894245830724913169843428944611573494818497738154010522118448419965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09ce6529a2b510fd
  have hBridge21 : q11EdgeS003G029082E0AtanShifted.hi = N3.frac (2547712243359069655207296932696523239510092902120089674967404102348033296250300966157638476122741554440192399076874152889316822783262631505734180769942096521905530815936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28da4884f5d6dc57
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2547712243345655809017233946775197131999852413636624725556956292991051206130388120753878444849087480091894245830724913169843428944611573494818497738154010522118448419965784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2547712243345655809017233946775197131999852413636624725556956292991051206130388120753878444849087480091894245830724913169843428944611573494818497738154010522118448419965784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G029082E0AtanSeries.lo) = q11EdgeS003G029082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2547712243359069655207296932696523239510092902120089674967404102348033296250300966157638476122741554440192399076874152889316822783262631505734180769942096521905530815936441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2547712243359069655207296932696523239510092902120089674967404102348033296250300966157638476122741554440192399076874152889316822783262631505734180769942096521905530815936441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G029082E0AtanSeries.hi) = q11EdgeS003G029082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G029082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_510780de5937c987 : q11EdgeS003G029082E0AtanPositive.lo = N3.frac (20613660735101427274765671695168875217419339911811836882920378224324583857934400686450967471577145797046484426920978941520912392676469463901369591208672847621579388916209570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1550c091e8b9254e : q11EdgeS003G029082E0AtanPositive.hi = N3.frac (20613660735114841121029459621056542180196952465242101434236625354163570874775450961692672676280324154057141030821538357619816631858383493611590369901015637386410063074811948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082E0AtanPositive_exact : atanP q11EdgeS003G029082E0AtanMagnitude = q11EdgeS003G029082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082E0AtanMagnitude q11EdgeS003G029082E0AtanReduced q11EdgeS003G029082E0AtanShifted q11EdgeS003G029082E0AtanPositive
    q11EdgeS003G029082E0AtanReduced_exact q11EdgeS003G029082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082E0AtanMagnitude = N3.frac (12006846218127365132929) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (1 : Int) * 2095497579050000000000 < (12006846218127365132929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9911348639077365132928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G029082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G029082E0AtanShifted.lo = N3.frac (2547712243345655809017233946775197131999852413636624725556956292991051206130388120753878444849087480091894245830724913169843428944611573494818497738154010522118448419965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09ce6529a2b510fd
  have hBridge24 : q11EdgeS003G029082E0AtanShifted.hi = N3.frac (2547712243359069655207296932696523239510092902120089674967404102348033296250300966157638476122741554440192399076874152889316822783262631505734180769942096521905530815936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28da4884f5d6dc57
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2547712243359069655207296932696523239510092902120089674967404102348033296250300966157638476122741554440192399076874152889316822783262631505734180769942096521905530815936441783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20613660735101427274765671695168875217419339911811836882920378224324583857934400686450967471577145797046484426920978941520912392676469463901369591208672847621579388916209570377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082E0AtanShifted.hi) = N3.frac (20613660735101427274765671695168875217419339911811836882920378224324583857934400686450967471577145797046484426920978941520912392676469463901369591208672847621579388916209570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2547712243345655809017233946775197131999852413636624725556956292991051206130388120753878444849087480091894245830724913169843428944611573494818497738154010522118448419965784649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20613660735114841121029459621056542180196952465242101434236625354163570874775450961692672676280324154057141030821538357619816631858383493611590369901015637386410063074811948471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082E0AtanShifted.lo) = N3.frac (20613660735114841121029459621056542180196952465242101434236625354163570874775450961692672676280324154057141030821538357619816631858383493611590369901015637386410063074811948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G029082E0AtanPositive.lo = N3.frac (20613660735101427274765671695168875217419339911811836882920378224324583857934400686450967471577145797046484426920978941520912392676469463901369591208672847621579388916209570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_510780de5937c987
  have hBridge46 : q11EdgeS003G029082E0AtanPositive.hi = N3.frac (20613660735114841121029459621056542180196952465242101434236625354163570874775450961692672676280324154057141030821538357619816631858383493611590369901015637386410063074811948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1550c091e8b9254e
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20613660735101427274765671695168875217419339911811836882920378224324583857934400686450967471577145797046484426920978941520912392676469463901369591208672847621579388916209570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20613660735101427274765671695168875217419339911811836882920378224324583857934400686450967471577145797046484426920978941520912392676469463901369591208672847621579388916209570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082E0AtanShifted.hi) = q11EdgeS003G029082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20613660735114841121029459621056542180196952465242101434236625354163570874775450961692672676280324154057141030821538357619816631858383493611590369901015637386410063074811948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20613660735114841121029459621056542180196952465242101434236625354163570874775450961692672676280324154057141030821538357619816631858383493611590369901015637386410063074811948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082E0AtanShifted.lo) = q11EdgeS003G029082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G029082E0AtanValue_exact : atanI q11EdgeS003G029082E0AtanArgument = q11EdgeS003G029082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082E0AtanArgument q11EdgeS003G029082E0AtanMagnitude q11EdgeS003G029082E0AtanPositive q11EdgeS003G029082E0AtanValue
    q11EdgeS003G029082E0AtanMagnitude_exact q11EdgeS003G029082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082E0AtanArgument = N3.frac (12006846218127365132929) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (0 : Int) * 2095497579050000000000 ≤ (12006846218127365132929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12006846218127365132929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082E0AtanPositive.lo = N3.frac (20613660735101427274765671695168875217419339911811836882920378224324583857934400686450967471577145797046484426920978941520912392676469463901369591208672847621579388916209570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_510780de5937c987
  have hBridge10 : q11EdgeS003G029082E0AtanPositive.hi = N3.frac (20613660735114841121029459621056542180196952465242101434236625354163570874775450961692672676280324154057141030821538357619816631858383493611590369901015637386410063074811948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1550c091e8b9254e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1537129747384 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20613660735101427274765671695168875217419339911811836882920378224324583857934400686450967471577145797046484426920978941520912392676469463901369591208672847621579388916209570377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1170179343661700678636570169149444999059034823297206039169977537920924569743789069585808543973218144643180828279317805914559252070971577211475923060370243272957197164899991552 rfl
  have hInt13 : (20613660735101427274765671695168875217419339911811836882920378224324583857934400686450967471577145797046484426920978941520912392676469463901369591208672847621579388916209570377 : Int) * 1099511627776 < ((1537129747384 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13574808649606470374837842820210475382100829273103779305057508429668110116161067462885881586908817131242988240373276533946459880039969175797242429465973948727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G029082E0AtanPositive.lo) = N3.frac (1537129747384) 1099511627776 := root129_rdn_cert (1537129747384 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1537129747386 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20613660735114841121029459621056542180196952465242101434236625354163570874775450961692672676280324154057141030821538357619816631858383493611590369901015637386410063074811948471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1173871290628007901565709146380305531061120046933385779695127244165403472299054002237044650731486802025166191537023298906673505936504788558835051839952832413317128443444330495 rfl
  have hInt17 : (20613660735114841121029459621056542180196952465242101434236625354163570874775450961692672676280324154057141030821538357619816631858383493611590369901015637386410063074811948471 : Int) * 1099511627776 ≤ (1537129747386 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13571116702640163151908703842979614850098744049467599564532358723423631213605802530234645480150548473861002877115571040954345626174435964449883300686391359586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G029082E0AtanPositive.hi) = N3.frac (1537129747386) 1099511627776 := root129_rup_cert (1537129747386 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082E0AtanValue.lo = N3.frac (192141218423) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G029082E0AtanValue.hi = N3.frac (768564873693) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1537129747384 : Int) * 137438953472 = (192141218423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082E0AtanPositive.lo) = q11EdgeS003G029082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1537129747386 : Int) * 549755813888 = (768564873693 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082E0AtanPositive.hi) = q11EdgeS003G029082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082E0 : EV := ⟨⟨((260801935191 : Rat) / 1099511627776), ((260801936267 : Rat) / 1099511627776)⟩, ⟨((1886973642759 : Rat) / 2199023255552), ((471743410921 : Rat) / 549755813888)⟩, ⟨((192141218423 : Rat) / 137438953472), ((768564873693 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G029082E0AtU_exact : edge q11EdgeS003G029082E0U q11EdgeS003G029082Y = q11EdgeS003G029082E0 := by
  refine q11Edge082_exact q11EdgeS003G029082E0U q11EdgeS003G029082Y q11EdgeS003G029082E0LogArgument q11EdgeS003G029082E0AtanArgument q11EdgeS003G029082E0LogValue q11EdgeS003G029082E0AtanValue q11EdgeS003G029082E0
    q11EdgeS003G029082E0LogArgument_exact q11EdgeS003G029082E0AtanArgument_exact q11EdgeS003G029082E0LogValue_exact q11EdgeS003G029082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082E0U = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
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
  have hInt18 : (0 : Int) * 5167468587700631605000 ≤ (12006846218127365132929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12006846218127365132929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082E0LogValue.lo = N3.frac (1886973642759) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G029082E0LogValue.hi = N3.frac (471743410921) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1886973642759 : Int) * (2199023255552 : Int) = (1886973642759 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E0LogValue.lo) = N3.frac (1886973642759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (471743410921 : Int) * (549755813888 : Int) = (471743410921 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E0LogValue.hi) = N3.frac (471743410921) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082E0AtanValue.lo = N3.frac (192141218423) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G029082E0AtanValue.hi = N3.frac (768564873693) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1886973642759 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-312049612793 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E0LogValue.lo) - (1 : Rat)) = N3.frac (-312049612793) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12006846218127365132929 : Int) * (-312049612793 : Int) * (11363383596688138537993722920960000 : Int) = (-3746731713231740707287823423960697 : Int) * 5167468587700631605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3746731713231740707287823423960697) (11363383596688138537993722920960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1109705429364076029100949504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (192141218423 : Int) * (1109705429364076029100949504 : Int) = (629111653189240248184609375 : Int) * 1033493717540126321 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082E0AtanValue.lo) = N3.frac (629111653189240248184609375) (1109705429364076029100949504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1109705429364076029100949504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3746731713231740707287823423960697 : Int) * 1109705429364076029100949504 + (629111653189240248184609375 : Int) * 11363383596688138537993722920960000) * (11363383596688138537993722920960000 : Int) = (2695371615426079434122576576039303 : Int) * 11363383596688138537993722920960000 * 1109705429364076029100949504 := rfl
  have hBridge57 : ((q11EdgeS003G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082E0AtanValue.lo)) = N3.frac (2695371615426079434122576576039303) (11363383596688138537993722920960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((471743410921 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-78012402967 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E0LogValue.hi) - (1 : Rat)) = N3.frac (-78012402967) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12006846218127365132929 : Int) * (-78012402967 : Int) * (2840845899172034634498430730240000 : Int) = (-936682925531351988880002669000343 : Int) * 5167468587700631605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E0LogValue.hi) - (1 : Rat))) = N3.frac (-936682925531351988880002669000343) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (768564873693 : Int) * (4438821717456304116403798016 : Int) = (2516446612760235207705703125 : Int) * 1033493717540126321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082E0AtanValue.hi) = N3.frac (2516446612760235207705703125) (4438821717456304116403798016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-936682925531351988880002669000343 : Int) * 4438821717456304116403798016 + (2516446612760235207705703125 : Int) * 2840845899172034634498430730240000) * (2840845899172034634498430730240000 : Int) = (673842906635198544051647330999657 : Int) * 2840845899172034634498430730240000 * 4438821717456304116403798016 := rfl
  have hBridge77 : ((q11EdgeS003G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082E0AtanValue.hi)) = N3.frac (673842906635198544051647330999657) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11363383596688138537993722920960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (260801935191 : Int) * 11363383596688138537993722920960000 ≤ (2695371615426079434122576576039303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4422881189722713035161544979120128 rfl
  have hInt80 : (2695371615426079434122576576039303 : Int) * 1099511627776 < ((260801935191 : Int)+1) * 11363383596688138537993722920960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6940502406965425502832177941839871 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082E0AtanValue.lo))) = N3.frac (260801935191) 1099511627776 := root129_rdn_cert (260801935191 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2840845899172034634498430730240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((260801936267 : Int)-1) * 2840845899172034634498430730240000 < (673842906635198544051647330999657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2385903271167662936650414483832831 rfl
  have hInt84 : (673842906635198544051647330999657 : Int) * 1099511627776 ≤ (260801936267 : Int) * 2840845899172034634498430730240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454942628004371697848016246407168 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082E0AtanValue.hi))) = N3.frac (260801936267) 1099511627776 := root129_rup_cert (260801936267 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082E0.g.lo = N3.frac (260801935191) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (260801935191 : Int) * 1099511627776 = (260801935191 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082E0AtanValue.lo))) = q11EdgeS003G029082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082E0.g.hi = N3.frac (260801936267) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (260801936267 : Int) * 1099511627776 = (260801936267 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082E0AtanValue.hi))) = q11EdgeS003G029082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082E0.l.lo = N3.frac (1886973642759) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1886973642759 : Int) * 2199023255552 = (1886973642759 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E0LogValue.lo) = q11EdgeS003G029082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082E0.l.hi = N3.frac (471743410921) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (471743410921 : Int) * 549755813888 = (471743410921 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082E0LogValue.hi) = q11EdgeS003G029082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082E0.a.lo = N3.frac (192141218423) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (192141218423 : Int) * 137438953472 = (192141218423 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G029082E0AtanValue.lo = q11EdgeS003G029082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082E0.a.hi = N3.frac (768564873693) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (768564873693 : Int) * 549755813888 = (768564873693 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G029082E0AtanValue.hi = q11EdgeS003G029082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082E0_exact : edge (q11EdgeS003G029082X) q11EdgeS003G029082Y = q11EdgeS003G029082E0 := by
  rw [q11EdgeS003G029082E0U_exact]
  exact q11EdgeS003G029082E0AtU_exact

end Li2Lean.P0.Q11Data
end
