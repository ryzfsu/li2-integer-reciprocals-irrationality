/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G035.Coordinates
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
def q11EdgeS000G035082P06U : Rat := ((70277342576692221129 : Rat) / 50037086961665605000)
def q11EdgeS000G035082P06LogArgument : Rat := ((4948629266425287197643636146699434034641 : Rat) / 2503710071609286086054795840016025000000)
def q11EdgeS000G035082P06AtanArgument : Rat := ((70277342576692221129 : Rat) / 3118394905000000000)
theorem q11EdgeS000G035082P06U_exact : q11EdgeS000G035082X - pinnedEdge 6 = q11EdgeS000G035082P06U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120314429538357826129 : Int) * 32 - (32 : Int) * 50037086961665605000) * (50037086961665605000 : Int) = (70277342576692221129 : Int) * 50037086961665605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G035082X - pinnedEdge 6) = N3.frac (70277342576692221129) (50037086961665605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G035082P06U = N3.frac (70277342576692221129) (50037086961665605000) := rfl
  have hInt9 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (70277342576692221129 : Int) * 50037086961665605000 = (70277342576692221129 : Int) * 50037086961665605000 := rfl
  have hBridge12 : (q11EdgeS000G035082X - pinnedEdge 6) = q11EdgeS000G035082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G035082P06LogArgument_exact : q11EdgeS000G035082P06U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082P06LogArgument := by
  have hBridge1 : q11EdgeS000G035082P06U = N3.frac (70277342576692221129) (50037086961665605000) := rfl
  have hInt2 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70277342576692221129 : Int) * (70277342576692221129 : Int) * (2503710071609286086054795840016025000000 : Int) = (4938904879641757238618636146699434034641 : Int) * 50037086961665605000 * 50037086961665605000 := rfl
  have hBridge6 : (q11EdgeS000G035082P06U * q11EdgeS000G035082P06U) = N3.frac (4938904879641757238618636146699434034641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P06U ^ 2) = (q11EdgeS000G035082P06U * q11EdgeS000G035082P06U) := pow_two q11EdgeS000G035082P06U
  have hBridge8 : (q11EdgeS000G035082P06U ^ 2) = N3.frac (4938904879641757238618636146699434034641) (2503710071609286086054795840016025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt10 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623678981000000 : Int) * (623678981000000 : Int) * (100148402864371443442191833600641 : Int) = (388975471341198361000000000000 : Int) * 10007417392333121 * 10007417392333121 := rfl
  have hBridge14 : (q11EdgeS000G035082Y * q11EdgeS000G035082Y) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G035082Y ^ 2) = (q11EdgeS000G035082Y * q11EdgeS000G035082Y) := pow_two q11EdgeS000G035082Y
  have hBridge16 : (q11EdgeS000G035082Y ^ 2) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := hBridge15.trans hBridge14
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4938904879641757238618636146699434034641 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 2503710071609286086054795840016025000000) * (2503710071609286086054795840016025000000 : Int) = (4948629266425287197643636146699434034641 : Int) * 2503710071609286086054795840016025000000 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082P06U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (4948629266425287197643636146699434034641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082P06LogArgument = N3.frac (4948629266425287197643636146699434034641) (2503710071609286086054795840016025000000) := rfl
  have hInt23 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4948629266425287197643636146699434034641 : Int) * 2503710071609286086054795840016025000000 = (4948629266425287197643636146699434034641 : Int) * 2503710071609286086054795840016025000000 := rfl
  have hBridge26 : ((q11EdgeS000G035082P06U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082P06AtanArgument_exact : q11EdgeS000G035082P06U / q11EdgeS000G035082Y = q11EdgeS000G035082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G035082P06U = N3.frac (70277342576692221129) (50037086961665605000) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70277342576692221129 : Int) * 10007417392333121 * (3118394905000000000 : Int) = (70277342576692221129 : Int) * 50037086961665605000 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082P06U / q11EdgeS000G035082Y) = N3.frac (70277342576692221129) (3118394905000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082P06AtanArgument = N3.frac (70277342576692221129) (3118394905000000000) := rfl
  have hInt10 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (70277342576692221129 : Int) * 3118394905000000000 = (70277342576692221129 : Int) * 3118394905000000000 := rfl
  have hBridge13 : (q11EdgeS000G035082P06U / q11EdgeS000G035082Y) = q11EdgeS000G035082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082P06LogK : Int := 1
def q11EdgeS000G035082P06LogDown : Rat := ((1086602534711 : Rat) / 1099511627776)
def q11EdgeS000G035082P06LogUp : Rat := ((135825316839 : Rat) / 137438953472)
def q11EdgeS000G035082P06LogY : Rat := ((-12909093065 : Rat) / 2186114162487)
theorem q11EdgeS000G035082P06LogK_exact : logRed q11EdgeS000G035082P06LogArgument = q11EdgeS000G035082P06LogK := by
  have hBridge1 : q11EdgeS000G035082P06LogArgument = N3.frac (4948629266425287197643636146699434034641) (2503710071609286086054795840016025000000) := rfl
  have hInt2 : (2503710071609286086054795840016025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (202405518757309391079400880634819310961 : Int) * 4948629266425287197643636146699434034641 + (-400058251618808843162302532443616648953 : Int) * 2503710071609286086054795840016025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082P06LogArgument.num = (4948629266425287197643636146699434034641 : Int) ∧ q11EdgeS000G035082P06LogArgument.den = (2503710071609286086054795840016025000000 : Nat) := N3.canonical hInt2 (202405518757309391079400880634819310961) (-400058251618808843162302532443616648953) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 4948629266425287197643636146699434034641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4948629266425287197643636146699434034641 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4948629266425287197643636146699434034641 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2503710071609286086054795840016025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2503710071609286086054795840016025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2503710071609286086054795840016025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5007420143218572172109591680032050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4948629266425287197643636146699434034641 : Int) * 1 * (5007420143218572172109591680032050000000 : Int) = (4948629266425287197643636146699434034641 : Int) * 2503710071609286086054795840016025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G035082P06LogArgument / pow2z (1 : Int)) = N3.frac (4948629266425287197643636146699434034641) (5007420143218572172109591680032050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5007420143218572172109591680032050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007420143218572172109591680032049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4948629266425287197643636146699434034641 : Int) * 3 ≤ (4 : Int) * 5007420143218572172109591680032050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5183792773598427095507458280029897896077 rfl
  have hBridge42 : (q11EdgeS000G035082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (5007420143218572172109591680032050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007420143218572172109591680032049999999 rfl
  have hInt45 : (2 : Int) * 5007420143218572172109591680032050000000 ≤ (4948629266425287197643636146699434034641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4831047512838717248711725080034202103923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G035082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G035082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4948629266425287197643636146699434034641 : Int) - (Nat.log2 2503710071609286086054795840016025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G035082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G035082P06LogDown_exact : rdn (q11EdgeS000G035082P06LogArgument / pow2z q11EdgeS000G035082P06LogK) = q11EdgeS000G035082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G035082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P06LogArgument = N3.frac (4948629266425287197643636146699434034641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5007420143218572172109591680032050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4948629266425287197643636146699434034641 : Int) * 1 * (5007420143218572172109591680032050000000 : Int) = (4948629266425287197643636146699434034641 : Int) * 2503710071609286086054795840016025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P06LogArgument / pow2z q11EdgeS000G035082P06LogK) = N3.frac (4948629266425287197643636146699434034641) (5007420143218572172109591680032050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5007420143218572172109591680032050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086602534711 : Int) * 5007420143218572172109591680032050000000 ≤ (4948629266425287197643636146699434034641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3001151464876551626904629528573531788416 rfl
  have hInt18 : (4948629266425287197643636146699434034641 : Int) * 1099511627776 < ((1086602534711 : Int)+1) * 5007420143218572172109591680032050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2006268678342020545204962151458518211583 rfl
  have hBridge19 : (rdn (q11EdgeS000G035082P06LogArgument / pow2z q11EdgeS000G035082P06LogK)) = N3.frac (1086602534711) 1099511627776 := root129_rdn_cert (1086602534711 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P06LogDown = N3.frac (1086602534711) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086602534711 : Int) * 1099511627776 = (1086602534711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G035082P06LogArgument / pow2z q11EdgeS000G035082P06LogK)) = q11EdgeS000G035082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P06LogUp_exact : rup (q11EdgeS000G035082P06LogArgument / pow2z q11EdgeS000G035082P06LogK) = q11EdgeS000G035082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G035082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P06LogArgument = N3.frac (4948629266425287197643636146699434034641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5007420143218572172109591680032050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4948629266425287197643636146699434034641 : Int) * 1 * (5007420143218572172109591680032050000000 : Int) = (4948629266425287197643636146699434034641 : Int) * 2503710071609286086054795840016025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P06LogArgument / pow2z q11EdgeS000G035082P06LogK) = N3.frac (4948629266425287197643636146699434034641) (5007420143218572172109591680032050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5007420143218572172109591680032050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086602534712 : Int)-1) * 5007420143218572172109591680032050000000 < (4948629266425287197643636146699434034641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3001151464876551626904629528573531788415 rfl
  have hInt18 : (4948629266425287197643636146699434034641 : Int) * 1099511627776 ≤ (1086602534712 : Int) * 5007420143218572172109591680032050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2006268678342020545204962151458518211584 rfl
  have hBridge19 : (rup (q11EdgeS000G035082P06LogArgument / pow2z q11EdgeS000G035082P06LogK)) = N3.frac (1086602534712) 1099511627776 := root129_rup_cert (1086602534712 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P06LogUp = N3.frac (135825316839) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086602534712 : Int) * 137438953472 = (135825316839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G035082P06LogArgument / pow2z q11EdgeS000G035082P06LogK)) = q11EdgeS000G035082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P06LogY_exact : logCoordinate q11EdgeS000G035082P06LogDown = q11EdgeS000G035082P06LogY := by
  have hBridge1 : q11EdgeS000G035082P06LogDown = N3.frac (1086602534711) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086602534711 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12909093065 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082P06LogDown - (1 : Rat)) = N3.frac (-12909093065) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086602534711 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186114162487 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082P06LogDown + (1 : Rat)) = N3.frac (2186114162487) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12909093065 : Int) * 1099511627776 * (2186114162487 : Int) = (-12909093065 : Int) * 1099511627776 * (2186114162487 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082P06LogDown - (1 : Rat)) / (q11EdgeS000G035082P06LogDown + (1 : Rat))) = N3.frac (-12909093065) (2186114162487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082P06LogDown = ((q11EdgeS000G035082P06LogDown - (1 : Rat)) / (q11EdgeS000G035082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082P06LogDown = N3.frac (-12909093065) (2186114162487) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082P06LogY = N3.frac (-12909093065) (2186114162487) := rfl
  have hInt23 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12909093065 : Int) * 2186114162487 = (-12909093065 : Int) * 2186114162487 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082P06LogDown = q11EdgeS000G035082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082P06LogH0 : Rat := ((1939049769906575705647492821358164972053347056820098451176549713915789206952711356042446848734407890303612948458252764472052 : Rat) / 1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327)
def q11EdgeS000G035082P06LogH1 : Rat := ((135246509170517909514946733357908793463124506127011257943668824040655321018792806068496687695987301 : Rat) / 405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783)
def q11EdgeS000G035082P06LogH2 : Rat := ((84899156281564257427944291831876331982934546647668910396477905675964864032 : Rat) / 424485208557294744294968307918208363822711991072983502553949837505128507035)
def q11EdgeS000G035082P06LogH3 : Rat := ((2537818858168203850350839170587618220765661076029 : Rat) / 17764250214061528870477304489105529387675860261103)
def q11EdgeS000G035082P06LogH4 : Rat := ((59002857741686261838524 : Rat) / 531010570158470826447241)
def q11EdgeS000G035082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P06LogP1 : Rat := ((166644683760831094225 : Rat) / 4779095131426237438025169)
def q11EdgeS000G035082P06LogP2 : Rat := ((27770450625747402606200465289610828350625 : Rat) / 22839750275221965690613677200278537784154677478561)
def q11EdgeS000G035082P06LogP3 : Rat := ((4627797962423449882092382655966816459856054035289670712640625 : Rat) / 109153339343304362818706136321825007840125940561624329228158529644175901809)
def q11EdgeS000G035082P06LogP4 : Rat := ((771197927957074304970531291010082916148539042783740366742547979185177257937890625 : Rat) / 521654192634501857511517866275455533531260158536043445390088582125274546718650102020021988614630721)
def q11EdgeS000G035082P06LogP5 : Rat := ((128516034821414848550893073612316695884092160299091733526402923870640040315889953949267266307119140625 : Rat) / 2493035012307632436447368867662906853170436822025467681077562014243551163576485486820020111670933615642626752266574438616849)
def q11EdgeS000G035082P06LogP6 : Rat := ((21416513981010634446891847304658813478644327962557719212529954271241197022287135463396909993932324194105477544160400390625 : Rat) / 11914451489794556107716338408990576620079908821043243023584081495129768122300098250474978819191039819466768677397764792291316084942350393438409472481)
theorem q11EdgeS000G035082P06LogH6_exact : hsum (q11EdgeS000G035082P06LogY ^ 2) 6 0 = q11EdgeS000G035082P06LogH6 := by
  have hBridge1 : q11EdgeS000G035082P06LogY = N3.frac (-12909093065) (2186114162487) := rfl
  have hInt2 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12909093065 : Int) * (-12909093065 : Int) * (4779095131426237438025169 : Int) = (166644683760831094225 : Int) * 2186114162487 * 2186114162487 := rfl
  have hBridge6 : (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) = N3.frac (166644683760831094225) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P06LogY ^ 2) = (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) := pow_two q11EdgeS000G035082P06LogY
  have hBridge8 : (q11EdgeS000G035082P06LogY ^ 2) = N3.frac (166644683760831094225) (4779095131426237438025169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082P06LogH5_exact : hsum (q11EdgeS000G035082P06LogY ^ 2) 5 1 = q11EdgeS000G035082P06LogH5 := by
  have hBridge1 : q11EdgeS000G035082P06LogY = N3.frac (-12909093065) (2186114162487) := rfl
  have hInt2 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12909093065 : Int) * (-12909093065 : Int) * (4779095131426237438025169 : Int) = (166644683760831094225 : Int) * 2186114162487 * 2186114162487 := rfl
  have hBridge6 : (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) = N3.frac (166644683760831094225) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P06LogY ^ 2) = (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) := pow_two q11EdgeS000G035082P06LogY
  have hBridge8 : (q11EdgeS000G035082P06LogY ^ 2) = N3.frac (166644683760831094225) (4779095131426237438025169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (166644683760831094225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4779095131426237438025169 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH6)) = q11EdgeS000G035082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P06LogY ^ 2) 5 0 q11EdgeS000G035082P06LogH6 q11EdgeS000G035082P06LogH5 q11EdgeS000G035082P06LogH6_exact hBridge32
theorem q11EdgeS000G035082P06LogH4_exact : hsum (q11EdgeS000G035082P06LogY ^ 2) 4 2 = q11EdgeS000G035082P06LogH4 := by
  have hBridge1 : q11EdgeS000G035082P06LogY = N3.frac (-12909093065) (2186114162487) := rfl
  have hInt2 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12909093065 : Int) * (-12909093065 : Int) * (4779095131426237438025169 : Int) = (166644683760831094225 : Int) * 2186114162487 * 2186114162487 := rfl
  have hBridge6 : (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) = N3.frac (166644683760831094225) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P06LogY ^ 2) = (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) := pow_two q11EdgeS000G035082P06LogY
  have hBridge8 : (q11EdgeS000G035082P06LogY ^ 2) = N3.frac (166644683760831094225) (4779095131426237438025169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P06LogH4 = N3.frac (59002857741686261838524) (531010570158470826447241) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (166644683760831094225 : Int) * (1 : Int) * (4779095131426237438025169 : Int) = (15149516705530099475 : Int) * 4779095131426237438025169 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH5) = N3.frac (15149516705530099475) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (531010570158470826447241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4779095131426237438025169 + (15149516705530099475 : Int) * 9) * (531010570158470826447241 : Int) = (59002857741686261838524 : Int) * 9 * 4779095131426237438025169 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH5)) = N3.frac (59002857741686261838524) (531010570158470826447241) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (531010570158470826447241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (531010570158470826447241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59002857741686261838524 : Int) * 531010570158470826447241 = (59002857741686261838524 : Int) * 531010570158470826447241 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH5)) = q11EdgeS000G035082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P06LogY ^ 2) 4 1 q11EdgeS000G035082P06LogH5 q11EdgeS000G035082P06LogH4 q11EdgeS000G035082P06LogH5_exact hBridge32
theorem q11EdgeS000G035082P06LogH3_exact : hsum (q11EdgeS000G035082P06LogY ^ 2) 3 3 = q11EdgeS000G035082P06LogH3 := by
  have hBridge1 : q11EdgeS000G035082P06LogY = N3.frac (-12909093065) (2186114162487) := rfl
  have hInt2 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12909093065 : Int) * (-12909093065 : Int) * (4779095131426237438025169 : Int) = (166644683760831094225 : Int) * 2186114162487 * 2186114162487 := rfl
  have hBridge6 : (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) = N3.frac (166644683760831094225) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P06LogY ^ 2) = (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) := pow_two q11EdgeS000G035082P06LogY
  have hBridge8 : (q11EdgeS000G035082P06LogY ^ 2) = N3.frac (166644683760831094225) (4779095131426237438025169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P06LogH3 = N3.frac (2537818858168203850350839170587618220765661076029) (17764250214061528870477304489105529387675860261103) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P06LogH4 = N3.frac (59002857741686261838524) (531010570158470826447241) := rfl
  have hInt19 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (531010570158470826447241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2537750030580218410068186355586504198239408608729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (166644683760831094225 : Int) * (59002857741686261838524 : Int) * (2537750030580218410068186355586504198239408608729 : Int) = (9832512569348611807545000159146075178923900 : Int) * 4779095131426237438025169 * 531010570158470826447241 := rfl
  have hBridge23 : ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH4) = N3.frac (9832512569348611807545000159146075178923900) (2537750030580218410068186355586504198239408608729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2537750030580218410068186355586504198239408608729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17764250214061528870477304489105529387675860261103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2537750030580218410068186355586504198239408608729 + (9832512569348611807545000159146075178923900 : Int) * 7) * (17764250214061528870477304489105529387675860261103 : Int) = (2537818858168203850350839170587618220765661076029 : Int) * 7 * 2537750030580218410068186355586504198239408608729 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH4)) = N3.frac (2537818858168203850350839170587618220765661076029) (17764250214061528870477304489105529387675860261103) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17764250214061528870477304489105529387675860261103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17764250214061528870477304489105529387675860261103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2537818858168203850350839170587618220765661076029 : Int) * 17764250214061528870477304489105529387675860261103 = (2537818858168203850350839170587618220765661076029 : Int) * 17764250214061528870477304489105529387675860261103 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH4)) = q11EdgeS000G035082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P06LogY ^ 2) 3 2 q11EdgeS000G035082P06LogH4 q11EdgeS000G035082P06LogH3 q11EdgeS000G035082P06LogH4_exact hBridge32
theorem q11EdgeS000G035082P06LogH2_exact : hsum (q11EdgeS000G035082P06LogY ^ 2) 2 4 = q11EdgeS000G035082P06LogH2 := by
  have hBridge1 : q11EdgeS000G035082P06LogY = N3.frac (-12909093065) (2186114162487) := rfl
  have hInt2 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12909093065 : Int) * (-12909093065 : Int) * (4779095131426237438025169 : Int) = (166644683760831094225 : Int) * 2186114162487 * 2186114162487 := rfl
  have hBridge6 : (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) = N3.frac (166644683760831094225) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P06LogY ^ 2) = (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) := pow_two q11EdgeS000G035082P06LogY
  have hBridge8 : (q11EdgeS000G035082P06LogY ^ 2) = N3.frac (166644683760831094225) (4779095131426237438025169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P06LogH2 = N3.frac (84899156281564257427944291831876331982934546647668910396477905675964864032) (424485208557294744294968307918208363822711991072983502553949837505128507035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P06LogH3 = N3.frac (2537818858168203850350839170587618220765661076029) (17764250214061528870477304489105529387675860261103) := rfl
  have hInt19 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17764250214061528870477304489105529387675860261103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84897041711458948858993661583641672764542398214596700510789967501025701407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (166644683760831094225 : Int) * (2537818858168203850350839170587618220765661076029 : Int) * (84897041711458948858993661583641672764542398214596700510789967501025701407 : Int) = (422914021061713790126049646931843678429686614441977137587634987832525 : Int) * 4779095131426237438025169 * 17764250214061528870477304489105529387675860261103 := rfl
  have hBridge23 : ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH3) = N3.frac (422914021061713790126049646931843678429686614441977137587634987832525) (84897041711458948858993661583641672764542398214596700510789967501025701407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84897041711458948858993661583641672764542398214596700510789967501025701407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (424485208557294744294968307918208363822711991072983502553949837505128507035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84897041711458948858993661583641672764542398214596700510789967501025701407 + (422914021061713790126049646931843678429686614441977137587634987832525 : Int) * 5) * (424485208557294744294968307918208363822711991072983502553949837505128507035 : Int) = (84899156281564257427944291831876331982934546647668910396477905675964864032 : Int) * 5 * 84897041711458948858993661583641672764542398214596700510789967501025701407 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH3)) = N3.frac (84899156281564257427944291831876331982934546647668910396477905675964864032) (424485208557294744294968307918208363822711991072983502553949837505128507035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (424485208557294744294968307918208363822711991072983502553949837505128507035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (424485208557294744294968307918208363822711991072983502553949837505128507035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84899156281564257427944291831876331982934546647668910396477905675964864032 : Int) * 424485208557294744294968307918208363822711991072983502553949837505128507035 = (84899156281564257427944291831876331982934546647668910396477905675964864032 : Int) * 424485208557294744294968307918208363822711991072983502553949837505128507035 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH3)) = q11EdgeS000G035082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P06LogY ^ 2) 2 3 q11EdgeS000G035082P06LogH3 q11EdgeS000G035082P06LogH2 q11EdgeS000G035082P06LogH3_exact hBridge32
theorem q11EdgeS000G035082P06LogH1_exact : hsum (q11EdgeS000G035082P06LogY ^ 2) 1 5 = q11EdgeS000G035082P06LogH1 := by
  have hBridge1 : q11EdgeS000G035082P06LogY = N3.frac (-12909093065) (2186114162487) := rfl
  have hInt2 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12909093065 : Int) * (-12909093065 : Int) * (4779095131426237438025169 : Int) = (166644683760831094225 : Int) * 2186114162487 * 2186114162487 := rfl
  have hBridge6 : (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) = N3.frac (166644683760831094225) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P06LogY ^ 2) = (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) := pow_two q11EdgeS000G035082P06LogY
  have hBridge8 : (q11EdgeS000G035082P06LogY ^ 2) = N3.frac (166644683760831094225) (4779095131426237438025169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P06LogH1 = N3.frac (135246509170517909514946733357908793463124506127011257943668824040655321018792806068496687695987301) (405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P06LogH2 = N3.frac (84899156281564257427944291831876331982934546647668910396477905675964864032) (424485208557294744294968307918208363822711991072983502553949837505128507035) := rfl
  have hInt19 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (424485208557294744294968307918208363822711991072983502553949837505128507035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (166644683760831094225 : Int) * (84899156281564257427944291831876331982934546647668910396477905675964864032 : Int) * (405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783 : Int) = (2829598610020530479138397605506992057057617666660990682895341510068165809446285528023981083040 : Int) * 4779095131426237438025169 * 424485208557294744294968307918208363822711991072983502553949837505128507035 := rfl
  have hBridge23 : ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH2) = N3.frac (2829598610020530479138397605506992057057617666660990682895341510068165809446285528023981083040) (405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783 + (2829598610020530479138397605506992057057617666660990682895341510068165809446285528023981083040 : Int) * 3) * (405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783 : Int) = (135246509170517909514946733357908793463124506127011257943668824040655321018792806068496687695987301 : Int) * 3 * 405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH2)) = N3.frac (135246509170517909514946733357908793463124506127011257943668824040655321018792806068496687695987301) (405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135246509170517909514946733357908793463124506127011257943668824040655321018792806068496687695987301 : Int) * 405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783 = (135246509170517909514946733357908793463124506127011257943668824040655321018792806068496687695987301 : Int) * 405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH2)) = q11EdgeS000G035082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P06LogY ^ 2) 1 4 q11EdgeS000G035082P06LogH2 q11EdgeS000G035082P06LogH1 q11EdgeS000G035082P06LogH2_exact hBridge32
theorem q11EdgeS000G035082P06LogH0_exact : hsum (q11EdgeS000G035082P06LogY ^ 2) 0 6 = q11EdgeS000G035082P06LogH0 := by
  have hBridge1 : q11EdgeS000G035082P06LogY = N3.frac (-12909093065) (2186114162487) := rfl
  have hInt2 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12909093065 : Int) * (-12909093065 : Int) * (4779095131426237438025169 : Int) = (166644683760831094225 : Int) * 2186114162487 * 2186114162487 := rfl
  have hBridge6 : (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) = N3.frac (166644683760831094225) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P06LogY ^ 2) = (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) := pow_two q11EdgeS000G035082P06LogY
  have hBridge8 : (q11EdgeS000G035082P06LogY ^ 2) = N3.frac (166644683760831094225) (4779095131426237438025169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P06LogH0 = N3.frac (1939049769906575705647492821358164972053347056820098451176549713915789206952711356042446848734407890303612948458252764472052) (1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P06LogH1 = N3.frac (135246509170517909514946733357908793463124506127011257943668824040655321018792806068496687695987301) (405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783) := rfl
  have hInt19 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (166644683760831094225 : Int) * (135246509170517909514946733357908793463124506127011257943668824040655321018792806068496687695987301 : Int) * (1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327 : Int) = (22538111750477299539257620348530698562861911401365894001480615249413059889310737986761879237300359347696695361534436725 : Int) * 4779095131426237438025169 * 405731038715723666953402784880909859413202345528033790858957786097435758558950079348905991144712783 := rfl
  have hBridge23 : ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH1) = N3.frac (22538111750477299539257620348530698562861911401365894001480615249413059889310737986761879237300359347696695361534436725) (1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327 + (22538111750477299539257620348530698562861911401365894001480615249413059889310737986761879237300359347696695361534436725 : Int) * 1) * (1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327 : Int) = (1939049769906575705647492821358164972053347056820098451176549713915789206952711356042446848734407890303612948458252764472052 : Int) * 1 * 1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH1)) = N3.frac (1939049769906575705647492821358164972053347056820098451176549713915789206952711356042446848734407890303612948458252764472052) (1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1939049769906575705647492821358164972053347056820098451176549713915789206952711356042446848734407890303612948458252764472052 : Int) * 1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327 = (1939049769906575705647492821358164972053347056820098451176549713915789206952711356042446848734407890303612948458252764472052 : Int) * 1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P06LogY ^ 2) * q11EdgeS000G035082P06LogH1)) = q11EdgeS000G035082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P06LogY ^ 2) 0 5 q11EdgeS000G035082P06LogH1 q11EdgeS000G035082P06LogH0 q11EdgeS000G035082P06LogH1_exact hBridge32
theorem q11EdgeS000G035082P06LogP0_exact : (q11EdgeS000G035082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P06LogP0 := by
  have hBridge1 : q11EdgeS000G035082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082P06LogP1_exact : (q11EdgeS000G035082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P06LogP1 := by
  have hBridge1 : q11EdgeS000G035082P06LogP1 = N3.frac (166644683760831094225) (4779095131426237438025169) := rfl
  have hBridge2 : q11EdgeS000G035082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P06LogY = N3.frac (-12909093065) (2186114162487) := rfl
  have hInt4 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12909093065 : Int) * (-12909093065 : Int) * (4779095131426237438025169 : Int) = (166644683760831094225 : Int) * 2186114162487 * 2186114162487 := rfl
  have hBridge8 : (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) = N3.frac (166644683760831094225) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P06LogY ^ 2) = (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) := pow_two q11EdgeS000G035082P06LogY
  have hBridge10 : (q11EdgeS000G035082P06LogY ^ 2) = N3.frac (166644683760831094225) (4779095131426237438025169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (166644683760831094225 : Int) * (4779095131426237438025169 : Int) = (166644683760831094225 : Int) * 1 * 4779095131426237438025169 := rfl
  have hBridge15 : (q11EdgeS000G035082P06LogP0 * (q11EdgeS000G035082P06LogY ^ 2)) = N3.frac (166644683760831094225) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166644683760831094225 : Int) * 4779095131426237438025169 = (166644683760831094225 : Int) * 4779095131426237438025169 := rfl
  have hBridge19 : (q11EdgeS000G035082P06LogP0 * (q11EdgeS000G035082P06LogY ^ 2)) = q11EdgeS000G035082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P06LogY ^ 2) 0 q11EdgeS000G035082P06LogP0 q11EdgeS000G035082P06LogP1 q11EdgeS000G035082P06LogP0_exact hBridge19
theorem q11EdgeS000G035082P06LogP2_exact : (q11EdgeS000G035082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P06LogP2 := by
  have hBridge1 : q11EdgeS000G035082P06LogP2 = N3.frac (27770450625747402606200465289610828350625) (22839750275221965690613677200278537784154677478561) := rfl
  have hBridge2 : q11EdgeS000G035082P06LogP1 = N3.frac (166644683760831094225) (4779095131426237438025169) := rfl
  have hBridge3 : q11EdgeS000G035082P06LogY = N3.frac (-12909093065) (2186114162487) := rfl
  have hInt4 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12909093065 : Int) * (-12909093065 : Int) * (4779095131426237438025169 : Int) = (166644683760831094225 : Int) * 2186114162487 * 2186114162487 := rfl
  have hBridge8 : (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) = N3.frac (166644683760831094225) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P06LogY ^ 2) = (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) := pow_two q11EdgeS000G035082P06LogY
  have hBridge10 : (q11EdgeS000G035082P06LogY ^ 2) = N3.frac (166644683760831094225) (4779095131426237438025169) := hBridge9.trans hBridge8
  have hInt11 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22839750275221965690613677200278537784154677478561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166644683760831094225 : Int) * (166644683760831094225 : Int) * (22839750275221965690613677200278537784154677478561 : Int) = (27770450625747402606200465289610828350625 : Int) * 4779095131426237438025169 * 4779095131426237438025169 := rfl
  have hBridge15 : (q11EdgeS000G035082P06LogP1 * (q11EdgeS000G035082P06LogY ^ 2)) = N3.frac (27770450625747402606200465289610828350625) (22839750275221965690613677200278537784154677478561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22839750275221965690613677200278537784154677478561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22839750275221965690613677200278537784154677478561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27770450625747402606200465289610828350625 : Int) * 22839750275221965690613677200278537784154677478561 = (27770450625747402606200465289610828350625 : Int) * 22839750275221965690613677200278537784154677478561 := rfl
  have hBridge19 : (q11EdgeS000G035082P06LogP1 * (q11EdgeS000G035082P06LogY ^ 2)) = q11EdgeS000G035082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P06LogY ^ 2) 1 q11EdgeS000G035082P06LogP1 q11EdgeS000G035082P06LogP2 q11EdgeS000G035082P06LogP1_exact hBridge19
theorem q11EdgeS000G035082P06LogP3_exact : (q11EdgeS000G035082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P06LogP3 := by
  have hBridge1 : q11EdgeS000G035082P06LogP3 = N3.frac (4627797962423449882092382655966816459856054035289670712640625) (109153339343304362818706136321825007840125940561624329228158529644175901809) := rfl
  have hBridge2 : q11EdgeS000G035082P06LogP2 = N3.frac (27770450625747402606200465289610828350625) (22839750275221965690613677200278537784154677478561) := rfl
  have hBridge3 : q11EdgeS000G035082P06LogY = N3.frac (-12909093065) (2186114162487) := rfl
  have hInt4 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12909093065 : Int) * (-12909093065 : Int) * (4779095131426237438025169 : Int) = (166644683760831094225 : Int) * 2186114162487 * 2186114162487 := rfl
  have hBridge8 : (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) = N3.frac (166644683760831094225) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P06LogY ^ 2) = (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) := pow_two q11EdgeS000G035082P06LogY
  have hBridge10 : (q11EdgeS000G035082P06LogY ^ 2) = N3.frac (166644683760831094225) (4779095131426237438025169) := hBridge9.trans hBridge8
  have hInt11 : (22839750275221965690613677200278537784154677478561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109153339343304362818706136321825007840125940561624329228158529644175901809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27770450625747402606200465289610828350625 : Int) * (166644683760831094225 : Int) * (109153339343304362818706136321825007840125940561624329228158529644175901809 : Int) = (4627797962423449882092382655966816459856054035289670712640625 : Int) * 22839750275221965690613677200278537784154677478561 * 4779095131426237438025169 := rfl
  have hBridge15 : (q11EdgeS000G035082P06LogP2 * (q11EdgeS000G035082P06LogY ^ 2)) = N3.frac (4627797962423449882092382655966816459856054035289670712640625) (109153339343304362818706136321825007840125940561624329228158529644175901809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109153339343304362818706136321825007840125940561624329228158529644175901809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109153339343304362818706136321825007840125940561624329228158529644175901809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4627797962423449882092382655966816459856054035289670712640625 : Int) * 109153339343304362818706136321825007840125940561624329228158529644175901809 = (4627797962423449882092382655966816459856054035289670712640625 : Int) * 109153339343304362818706136321825007840125940561624329228158529644175901809 := rfl
  have hBridge19 : (q11EdgeS000G035082P06LogP2 * (q11EdgeS000G035082P06LogY ^ 2)) = q11EdgeS000G035082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P06LogY ^ 2) 2 q11EdgeS000G035082P06LogP2 q11EdgeS000G035082P06LogP3 q11EdgeS000G035082P06LogP2_exact hBridge19
theorem q11EdgeS000G035082P06LogP4_exact : (q11EdgeS000G035082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P06LogP4 := by
  have hBridge1 : q11EdgeS000G035082P06LogP4 = N3.frac (771197927957074304970531291010082916148539042783740366742547979185177257937890625) (521654192634501857511517866275455533531260158536043445390088582125274546718650102020021988614630721) := rfl
  have hBridge2 : q11EdgeS000G035082P06LogP3 = N3.frac (4627797962423449882092382655966816459856054035289670712640625) (109153339343304362818706136321825007840125940561624329228158529644175901809) := rfl
  have hBridge3 : q11EdgeS000G035082P06LogY = N3.frac (-12909093065) (2186114162487) := rfl
  have hInt4 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12909093065 : Int) * (-12909093065 : Int) * (4779095131426237438025169 : Int) = (166644683760831094225 : Int) * 2186114162487 * 2186114162487 := rfl
  have hBridge8 : (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) = N3.frac (166644683760831094225) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P06LogY ^ 2) = (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) := pow_two q11EdgeS000G035082P06LogY
  have hBridge10 : (q11EdgeS000G035082P06LogY ^ 2) = N3.frac (166644683760831094225) (4779095131426237438025169) := hBridge9.trans hBridge8
  have hInt11 : (109153339343304362818706136321825007840125940561624329228158529644175901809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (521654192634501857511517866275455533531260158536043445390088582125274546718650102020021988614630721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4627797962423449882092382655966816459856054035289670712640625 : Int) * (166644683760831094225 : Int) * (521654192634501857511517866275455533531260158536043445390088582125274546718650102020021988614630721 : Int) = (771197927957074304970531291010082916148539042783740366742547979185177257937890625 : Int) * 109153339343304362818706136321825007840125940561624329228158529644175901809 * 4779095131426237438025169 := rfl
  have hBridge15 : (q11EdgeS000G035082P06LogP3 * (q11EdgeS000G035082P06LogY ^ 2)) = N3.frac (771197927957074304970531291010082916148539042783740366742547979185177257937890625) (521654192634501857511517866275455533531260158536043445390088582125274546718650102020021988614630721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (521654192634501857511517866275455533531260158536043445390088582125274546718650102020021988614630721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (521654192634501857511517866275455533531260158536043445390088582125274546718650102020021988614630721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (771197927957074304970531291010082916148539042783740366742547979185177257937890625 : Int) * 521654192634501857511517866275455533531260158536043445390088582125274546718650102020021988614630721 = (771197927957074304970531291010082916148539042783740366742547979185177257937890625 : Int) * 521654192634501857511517866275455533531260158536043445390088582125274546718650102020021988614630721 := rfl
  have hBridge19 : (q11EdgeS000G035082P06LogP3 * (q11EdgeS000G035082P06LogY ^ 2)) = q11EdgeS000G035082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P06LogY ^ 2) 3 q11EdgeS000G035082P06LogP3 q11EdgeS000G035082P06LogP4 q11EdgeS000G035082P06LogP3_exact hBridge19
theorem q11EdgeS000G035082P06LogP5_exact : (q11EdgeS000G035082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P06LogP5 := by
  have hBridge1 : q11EdgeS000G035082P06LogP5 = N3.frac (128516034821414848550893073612316695884092160299091733526402923870640040315889953949267266307119140625) (2493035012307632436447368867662906853170436822025467681077562014243551163576485486820020111670933615642626752266574438616849) := rfl
  have hBridge2 : q11EdgeS000G035082P06LogP4 = N3.frac (771197927957074304970531291010082916148539042783740366742547979185177257937890625) (521654192634501857511517866275455533531260158536043445390088582125274546718650102020021988614630721) := rfl
  have hBridge3 : q11EdgeS000G035082P06LogY = N3.frac (-12909093065) (2186114162487) := rfl
  have hInt4 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12909093065 : Int) * (-12909093065 : Int) * (4779095131426237438025169 : Int) = (166644683760831094225 : Int) * 2186114162487 * 2186114162487 := rfl
  have hBridge8 : (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) = N3.frac (166644683760831094225) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P06LogY ^ 2) = (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) := pow_two q11EdgeS000G035082P06LogY
  have hBridge10 : (q11EdgeS000G035082P06LogY ^ 2) = N3.frac (166644683760831094225) (4779095131426237438025169) := hBridge9.trans hBridge8
  have hInt11 : (521654192634501857511517866275455533531260158536043445390088582125274546718650102020021988614630721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2493035012307632436447368867662906853170436822025467681077562014243551163576485486820020111670933615642626752266574438616849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (771197927957074304970531291010082916148539042783740366742547979185177257937890625 : Int) * (166644683760831094225 : Int) * (2493035012307632436447368867662906853170436822025467681077562014243551163576485486820020111670933615642626752266574438616849 : Int) = (128516034821414848550893073612316695884092160299091733526402923870640040315889953949267266307119140625 : Int) * 521654192634501857511517866275455533531260158536043445390088582125274546718650102020021988614630721 * 4779095131426237438025169 := rfl
  have hBridge15 : (q11EdgeS000G035082P06LogP4 * (q11EdgeS000G035082P06LogY ^ 2)) = N3.frac (128516034821414848550893073612316695884092160299091733526402923870640040315889953949267266307119140625) (2493035012307632436447368867662906853170436822025467681077562014243551163576485486820020111670933615642626752266574438616849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2493035012307632436447368867662906853170436822025467681077562014243551163576485486820020111670933615642626752266574438616849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2493035012307632436447368867662906853170436822025467681077562014243551163576485486820020111670933615642626752266574438616849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128516034821414848550893073612316695884092160299091733526402923870640040315889953949267266307119140625 : Int) * 2493035012307632436447368867662906853170436822025467681077562014243551163576485486820020111670933615642626752266574438616849 = (128516034821414848550893073612316695884092160299091733526402923870640040315889953949267266307119140625 : Int) * 2493035012307632436447368867662906853170436822025467681077562014243551163576485486820020111670933615642626752266574438616849 := rfl
  have hBridge19 : (q11EdgeS000G035082P06LogP4 * (q11EdgeS000G035082P06LogY ^ 2)) = q11EdgeS000G035082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P06LogY ^ 2) 4 q11EdgeS000G035082P06LogP4 q11EdgeS000G035082P06LogP5 q11EdgeS000G035082P06LogP4_exact hBridge19
theorem q11EdgeS000G035082P06LogP6_exact : (q11EdgeS000G035082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P06LogP6 := by
  have hBridge1 : q11EdgeS000G035082P06LogP6 = N3.frac (21416513981010634446891847304658813478644327962557719212529954271241197022287135463396909993932324194105477544160400390625) (11914451489794556107716338408990576620079908821043243023584081495129768122300098250474978819191039819466768677397764792291316084942350393438409472481) := rfl
  have hBridge2 : q11EdgeS000G035082P06LogP5 = N3.frac (128516034821414848550893073612316695884092160299091733526402923870640040315889953949267266307119140625) (2493035012307632436447368867662906853170436822025467681077562014243551163576485486820020111670933615642626752266574438616849) := rfl
  have hBridge3 : q11EdgeS000G035082P06LogY = N3.frac (-12909093065) (2186114162487) := rfl
  have hInt4 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12909093065 : Int) * (-12909093065 : Int) * (4779095131426237438025169 : Int) = (166644683760831094225 : Int) * 2186114162487 * 2186114162487 := rfl
  have hBridge8 : (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) = N3.frac (166644683760831094225) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P06LogY ^ 2) = (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) := pow_two q11EdgeS000G035082P06LogY
  have hBridge10 : (q11EdgeS000G035082P06LogY ^ 2) = N3.frac (166644683760831094225) (4779095131426237438025169) := hBridge9.trans hBridge8
  have hInt11 : (2493035012307632436447368867662906853170436822025467681077562014243551163576485486820020111670933615642626752266574438616849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11914451489794556107716338408990576620079908821043243023584081495129768122300098250474978819191039819466768677397764792291316084942350393438409472481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (128516034821414848550893073612316695884092160299091733526402923870640040315889953949267266307119140625 : Int) * (166644683760831094225 : Int) * (11914451489794556107716338408990576620079908821043243023584081495129768122300098250474978819191039819466768677397764792291316084942350393438409472481 : Int) = (21416513981010634446891847304658813478644327962557719212529954271241197022287135463396909993932324194105477544160400390625 : Int) * 2493035012307632436447368867662906853170436822025467681077562014243551163576485486820020111670933615642626752266574438616849 * 4779095131426237438025169 := rfl
  have hBridge15 : (q11EdgeS000G035082P06LogP5 * (q11EdgeS000G035082P06LogY ^ 2)) = N3.frac (21416513981010634446891847304658813478644327962557719212529954271241197022287135463396909993932324194105477544160400390625) (11914451489794556107716338408990576620079908821043243023584081495129768122300098250474978819191039819466768677397764792291316084942350393438409472481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11914451489794556107716338408990576620079908821043243023584081495129768122300098250474978819191039819466768677397764792291316084942350393438409472481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11914451489794556107716338408990576620079908821043243023584081495129768122300098250474978819191039819466768677397764792291316084942350393438409472481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21416513981010634446891847304658813478644327962557719212529954271241197022287135463396909993932324194105477544160400390625 : Int) * 11914451489794556107716338408990576620079908821043243023584081495129768122300098250474978819191039819466768677397764792291316084942350393438409472481 = (21416513981010634446891847304658813478644327962557719212529954271241197022287135463396909993932324194105477544160400390625 : Int) * 11914451489794556107716338408990576620079908821043243023584081495129768122300098250474978819191039819466768677397764792291316084942350393438409472481 := rfl
  have hBridge19 : (q11EdgeS000G035082P06LogP5 * (q11EdgeS000G035082P06LogY ^ 2)) = q11EdgeS000G035082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P06LogY ^ 2) 5 q11EdgeS000G035082P06LogP5 q11EdgeS000G035082P06LogP6 q11EdgeS000G035082P06LogP5_exact hBridge19
def q11EdgeS000G035082P06LogPositive : QI := ⟨((749137912067 : Rat) / 1099511627776), ((749137912069 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082P06LogPositive_exact : logPos q11EdgeS000G035082P06LogArgument q11EdgeS000G035082P06LogK = q11EdgeS000G035082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082P06LogArgument q11EdgeS000G035082P06LogK q11EdgeS000G035082P06LogDown q11EdgeS000G035082P06LogUp q11EdgeS000G035082P06LogY q11EdgeS000G035082P06LogH0 q11EdgeS000G035082P06LogP6 q11EdgeS000G035082P06LogPositive
    q11EdgeS000G035082P06LogDown_exact q11EdgeS000G035082P06LogUp_exact q11EdgeS000G035082P06LogY_exact q11EdgeS000G035082P06LogH0_exact q11EdgeS000G035082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P06LogDown = N3.frac (1086602534711) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082P06LogUp = N3.frac (135825316839) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G035082P06LogY = N3.frac (-12909093065) (2186114162487) := rfl
  have hBridge7 : q11EdgeS000G035082P06LogH0 = N3.frac (1939049769906575705647492821358164972053347056820098451176549713915789206952711356042446848734407890303612948458252764472052) (1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327) := rfl
  have hBridge8 : q11EdgeS000G035082P06LogP6 = N3.frac (21416513981010634446891847304658813478644327962557719212529954271241197022287135463396909993932324194105477544160400390625) (11914451489794556107716338408990576620079908821043243023584081495129768122300098250474978819191039819466768677397764792291316084942350393438409472481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086602534711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086602534710 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186114162487 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186114162486 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12909093065 : Int) * 1 < (0 : Int) * 2186114162487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12909093064 rfl
  have hBridge16 : q11EdgeS000G035082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G035082P06LogY) = N3.frac (12909093065) (2186114162487) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12909093065) (2186114162487))
  have hInt18 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4238934892874630371890425035611063562942452801883450898024835944798991035291022263011690133701110531901521134866209161654356144028178249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12909093065 : Int) * (1939049769906575705647492821358164972053347056820098451176549713915789206952711356042446848734407890303612948458252764472052 : Int) * (4238934892874630371890425035611063562942452801883450898024835944798991035291022263011690133701110531901521134866209161654356144028178249 : Int) = (-25031373937390822139671530914831971321859781301234493868700439002538048445475095949234296460628448923599650657386633203863244859519380 : Int) * 2186114162487 * 1939027231794825228347953563737816441354784194908697085282548233300539793892822045304460086855170589944265251762891230035327 := rfl
  have hBridge22 : (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogH0) = N3.frac (-25031373937390822139671530914831971321859781301234493868700439002538048445475095949234296460628448923599650657386633203863244859519380) (4238934892874630371890425035611063562942452801883450898024835944798991035291022263011690133701110531901521134866209161654356144028178249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4238934892874630371890425035611063562942452801883450898024835944798991035291022263011690133701110531901521134866209161654356144028178249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4238934892874630371890425035611063562942452801883450898024835944798991035291022263011690133701110531901521134866209161654356144028178249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-25031373937390822139671530914831971321859781301234493868700439002538048445475095949234296460628448923599650657386633203863244859519380 : Int) * (4238934892874630371890425035611063562942452801883450898024835944798991035291022263011690133701110531901521134866209161654356144028178249 : Int) = (-50062747874781644279343061829663942643719562602468987737400878005076096890950191898468592921256897847199301314773266407726489719038760 : Int) * 1 * 4238934892874630371890425035611063562942452801883450898024835944798991035291022263011690133701110531901521134866209161654356144028178249 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogH0)) = N3.frac (-50062747874781644279343061829663942643719562602468987737400878005076096890950191898468592921256897847199301314773266407726489719038760) (4238934892874630371890425035611063562942452801883450898024835944798991035291022263011690133701110531901521134866209161654356144028178249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11914451489794556107716338408990576620079908821043243023584081495129768122300098250474978819191039819466768677397764792291316084942350393438409472481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26046351140104215453112233699136704478881193059330272784112919906750767808064589874914922271264884217788262686117579265465745976756738082028903464150168789020247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12909093065 : Int) * (21416513981010634446891847304658813478644327962557719212529954271241197022287135463396909993932324194105477544160400390625 : Int) * (26046351140104215453112233699136704478881193059330272784112919906750767808064589874914922271264884217788262686117579265465745976756738082028903464150168789020247 : Int) = (276467772108739922829621656845610031268296019703039432748687693787646865422705510849252612145100958333458734043834255930240478515625 : Int) * 2186114162487 * 11914451489794556107716338408990576620079908821043243023584081495129768122300098250474978819191039819466768677397764792291316084942350393438409472481 := rfl
  have hBridge32 : ((-q11EdgeS000G035082P06LogY) * q11EdgeS000G035082P06LogP6) = N3.frac (276467772108739922829621656845610031268296019703039432748687693787646865422705510849252612145100958333458734043834255930240478515625) (26046351140104215453112233699136704478881193059330272784112919906750767808064589874914922271264884217788262686117579265465745976756738082028903464150168789020247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186114162487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12909093065 : Int) * (-12909093065 : Int) * (4779095131426237438025169 : Int) = (166644683760831094225 : Int) * 2186114162487 * 2186114162487 := rfl
  have hBridge37 : (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) = N3.frac (166644683760831094225) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G035082P06LogY ^ 2) = (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogY) := pow_two q11EdgeS000G035082P06LogY
  have hBridge39 : (q11EdgeS000G035082P06LogY ^ 2) = N3.frac (166644683760831094225) (4779095131426237438025169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4779095131426237438025169 - (166644683760831094225 : Int) * 1) * (4779095131426237438025169 : Int) = (4778928486742476606930944 : Int) * 1 * 4779095131426237438025169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G035082P06LogY ^ 2)) = N3.frac (4778928486742476606930944) (4779095131426237438025169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26046351140104215453112233699136704478881193059330272784112919906750767808064589874914922271264884217788262686117579265465745976756738082028903464150168789020247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4779095131426237438025169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26045442916721022223556570597486498432960699736317601817393735856065296100400856877717294037252627386050042073879522555192425938348785376852755150491485913219072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4778928486742476606930944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (276467772108739922829621656845610031268296019703039432748687693787646865422705510849252612145100958333458734043834255930240478515625 : Int) * 4779095131426237438025169 * (26045442916721022223556570597486498432960699736317601817393735856065296100400856877717294037252627386050042073879522555192425938348785376852755150491485913219072 : Int) = (276467772108739922829621656845610031268296019703039432748687693787646865422705510849252612145100958333458734043834255930240478515625 : Int) * 26046351140104215453112233699136704478881193059330272784112919906750767808064589874914922271264884217788262686117579265465745976756738082028903464150168789020247 * (4778928486742476606930944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G035082P06LogY) * q11EdgeS000G035082P06LogP6) / ((1 : Rat) - (q11EdgeS000G035082P06LogY ^ 2))) = N3.frac (276467772108739922829621656845610031268296019703039432748687693787646865422705510849252612145100958333458734043834255930240478515625) (26045442916721022223556570597486498432960699736317601817393735856065296100400856877717294037252627386050042073879522555192425938348785376852755150491485913219072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26045442916721022223556570597486498432960699736317601817393735856065296100400856877717294037252627386050042073879522555192425938348785376852755150491485913219072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13022721458360511111778285298743249216480349868158800908696867928032648050200428438858647018626313693025021036939761277596212969174392688426377575245742956609536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (276467772108739922829621656845610031268296019703039432748687693787646865422705510849252612145100958333458734043834255930240478515625 : Int) * (13022721458360511111778285298743249216480349868158800908696867928032648050200428438858647018626313693025021036939761277596212969174392688426377575245742956609536 : Int) = (276467772108739922829621656845610031268296019703039432748687693787646865422705510849252612145100958333458734043834255930240478515625 : Int) * 1 * 26045442916721022223556570597486498432960699736317601817393735856065296100400856877717294037252627386050042073879522555192425938348785376852755150491485913219072 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G035082P06LogY) * q11EdgeS000G035082P06LogP6) / ((1 : Rat) - (q11EdgeS000G035082P06LogY ^ 2)))) = N3.frac (276467772108739922829621656845610031268296019703039432748687693787646865422705510849252612145100958333458734043834255930240478515625) (13022721458360511111778285298743249216480349868158800908696867928032648050200428438858647018626313693025021036939761277596212969174392688426377575245742956609536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G035082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G035082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G035082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G035082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((135825316839 : Int) * 1099511627776 - (1086602534711 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G035082P06LogUp - q11EdgeS000G035082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086602534711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086602534711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086602534711 : Int) = (1 : Int) * 1099511627776 * (1086602534711 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G035082P06LogUp - q11EdgeS000G035082P06LogDown) / q11EdgeS000G035082P06LogDown) = N3.frac (1) (1086602534711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4238934892874630371890425035611063562942452801883450898024835944798991035291022263011690133701110531901521134866209161654356144028178249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13022721458360511111778285298743249216480349868158800908696867928032648050200428438858647018626313693025021036939761277596212969174392688426377575245742956609536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-50062747874781644279343061829663942643719562602468987737400878005076096890950191898468592921256897847199301314773266407726489719038760 : Int) * 13022721458360511111778285298743249216480349868158800908696867928032648050200428438858647018626313693025021036939761277596212969174392688426377575245742956609536 - (276467772108739922829621656845610031268296019703039432748687693787646865422705510849252612145100958333458734043834255930240478515625 : Int) * 4238934892874630371890425035611063562942452801883450898024835944798991035291022263011690133701110531901521134866209161654356144028178249) * (91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752 : Int) = (-1076608313745301710234804163353605773433482527261038694001896610380595298228398047501173116137750274290059016033607968716409108195216108401389357596805556861855 : Int) * 4238934892874630371890425035611063562942452801883450898024835944798991035291022263011690133701110531901521134866209161654356144028178249 * 13022721458360511111778285298743249216480349868158800908696867928032648050200428438858647018626313693025021036939761277596212969174392688426377575245742956609536 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P06LogY) * q11EdgeS000G035082P06LogP6) / ((1 : Rat) - (q11EdgeS000G035082P06LogY ^ 2))))) = N3.frac (-1076608313745301710234804163353605773433482527261038694001896610380595298228398047501173116137750274290059016033607968716409108195216108401389357596805556861855) (91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G035082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (43468022445928372279380796952821132905656075037532618694724118946184414077474116836552872243110750127399037961281933280550713913069128427021333230362034176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1076608313745301710234804163353605773433482527261038694001896610380595298228398047501173116137750274290059016033607968716409108195216108401389357596805556861855 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752) * (43468022445928372279380796952821132905656075037532618694724118946184414077474116836552872243110750127399037961281933280550713913069128427021333230362034176000000000000000000000 : Int) = (29616370354087500938583017181966061515138579594977712659214481477757022217188479140585387534301093575818330990938037425099305146817908926033321189097766622618491580064194338517 : Int) * 91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P06LogY) * q11EdgeS000G035082P06LogP6) / ((1 : Rat) - (q11EdgeS000G035082P06LogY ^ 2))))) + ((q11EdgeS000G035082P06LogK : Rat) * L2.lo)) = N3.frac (29616370354087500938583017181966061515138579594977712659214481477757022217188479140585387534301093575818330990938037425099305146817908926033321189097766622618491580064194338517) (43468022445928372279380796952821132905656075037532618694724118946184414077474116836552872243110750127399037961281933280550713913069128427021333230362034176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4238934892874630371890425035611063562942452801883450898024835944798991035291022263011690133701110531901521134866209161654356144028178249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13022721458360511111778285298743249216480349868158800908696867928032648050200428438858647018626313693025021036939761277596212969174392688426377575245742956609536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-50062747874781644279343061829663942643719562602468987737400878005076096890950191898468592921256897847199301314773266407726489719038760 : Int) * 13022721458360511111778285298743249216480349868158800908696867928032648050200428438858647018626313693025021036939761277596212969174392688426377575245742956609536 + (276467772108739922829621656845610031268296019703039432748687693787646865422705510849252612145100958333458734043834255930240478515625 : Int) * 4238934892874630371890425035611063562942452801883450898024835944798991035291022263011690133701110531901521134866209161654356144028178249) * (91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752 : Int) = (-1076608313745301710234804159483056963911123607646335498163356172624451022385845989019545403110694158372181864144071398684995691526793831787709774573438857643105 : Int) * 4238934892874630371890425035611063562942452801883450898024835944798991035291022263011690133701110531901521134866209161654356144028178249 * 13022721458360511111778285298743249216480349868158800908696867928032648050200428438858647018626313693025021036939761277596212969174392688426377575245742956609536 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P06LogY) * q11EdgeS000G035082P06LogP6) / ((1 : Rat) - (q11EdgeS000G035082P06LogY ^ 2))))) = N3.frac (-1076608313745301710234804159483056963911123607646335498163356172624451022385845989019545403110694158372181864144071398684995691526793831787709774573438857643105) (91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086602534711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1076608313745301710234804159483056963911123607646335498163356172624451022385845989019545403110694158372181864144071398684995691526793831787709774573438857643105 : Int) * 1086602534711 + (1 : Int) * 91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752) * (91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752 : Int) = (-1076608313661408062560984917049408713537285588877677244939923520185028808032902705761510662805599463301774576049052502453505867187230653777680093146381243647073 : Int) * 91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752 * 1086602534711 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P06LogY) * q11EdgeS000G035082P06LogP6) / ((1 : Rat) - (q11EdgeS000G035082P06LogY ^ 2))))) + ((q11EdgeS000G035082P06LogUp - q11EdgeS000G035082P06LogDown) / q11EdgeS000G035082P06LogDown)) = N3.frac (-1076608313661408062560984917049408713537285588877677244939923520185028808032902705761510662805599463301774576049052502453505867187230653777680093146381243647073) (91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G035082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (43468022445928372279380796952821132905656075037532618694724118946184414077474116836552872243110750127399037961281933280550713913069128427021333230362034176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1076608313661408062560984917049408713537285588877677244939923520185028808032902705761510662805599463301774576049052502453505867187230653777680093146381243647073 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752) * (43468022445928372279380796952821132905656075037532618694724118946184414077474116836552872243110750127399037961281933280550713913069128427021333230362034176000000000000000000000 : Int) = (29616370354127504547174563382009129751336358742828971983086730861336599709214032566009911359795647051227025720321000444524734676135079919631726433560087456794443844385864966443 : Int) * 91159050208523577782447997091202744515362449077111606360878075496228536351402999072010529130384195851175147258578328943173490784220748818984643026720200696266752 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P06LogY) * q11EdgeS000G035082P06LogP6) / ((1 : Rat) - (q11EdgeS000G035082P06LogY ^ 2))))) + ((q11EdgeS000G035082P06LogUp - q11EdgeS000G035082P06LogDown) / q11EdgeS000G035082P06LogDown)) + ((q11EdgeS000G035082P06LogK : Rat) * L2.hi)) = N3.frac (29616370354127504547174563382009129751336358742828971983086730861336599709214032566009911359795647051227025720321000444524734676135079919631726433560087456794443844385864966443) (43468022445928372279380796952821132905656075037532618694724118946184414077474116836552872243110750127399037961281933280550713913069128427021333230362034176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (43468022445928372279380796952821132905656075037532618694724118946184414077474116836552872243110750127399037961281933280550713913069128427021333230362034176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749137912067 : Int) * 43468022445928372279380796952821132905656075037532618694724118946184414077474116836552872243110750127399037961281933280550713913069128427021333230362034176000000000000000000000 ≤ (29616370354087500938583017181966061515138579594977712659214481477757022217188479140585387534301093575818330990938037425099305146817908926033321189097766622618491580064194338517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15346437306129199801981278241067568279019012001638759189677137098779441888831175503388256563040031446608749904783119681439496277179403180258670925882774842132547716830243848192 rfl
  have hInt115 : (29616370354087500938583017181966061515138579594977712659214481477757022217188479140585387534301093575818330990938037425099305146817908926033321189097766622618491580064194338517 : Int) * 1099511627776 < ((749137912067 : Int)+1) * 43468022445928372279380796952821132905656075037532618694724118946184414077474116836552872243110750127399037961281933280550713913069128427021333230362034176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28121585139799172477399518711753564626637063035893859505046981847404972188642941333164615680070718680790288056498813599111217635889725246762662304479259333867452283169756151807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P06LogY) * q11EdgeS000G035082P06LogP6) / ((1 : Rat) - (q11EdgeS000G035082P06LogY ^ 2))))) + ((q11EdgeS000G035082P06LogK : Rat) * L2.lo))) = N3.frac (749137912067) 1099511627776 := root129_rdn_cert (749137912067 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (43468022445928372279380796952821132905656075037532618694724118946184414077474116836552872243110750127399037961281933280550713913069128427021333230362034176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749137912069 : Int)-1) * 43468022445928372279380796952821132905656075037532618694724118946184414077474116836552872243110750127399037961281933280550713913069128427021333230362034176000000000000000000000 < (29616370354127504547174563382009129751336358742828971983086730861336599709214032566009911359795647051227025720321000444524734676135079919631726433560087456794443844385864966443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15862847659605768644661758975507831303451248886380235709146872039942933987127873866046444288821210086543197513967116428388975322824100729698927979080186405325628299474546720767 rfl
  have hInt119 : (29616370354127504547174563382009129751336358742828971983086730861336599709214032566009911359795647051227025720321000444524734676135079919631726433560087456794443844385864966443 : Int) * 1099511627776 ≤ (749137912069 : Int) * 43468022445928372279380796952821132905656075037532618694724118946184414077474116836552872243110750127399037961281933280550713913069128427021333230362034176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27605174786322603634719037977313301602204826151152382985577246906241480090346242970506427954289540040855840447314816852161738590245027697322405251281847770674371700525453279232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P06LogY) * q11EdgeS000G035082P06LogP6) / ((1 : Rat) - (q11EdgeS000G035082P06LogY ^ 2))))) + ((q11EdgeS000G035082P06LogUp - q11EdgeS000G035082P06LogDown) / q11EdgeS000G035082P06LogDown)) + ((q11EdgeS000G035082P06LogK : Rat) * L2.hi))) = N3.frac (749137912069) 1099511627776 := root129_rup_cert (749137912069 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G035082P06LogPositive.lo = N3.frac (749137912067) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G035082P06LogPositive.hi = N3.frac (749137912069) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749137912067 : Int) * 1099511627776 = (749137912067 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P06LogY) * q11EdgeS000G035082P06LogP6) / ((1 : Rat) - (q11EdgeS000G035082P06LogY ^ 2))))) + ((q11EdgeS000G035082P06LogK : Rat) * L2.lo))) = q11EdgeS000G035082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749137912069 : Int) * 1099511627776 = (749137912069 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G035082P06LogY * q11EdgeS000G035082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P06LogY) * q11EdgeS000G035082P06LogP6) / ((1 : Rat) - (q11EdgeS000G035082P06LogY ^ 2))))) + ((q11EdgeS000G035082P06LogUp - q11EdgeS000G035082P06LogDown) / q11EdgeS000G035082P06LogDown)) + ((q11EdgeS000G035082P06LogK : Rat) * L2.hi))) = q11EdgeS000G035082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G035082P06LogValue : QI := ⟨((749137912067 : Rat) / 1099511627776), ((749137912069 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082P06LogValue_exact : logI q11EdgeS000G035082P06LogArgument = q11EdgeS000G035082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082P06LogArgument q11EdgeS000G035082P06LogK q11EdgeS000G035082P06LogPositive q11EdgeS000G035082P06LogValue q11EdgeS000G035082P06LogK_exact q11EdgeS000G035082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P06LogArgument = N3.frac (4948629266425287197643636146699434034641) (2503710071609286086054795840016025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2503710071609286086054795840016025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503710071609286086054795840016024999999 rfl
  have hInt7 : (0 : Int) * 2503710071609286086054795840016025000000 < (4948629266425287197643636146699434034641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4948629266425287197643636146699434034640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P06LogPositive.lo = N3.frac (749137912067) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G035082P06LogPositive.hi = N3.frac (749137912069) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G035082P06LogValue.lo = N3.frac (749137912067) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G035082P06LogValue.hi = N3.frac (749137912069) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749137912067 : Int) * 1099511627776 = (749137912067 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G035082P06LogPositive.lo = q11EdgeS000G035082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749137912069 : Int) * 1099511627776 = (749137912069 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G035082P06LogPositive.hi = q11EdgeS000G035082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082P06AtanMagnitude : Rat := ((70277342576692221129 : Rat) / 3118394905000000000)
def q11EdgeS000G035082P06AtanReduced : Rat := ((3118394905000000000 : Rat) / 70277342576692221129)
def q11EdgeS000G035082P06AtanRatio : Rat := ((3118394905000000000 : Rat) / 70277342576692221129)
def q11EdgeS000G035082P06AtanDown : Rat := ((48788291251 : Rat) / 1099511627776)
def q11EdgeS000G035082P06AtanUp : Rat := ((12197072813 : Rat) / 274877906944)
def q11EdgeS000G035082P06AtanIndex : Nat := 0
theorem q11EdgeS000G035082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082P06AtanArgument = q11EdgeS000G035082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082P06AtanArgument = N3.frac (70277342576692221129) (3118394905000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (0 : Int) * 3118394905000000000 ≤ (70277342576692221129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70277342576692221129 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082P06AtanMagnitude = N3.frac (70277342576692221129) (3118394905000000000) := rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (70277342576692221129 : Int) * 3118394905000000000 = (70277342576692221129 : Int) * 3118394905000000000 := rfl
  have hBridge11 : q11EdgeS000G035082P06AtanArgument = q11EdgeS000G035082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082P06AtanMagnitude = q11EdgeS000G035082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G035082P06AtanMagnitude = N3.frac (70277342576692221129) (3118394905000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (1 : Int) * 3118394905000000000 < (70277342576692221129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67158947671692221128 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70277342576692221129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (70277342576692221129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3118394905000000000 * (70277342576692221129 : Int) = (3118394905000000000 : Int) * 1 * (70277342576692221129 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082P06AtanMagnitude) = N3.frac (3118394905000000000) (70277342576692221129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082P06AtanReduced = N3.frac (3118394905000000000) (70277342576692221129) := rfl
  have hInt14 : (70277342576692221129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (70277342576692221129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3118394905000000000 : Int) * 70277342576692221129 = (3118394905000000000 : Int) * 70277342576692221129 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082P06AtanMagnitude) = q11EdgeS000G035082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082P06AtanIndex_exact : atIdx q11EdgeS000G035082P06AtanReduced = q11EdgeS000G035082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G035082P06AtanReduced = N3.frac (3118394905000000000) (70277342576692221129) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (70277342576692221129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70277342576692221128 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3118394905000000000 : Int) * 8 < (1 : Int) * 70277342576692221129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45330183336692221128 rfl
  have hBridge13 : q11EdgeS000G035082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G035082P06AtanIndex]
theorem q11EdgeS000G035082P06AtanRatio_exact : (q11EdgeS000G035082P06AtanReduced - (q11EdgeS000G035082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082P06AtanReduced * ((q11EdgeS000G035082P06AtanIndex : Rat) / 4)) = q11EdgeS000G035082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G035082P06AtanReduced = N3.frac (3118394905000000000) (70277342576692221129) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G035082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G035082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G035082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (70277342576692221129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70277342576692221129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3118394905000000000 : Int) * 1 - (0 : Int) * 70277342576692221129) * (70277342576692221129 : Int) = (3118394905000000000 : Int) * 70277342576692221129 * 1 := rfl
  have hBridge16 : (q11EdgeS000G035082P06AtanReduced - ((q11EdgeS000G035082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (3118394905000000000) (70277342576692221129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (70277342576692221129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3118394905000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 70277342576692221129 * 1 := rfl
  have hBridge22 : (q11EdgeS000G035082P06AtanReduced * ((q11EdgeS000G035082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082P06AtanReduced * ((q11EdgeS000G035082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (70277342576692221129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70277342576692221129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3118394905000000000 : Int) * 1 * (70277342576692221129 : Int) = (3118394905000000000 : Int) * 70277342576692221129 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P06AtanReduced - ((q11EdgeS000G035082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P06AtanReduced * ((q11EdgeS000G035082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3118394905000000000) (70277342576692221129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082P06AtanRatio = N3.frac (3118394905000000000) (70277342576692221129) := rfl
  have hInt35 : (70277342576692221129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (70277342576692221129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3118394905000000000 : Int) * 70277342576692221129 = (3118394905000000000 : Int) * 70277342576692221129 := rfl
  have hBridge38 : ((q11EdgeS000G035082P06AtanReduced - ((q11EdgeS000G035082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P06AtanReduced * ((q11EdgeS000G035082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082P06AtanDown_exact : rdn q11EdgeS000G035082P06AtanRatio = q11EdgeS000G035082P06AtanDown := by
  have hBridge1 : q11EdgeS000G035082P06AtanRatio = N3.frac (3118394905000000000) (70277342576692221129) := rfl
  have hInt2 : 0 < (70277342576692221129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48788291251 : Int) * 70277342576692221129 ≤ (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66971992652251957621 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 < ((48788291251 : Int)+1) * 70277342576692221129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3305349924440263507 rfl
  have hBridge5 : (rdn q11EdgeS000G035082P06AtanRatio) = N3.frac (48788291251) 1099511627776 := root129_rdn_cert (48788291251 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P06AtanDown = N3.frac (48788291251) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48788291251 : Int) * 1099511627776 = (48788291251 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082P06AtanRatio) = q11EdgeS000G035082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082P06AtanUp_exact : rup q11EdgeS000G035082P06AtanRatio = q11EdgeS000G035082P06AtanUp := by
  have hBridge1 : q11EdgeS000G035082P06AtanRatio = N3.frac (3118394905000000000) (70277342576692221129) := rfl
  have hInt2 : 0 < (70277342576692221129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48788291252 : Int)-1) * 70277342576692221129 < (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66971992652251957620 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 ≤ (48788291252 : Int) * 70277342576692221129 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3305349924440263508 rfl
  have hBridge5 : (rup q11EdgeS000G035082P06AtanRatio) = N3.frac (48788291252) 1099511627776 := root129_rup_cert (48788291252 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P06AtanUp = N3.frac (12197072813) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48788291252 : Int) * 274877906944 = (12197072813 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082P06AtanRatio) = q11EdgeS000G035082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082P06AtanH0 : Rat := ((1277375772402623897332243956513047388182563025737343113070243915659719669124209856492567599905809239848323957455327843822379 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G035082P06AtanH1 : Rat := ((352022089068761611861425967129054534338524818116245611591684425951321355605933727598997309249953741 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G035082P06AtanH2 : Rat := ((174672234073698903044360464620951581548952627627950718770870973115784226299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G035082P06AtanH3 : Rat := ((144467443615702492226164490064187128827942329609135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G035082P06AtanH4 : Rat := ((13276761339492189293462927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G035082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P06AtanP1 : Rat := ((2380297363192403145001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G035082P06AtanP2 : Rat := ((5665815537220707166394592834932275831290001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G035082P06AtanP3 : Rat := ((13486325783580998345521045975923569124410052593349980875284435001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G035082P06AtanP4 : Rat := ((32101465701811570554020168367194259984184277143779584771240324966513130407615762580001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G035082P06AtanP5 : Rat := ((76411034164633448672792935650933197106921967206671616926217297330978791273273301085597374639736122265725001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G035082P06AtanP6 : Rat := ((181880983140881629023499208905951047764460549832740546733678604447961867653506493618959784499361089230464874432142115019793870001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G035082P06AtanH6_exact : hsum (-q11EdgeS000G035082P06AtanDown ^ 2) 6 0 = q11EdgeS000G035082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G035082P06AtanDown = N3.frac (48788291251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48788291251 : Int) * (48788291251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2380297363192403145001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P06AtanDown ^ 2) = (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) := pow_two q11EdgeS000G035082P06AtanDown
  have hBridge8 : (q11EdgeS000G035082P06AtanDown ^ 2) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P06AtanDown ^ 2)) = N3.frac (-2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082P06AtanH5_exact : hsum (-q11EdgeS000G035082P06AtanDown ^ 2) 5 1 = q11EdgeS000G035082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G035082P06AtanDown = N3.frac (48788291251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48788291251 : Int) * (48788291251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2380297363192403145001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P06AtanDown ^ 2) = (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) := pow_two q11EdgeS000G035082P06AtanDown
  have hBridge8 : (q11EdgeS000G035082P06AtanDown ^ 2) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P06AtanDown ^ 2)) = N3.frac (-2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2380297363192403145001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH6)) = q11EdgeS000G035082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P06AtanDown ^ 2) 5 0 q11EdgeS000G035082P06AtanH6 q11EdgeS000G035082P06AtanH5 q11EdgeS000G035082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bbf81b48711f53d2 : q11EdgeS000G035082P06AtanH4 = N3.frac (13276761339492189293462927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P06AtanH4_exact : hsum (-q11EdgeS000G035082P06AtanDown ^ 2) 4 2 = q11EdgeS000G035082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G035082P06AtanDown = N3.frac (48788291251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48788291251 : Int) * (48788291251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2380297363192403145001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P06AtanDown ^ 2) = (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) := pow_two q11EdgeS000G035082P06AtanDown
  have hBridge8 : (q11EdgeS000G035082P06AtanDown ^ 2) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P06AtanDown ^ 2)) = N3.frac (-2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P06AtanH4 = N3.frac (13276761339492189293462927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bbf81b48711f53d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2380297363192403145001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2380297363192403145001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH5) = N3.frac (-2380297363192403145001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2380297363192403145001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13276761339492189293462927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH5)) = N3.frac (13276761339492189293462927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13276761339492189293462927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13276761339492189293462927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH5)) = q11EdgeS000G035082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P06AtanDown ^ 2) 4 1 q11EdgeS000G035082P06AtanH5 q11EdgeS000G035082P06AtanH4 q11EdgeS000G035082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7abd378c47491972 : q11EdgeS000G035082P06AtanH3 = N3.frac (144467443615702492226164490064187128827942329609135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P06AtanH3_exact : hsum (-q11EdgeS000G035082P06AtanDown ^ 2) 3 3 = q11EdgeS000G035082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G035082P06AtanDown = N3.frac (48788291251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48788291251 : Int) * (48788291251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2380297363192403145001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P06AtanDown ^ 2) = (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) := pow_two q11EdgeS000G035082P06AtanDown
  have hBridge8 : (q11EdgeS000G035082P06AtanDown ^ 2) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P06AtanDown ^ 2)) = N3.frac (-2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P06AtanH3 = N3.frac (144467443615702492226164490064187128827942329609135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7abd378c47491972
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P06AtanH4 = N3.frac (13276761339492189293462927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bbf81b48711f53d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2380297363192403145001 : Int) * (13276761339492189293462927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-31602640008128096571472624960698588284998877927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH4) = N3.frac (-31602640008128096571472624960698588284998877927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-31602640008128096571472624960698588284998877927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144467443615702492226164490064187128827942329609135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH4)) = N3.frac (144467443615702492226164490064187128827942329609135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144467443615702492226164490064187128827942329609135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144467443615702492226164490064187128827942329609135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH4)) = q11EdgeS000G035082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P06AtanDown ^ 2) 3 2 q11EdgeS000G035082P06AtanH4 q11EdgeS000G035082P06AtanH3 q11EdgeS000G035082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1a25e174c2376e5f : q11EdgeS000G035082P06AtanH2 = N3.frac (174672234073698903044360464620951581548952627627950718770870973115784226299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P06AtanH2_exact : hsum (-q11EdgeS000G035082P06AtanDown ^ 2) 2 4 = q11EdgeS000G035082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G035082P06AtanDown = N3.frac (48788291251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48788291251 : Int) * (48788291251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2380297363192403145001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P06AtanDown ^ 2) = (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) := pow_two q11EdgeS000G035082P06AtanDown
  have hBridge8 : (q11EdgeS000G035082P06AtanDown ^ 2) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P06AtanDown ^ 2)) = N3.frac (-2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P06AtanH2 = N3.frac (174672234073698903044360464620951581548952627627950718770870973115784226299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a25e174c2376e5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P06AtanH3 = N3.frac (144467443615702492226164490064187128827942329609135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7abd378c47491972
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2380297363192403145001 : Int) * (144467443615702492226164490064187128827942329609135 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-49125067872229116877197590519470303593655632547111616633608162437026305 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH3) = N3.frac (-49125067872229116877197590519470303593655632547111616633608162437026305) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-49125067872229116877197590519470303593655632547111616633608162437026305 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174672234073698903044360464620951581548952627627950718770870973115784226299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH3)) = N3.frac (174672234073698903044360464620951581548952627627950718770870973115784226299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174672234073698903044360464620951581548952627627950718770870973115784226299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174672234073698903044360464620951581548952627627950718770870973115784226299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH3)) = q11EdgeS000G035082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P06AtanDown ^ 2) 2 3 q11EdgeS000G035082P06AtanH3 q11EdgeS000G035082P06AtanH2 q11EdgeS000G035082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_49ea8f04568eba46 : q11EdgeS000G035082P06AtanH1 = N3.frac (352022089068761611861425967129054534338524818116245611591684425951321355605933727598997309249953741) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P06AtanH1_exact : hsum (-q11EdgeS000G035082P06AtanDown ^ 2) 1 5 = q11EdgeS000G035082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G035082P06AtanDown = N3.frac (48788291251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48788291251 : Int) * (48788291251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2380297363192403145001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P06AtanDown ^ 2) = (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) := pow_two q11EdgeS000G035082P06AtanDown
  have hBridge8 : (q11EdgeS000G035082P06AtanDown ^ 2) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P06AtanDown ^ 2)) = N3.frac (-2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P06AtanH1 = N3.frac (352022089068761611861425967129054534338524818116245611591684425951321355605933727598997309249953741) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_49ea8f04568eba46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P06AtanH2 = N3.frac (174672234073698903044360464620951581548952627627950718770870973115784226299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a25e174c2376e5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2380297363192403145001 : Int) * (174672234073698903044360464620951581548952627627950718770870973115784226299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-415771858188551733752614388921564570921428072602095449577439339344899147871963154791435094581299 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH2) = N3.frac (-415771858188551733752614388921564570921428072602095449577439339344899147871963154791435094581299) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-415771858188551733752614388921564570921428072602095449577439339344899147871963154791435094581299 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352022089068761611861425967129054534338524818116245611591684425951321355605933727598997309249953741 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH2)) = N3.frac (352022089068761611861425967129054534338524818116245611591684425951321355605933727598997309249953741) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352022089068761611861425967129054534338524818116245611591684425951321355605933727598997309249953741 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352022089068761611861425967129054534338524818116245611591684425951321355605933727598997309249953741 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH2)) = q11EdgeS000G035082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P06AtanDown ^ 2) 1 4 q11EdgeS000G035082P06AtanH2 q11EdgeS000G035082P06AtanH1 q11EdgeS000G035082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2b222091a59cfa82 : q11EdgeS000G035082P06AtanH0 = N3.frac (1277375772402623897332243956513047388182563025737343113070243915659719669124209856492567599905809239848323957455327843822379) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P06AtanH0_exact : hsum (-q11EdgeS000G035082P06AtanDown ^ 2) 0 6 = q11EdgeS000G035082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G035082P06AtanDown = N3.frac (48788291251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48788291251 : Int) * (48788291251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2380297363192403145001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P06AtanDown ^ 2) = (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) := pow_two q11EdgeS000G035082P06AtanDown
  have hBridge8 : (q11EdgeS000G035082P06AtanDown ^ 2) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P06AtanDown ^ 2)) = N3.frac (-2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P06AtanH0 = N3.frac (1277375772402623897332243956513047388182563025737343113070243915659719669124209856492567599905809239848323957455327843822379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b222091a59cfa82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P06AtanH1 = N3.frac (352022089068761611861425967129054534338524818116245611591684425951321355605933727598997309249953741) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_49ea8f04568eba46
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2380297363192403145001 : Int) * (352022089068761611861425967129054534338524818116245611591684425951321355605933727598997309249953741 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-837917250395854547436033628443489610641341713122525780932465827900903774126534849106849967858986712448112671182165398741 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH1) = N3.frac (-837917250395854547436033628443489610641341713122525780932465827900903774126534849106849967858986712448112671182165398741) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-837917250395854547436033628443489610641341713122525780932465827900903774126534849106849967858986712448112671182165398741 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277375772402623897332243956513047388182563025737343113070243915659719669124209856492567599905809239848323957455327843822379 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH1)) = N3.frac (1277375772402623897332243956513047388182563025737343113070243915659719669124209856492567599905809239848323957455327843822379) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277375772402623897332243956513047388182563025737343113070243915659719669124209856492567599905809239848323957455327843822379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277375772402623897332243956513047388182563025737343113070243915659719669124209856492567599905809239848323957455327843822379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P06AtanDown ^ 2)) * q11EdgeS000G035082P06AtanH1)) = q11EdgeS000G035082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P06AtanDown ^ 2) 0 5 q11EdgeS000G035082P06AtanH1 q11EdgeS000G035082P06AtanH0 q11EdgeS000G035082P06AtanH1_exact hBridge33
theorem q11EdgeS000G035082P06AtanP0_exact : (q11EdgeS000G035082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G035082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_730fe90a5b690c26 : q11EdgeS000G035082P06AtanP1 = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P06AtanP1_exact : (q11EdgeS000G035082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G035082P06AtanP1 = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_730fe90a5b690c26
  have hBridge2 : q11EdgeS000G035082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P06AtanDown = N3.frac (48788291251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48788291251 : Int) * (48788291251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2380297363192403145001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P06AtanDown ^ 2) = (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) := pow_two q11EdgeS000G035082P06AtanDown
  have hBridge10 : (q11EdgeS000G035082P06AtanDown ^ 2) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2380297363192403145001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2380297363192403145001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P06AtanP0 * (q11EdgeS000G035082P06AtanDown ^ 2)) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2380297363192403145001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2380297363192403145001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P06AtanP0 * (q11EdgeS000G035082P06AtanDown ^ 2)) = q11EdgeS000G035082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P06AtanDown ^ 2) 0 q11EdgeS000G035082P06AtanP0 q11EdgeS000G035082P06AtanP1 q11EdgeS000G035082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_42af3db10286086f : q11EdgeS000G035082P06AtanP2 = N3.frac (5665815537220707166394592834932275831290001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P06AtanP2_exact : (q11EdgeS000G035082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G035082P06AtanP2 = N3.frac (5665815537220707166394592834932275831290001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42af3db10286086f
  have hBridge2 : q11EdgeS000G035082P06AtanP1 = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_730fe90a5b690c26
  have hBridge3 : q11EdgeS000G035082P06AtanDown = N3.frac (48788291251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48788291251 : Int) * (48788291251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2380297363192403145001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P06AtanDown ^ 2) = (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) := pow_two q11EdgeS000G035082P06AtanDown
  have hBridge10 : (q11EdgeS000G035082P06AtanDown ^ 2) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2380297363192403145001 : Int) * (2380297363192403145001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5665815537220707166394592834932275831290001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P06AtanP1 * (q11EdgeS000G035082P06AtanDown ^ 2)) = N3.frac (5665815537220707166394592834932275831290001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5665815537220707166394592834932275831290001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5665815537220707166394592834932275831290001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P06AtanP1 * (q11EdgeS000G035082P06AtanDown ^ 2)) = q11EdgeS000G035082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P06AtanDown ^ 2) 1 q11EdgeS000G035082P06AtanP1 q11EdgeS000G035082P06AtanP2 q11EdgeS000G035082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_23cb70dfa3b946b3 : q11EdgeS000G035082P06AtanP3 = N3.frac (13486325783580998345521045975923569124410052593349980875284435001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P06AtanP3_exact : (q11EdgeS000G035082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G035082P06AtanP3 = N3.frac (13486325783580998345521045975923569124410052593349980875284435001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_23cb70dfa3b946b3
  have hBridge2 : q11EdgeS000G035082P06AtanP2 = N3.frac (5665815537220707166394592834932275831290001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42af3db10286086f
  have hBridge3 : q11EdgeS000G035082P06AtanDown = N3.frac (48788291251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48788291251 : Int) * (48788291251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2380297363192403145001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P06AtanDown ^ 2) = (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) := pow_two q11EdgeS000G035082P06AtanDown
  have hBridge10 : (q11EdgeS000G035082P06AtanDown ^ 2) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5665815537220707166394592834932275831290001 : Int) * (2380297363192403145001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (13486325783580998345521045975923569124410052593349980875284435001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P06AtanP2 * (q11EdgeS000G035082P06AtanDown ^ 2)) = N3.frac (13486325783580998345521045975923569124410052593349980875284435001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13486325783580998345521045975923569124410052593349980875284435001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (13486325783580998345521045975923569124410052593349980875284435001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P06AtanP2 * (q11EdgeS000G035082P06AtanDown ^ 2)) = q11EdgeS000G035082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P06AtanDown ^ 2) 2 q11EdgeS000G035082P06AtanP2 q11EdgeS000G035082P06AtanP3 q11EdgeS000G035082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c2be09af3f9cdd14 : q11EdgeS000G035082P06AtanP4 = N3.frac (32101465701811570554020168367194259984184277143779584771240324966513130407615762580001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P06AtanP4_exact : (q11EdgeS000G035082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G035082P06AtanP4 = N3.frac (32101465701811570554020168367194259984184277143779584771240324966513130407615762580001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c2be09af3f9cdd14
  have hBridge2 : q11EdgeS000G035082P06AtanP3 = N3.frac (13486325783580998345521045975923569124410052593349980875284435001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_23cb70dfa3b946b3
  have hBridge3 : q11EdgeS000G035082P06AtanDown = N3.frac (48788291251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48788291251 : Int) * (48788291251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2380297363192403145001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P06AtanDown ^ 2) = (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) := pow_two q11EdgeS000G035082P06AtanDown
  have hBridge10 : (q11EdgeS000G035082P06AtanDown ^ 2) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13486325783580998345521045975923569124410052593349980875284435001 : Int) * (2380297363192403145001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (32101465701811570554020168367194259984184277143779584771240324966513130407615762580001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P06AtanP3 * (q11EdgeS000G035082P06AtanDown ^ 2)) = N3.frac (32101465701811570554020168367194259984184277143779584771240324966513130407615762580001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32101465701811570554020168367194259984184277143779584771240324966513130407615762580001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (32101465701811570554020168367194259984184277143779584771240324966513130407615762580001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P06AtanP3 * (q11EdgeS000G035082P06AtanDown ^ 2)) = q11EdgeS000G035082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P06AtanDown ^ 2) 3 q11EdgeS000G035082P06AtanP3 q11EdgeS000G035082P06AtanP4 q11EdgeS000G035082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1c8de386b7feaac0 : q11EdgeS000G035082P06AtanP5 = N3.frac (76411034164633448672792935650933197106921967206671616926217297330978791273273301085597374639736122265725001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P06AtanP5_exact : (q11EdgeS000G035082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G035082P06AtanP5 = N3.frac (76411034164633448672792935650933197106921967206671616926217297330978791273273301085597374639736122265725001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c8de386b7feaac0
  have hBridge2 : q11EdgeS000G035082P06AtanP4 = N3.frac (32101465701811570554020168367194259984184277143779584771240324966513130407615762580001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c2be09af3f9cdd14
  have hBridge3 : q11EdgeS000G035082P06AtanDown = N3.frac (48788291251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48788291251 : Int) * (48788291251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2380297363192403145001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P06AtanDown ^ 2) = (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) := pow_two q11EdgeS000G035082P06AtanDown
  have hBridge10 : (q11EdgeS000G035082P06AtanDown ^ 2) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32101465701811570554020168367194259984184277143779584771240324966513130407615762580001 : Int) * (2380297363192403145001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (76411034164633448672792935650933197106921967206671616926217297330978791273273301085597374639736122265725001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P06AtanP4 * (q11EdgeS000G035082P06AtanDown ^ 2)) = N3.frac (76411034164633448672792935650933197106921967206671616926217297330978791273273301085597374639736122265725001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76411034164633448672792935650933197106921967206671616926217297330978791273273301085597374639736122265725001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (76411034164633448672792935650933197106921967206671616926217297330978791273273301085597374639736122265725001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P06AtanP4 * (q11EdgeS000G035082P06AtanDown ^ 2)) = q11EdgeS000G035082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P06AtanDown ^ 2) 4 q11EdgeS000G035082P06AtanP4 q11EdgeS000G035082P06AtanP5 q11EdgeS000G035082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f007c3a3d27f6d53 : q11EdgeS000G035082P06AtanP6 = N3.frac (181880983140881629023499208905951047764460549832740546733678604447961867653506493618959784499361089230464874432142115019793870001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P06AtanP6_exact : (q11EdgeS000G035082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G035082P06AtanP6 = N3.frac (181880983140881629023499208905951047764460549832740546733678604447961867653506493618959784499361089230464874432142115019793870001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f007c3a3d27f6d53
  have hBridge2 : q11EdgeS000G035082P06AtanP5 = N3.frac (76411034164633448672792935650933197106921967206671616926217297330978791273273301085597374639736122265725001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c8de386b7feaac0
  have hBridge3 : q11EdgeS000G035082P06AtanDown = N3.frac (48788291251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48788291251 : Int) * (48788291251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2380297363192403145001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P06AtanDown ^ 2) = (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanDown) := pow_two q11EdgeS000G035082P06AtanDown
  have hBridge10 : (q11EdgeS000G035082P06AtanDown ^ 2) = N3.frac (2380297363192403145001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76411034164633448672792935650933197106921967206671616926217297330978791273273301085597374639736122265725001 : Int) * (2380297363192403145001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (181880983140881629023499208905951047764460549832740546733678604447961867653506493618959784499361089230464874432142115019793870001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P06AtanP5 * (q11EdgeS000G035082P06AtanDown ^ 2)) = N3.frac (181880983140881629023499208905951047764460549832740546733678604447961867653506493618959784499361089230464874432142115019793870001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181880983140881629023499208905951047764460549832740546733678604447961867653506493618959784499361089230464874432142115019793870001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (181880983140881629023499208905951047764460549832740546733678604447961867653506493618959784499361089230464874432142115019793870001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P06AtanP5 * (q11EdgeS000G035082P06AtanDown ^ 2)) = q11EdgeS000G035082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P06AtanDown ^ 2) 5 q11EdgeS000G035082P06AtanP5 q11EdgeS000G035082P06AtanP6 q11EdgeS000G035082P06AtanP5_exact hBridge19
def q11EdgeS000G035082P06AtanSeries : QI := ⟨((979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907 : Rat) / (6435 * 2 ^ 520)), ((979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G035082P06AtanShifted : QI := ⟨((979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907 : Rat) / (6435 * 2 ^ 520)), ((979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G035082P06AtanPositive : QI := ⟨((643072201816080155019909954461138662975549600260877780725090383002836953234187999201747067461171212628264150414101647019556210052542995893494414519460700995290727429881906151 : Rat) / (122737884521484375 * 2 ^ 520)), ((643072201816463312002649338102894528203442787598402778437362526259306408554029656795073567656204530499211080365702073517960866737211164381079957772313691783338227748030200857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G035082P06AtanValue : QI := ⟨((839176258745 : Rat) / 549755813888), ((419588129373 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_7f8d63a81c881ddc : q11EdgeS000G035082P06AtanSeries.lo = N3.frac (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d2750624c7918dc : q11EdgeS000G035082P06AtanSeries.hi = N3.frac (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P06AtanSeries_exact : atser q11EdgeS000G035082P06AtanRatio = q11EdgeS000G035082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082P06AtanRatio q11EdgeS000G035082P06AtanDown q11EdgeS000G035082P06AtanUp q11EdgeS000G035082P06AtanH0 q11EdgeS000G035082P06AtanP6 q11EdgeS000G035082P06AtanSeries
    q11EdgeS000G035082P06AtanDown_exact q11EdgeS000G035082P06AtanUp_exact q11EdgeS000G035082P06AtanH0_exact q11EdgeS000G035082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P06AtanDown = N3.frac (48788291251) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082P06AtanUp = N3.frac (12197072813) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G035082P06AtanH0 = N3.frac (1277375772402623897332243956513047388182563025737343113070243915659719669124209856492567599905809239848323957455327843822379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b222091a59cfa82
  have hBridge7 : q11EdgeS000G035082P06AtanP6 = N3.frac (181880983140881629023499208905951047764460549832740546733678604447961867653506493618959784499361089230464874432142115019793870001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f007c3a3d27f6d53
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (48788291251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48788291251 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G035082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (48788291251 : Int) * (1277375772402623897332243956513047388182563025737343113070243915659719669124209856492567599905809239848323957455327843822379 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (62320981220950302739658240063743134356215740459337304827390084978817083026245302573804301381010661360566944300531467666096067763706129 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanH0) = N3.frac (62320981220950302739658240063743134356215740459337304827390084978817083026245302573804301381010661360566944300531467666096067763706129) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48788291251 : Int) * (181880983140881629023499208905951047764460549832740546733678604447961867653506493618959784499361089230464874432142115019793870001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8873662378495553681713814127271632785481113752139345129559688484434387672421190762101582981811024044792519755920492743408844959593219661251 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanP6) = N3.frac (8873662378495553681713814127271632785481113752139345129559688484434387672421190762101582981811024044792519755920492743408844959593219661251) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8873662378495553681713814127271632785481113752139345129559688484434387672421190762101582981811024044792519755920492743408844959593219661251 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8873662378495553681713814127271632785481113752139345129559688484434387672421190762101582981811024044792519755920492743408844959593219661251 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanP6) / (13 : Rat)) = N3.frac (8873662378495553681713814127271632785481113752139345129559688484434387672421190762101582981811024044792519755920492743408844959593219661251) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((62320981220950302739658240063743134356215740459337304827390084978817083026245302573804301381010661360566944300531467666096067763706129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8873662378495553681713814127271632785481113752139345129559688484434387672421190762101582981811024044792519755920492743408844959593219661251 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanH0) - ((q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanP6) / (13 : Rat))) = N3.frac (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((62320981220950302739658240063743134356215740459337304827390084978817083026245302573804301381010661360566944300531467666096067763706129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8873662378495553681713814127271632785481113752139345129559688484434387672421190762101582981811024044792519755920492743408844959593219661251 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (979438762922428357775626643728324191804124581667118527106245439655177849906468846148883286605354099685613282074055234331182993964478771566519883935078741904397 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanH0) + ((q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanP6) / (13 : Rat))) = N3.frac (979438762922428357775626643728324191804124581667118527106245439655177849906468846148883286605354099685613282074055234331182993964478771566519883935078741904397) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12197072813 : Int) * 1099511627776 - (48788291251 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G035082P06AtanUp - q11EdgeS000G035082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((979438762922428357775626643728324191804124581667118527106245439655177849906468846148883286605354099685613282074055234331182993964478771566519883935078741904397 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanH0) + ((q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P06AtanUp - q11EdgeS000G035082P06AtanDown)) = N3.frac (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G035082P06AtanSeries.lo = N3.frac (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f8d63a81c881ddc
  have hBridge52 : q11EdgeS000G035082P06AtanSeries.hi = N3.frac (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d2750624c7918dc
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanH0) - ((q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanP6) / (13 : Rat))) = q11EdgeS000G035082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanH0) + ((q11EdgeS000G035082P06AtanDown * q11EdgeS000G035082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P06AtanUp - q11EdgeS000G035082P06AtanDown)) = q11EdgeS000G035082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_69c23965f21b1431 : q11EdgeS000G035082P06AtanShifted.lo = N3.frac (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2e4764338b7f0e5 : q11EdgeS000G035082P06AtanShifted.hi = N3.frac (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P06AtanShifted_exact : atanS q11EdgeS000G035082P06AtanReduced = q11EdgeS000G035082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082P06AtanReduced q11EdgeS000G035082P06AtanRatio q11EdgeS000G035082P06AtanIndex q11EdgeS000G035082P06AtanSeries q11EdgeS000G035082P06AtanShifted
    q11EdgeS000G035082P06AtanIndex_exact q11EdgeS000G035082P06AtanRatio_exact q11EdgeS000G035082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P06AtanSeries.lo = N3.frac (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f8d63a81c881ddc
  have hBridge5 : q11EdgeS000G035082P06AtanSeries.hi = N3.frac (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d2750624c7918dc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G035082P06AtanSeries.lo) = N3.frac (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G035082P06AtanSeries.hi) = N3.frac (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G035082P06AtanShifted.lo = N3.frac (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69c23965f21b1431
  have hBridge17 : q11EdgeS000G035082P06AtanShifted.hi = N3.frac (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2e4764338b7f0e5
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G035082P06AtanSeries.lo) = q11EdgeS000G035082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G035082P06AtanSeries.hi) = q11EdgeS000G035082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G035082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d8dfec33807ecbf9 : q11EdgeS000G035082P06AtanPositive.lo = N3.frac (643072201816080155019909954461138662975549600260877780725090383002836953234187999201747067461171212628264150414101647019556210052542995893494414519460700995290727429881906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67276442fc642928 : q11EdgeS000G035082P06AtanPositive.hi = N3.frac (643072201816463312002649338102894528203442787598402778437362526259306408554029656795073567656204530499211080365702073517960866737211164381079957772313691783338227748030200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P06AtanPositive_exact : atanP q11EdgeS000G035082P06AtanMagnitude = q11EdgeS000G035082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082P06AtanMagnitude q11EdgeS000G035082P06AtanReduced q11EdgeS000G035082P06AtanShifted q11EdgeS000G035082P06AtanPositive
    q11EdgeS000G035082P06AtanReduced_exact q11EdgeS000G035082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P06AtanMagnitude = N3.frac (70277342576692221129) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (1 : Int) * 3118394905000000000 < (70277342576692221129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67158947671692221128 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082P06AtanShifted.lo = N3.frac (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69c23965f21b1431
  have hBridge24 : q11EdgeS000G035082P06AtanShifted.hi = N3.frac (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2e4764338b7f0e5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (979438762942516809696910053737264769977843606844610756154294529010956524941658113288188478370828269458826852908468720632949245582810979290016104051024719186957 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (643072201816080155019909954461138662975549600260877780725090383002836953234187999201747067461171212628264150414101647019556210052542995893494414519460700995290727429881906151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P06AtanShifted.hi) = N3.frac (643072201816080155019909954461138662975549600260877780725090383002836953234187999201747067461171212628264150414101647019556210052542995893494414519460700995290727429881906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (979438762922428348990700889017726046907448595668202069479942825037226171642377246558839490908375245205046130081141429986588435603190955591763373937791277265907 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (643072201816463312002649338102894528203442787598402778437362526259306408554029656795073567656204530499211080365702073517960866737211164381079957772313691783338227748030200857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P06AtanShifted.lo) = N3.frac (643072201816463312002649338102894528203442787598402778437362526259306408554029656795073567656204530499211080365702073517960866737211164381079957772313691783338227748030200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082P06AtanPositive.lo = N3.frac (643072201816080155019909954461138662975549600260877780725090383002836953234187999201747067461171212628264150414101647019556210052542995893494414519460700995290727429881906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8dfec33807ecbf9
  have hBridge46 : q11EdgeS000G035082P06AtanPositive.hi = N3.frac (643072201816463312002649338102894528203442787598402778437362526259306408554029656795073567656204530499211080365702073517960866737211164381079957772313691783338227748030200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67276442fc642928
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (643072201816080155019909954461138662975549600260877780725090383002836953234187999201747067461171212628264150414101647019556210052542995893494414519460700995290727429881906151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (643072201816080155019909954461138662975549600260877780725090383002836953234187999201747067461171212628264150414101647019556210052542995893494414519460700995290727429881906151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P06AtanShifted.hi) = q11EdgeS000G035082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (643072201816463312002649338102894528203442787598402778437362526259306408554029656795073567656204530499211080365702073517960866737211164381079957772313691783338227748030200857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (643072201816463312002649338102894528203442787598402778437362526259306408554029656795073567656204530499211080365702073517960866737211164381079957772313691783338227748030200857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P06AtanShifted.lo) = q11EdgeS000G035082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082P06AtanValue_exact : atanI q11EdgeS000G035082P06AtanArgument = q11EdgeS000G035082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082P06AtanArgument q11EdgeS000G035082P06AtanMagnitude q11EdgeS000G035082P06AtanPositive q11EdgeS000G035082P06AtanValue
    q11EdgeS000G035082P06AtanMagnitude_exact q11EdgeS000G035082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P06AtanArgument = N3.frac (70277342576692221129) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (0 : Int) * 3118394905000000000 ≤ (70277342576692221129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70277342576692221129 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P06AtanPositive.lo = N3.frac (643072201816080155019909954461138662975549600260877780725090383002836953234187999201747067461171212628264150414101647019556210052542995893494414519460700995290727429881906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8dfec33807ecbf9
  have hBridge10 : q11EdgeS000G035082P06AtanPositive.hi = N3.frac (643072201816463312002649338102894528203442787598402778437362526259306408554029656795073567656204530499211080365702073517960866737211164381079957772313691783338227748030200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67276442fc642928
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1678352517490 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (643072201816080155019909954461138662975549600260877780725090383002836953234187999201747067461171212628264150414101647019556210052542995893494414519460700995290727429881906151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 253015752296570233021776964819996889896477192754658495695258110522223881885133529522515115233421862976024878467224074416572166386048983314750575581561938788587535535676850176 rfl
  have hInt13 : (643072201816080155019909954461138662975549600260877780725090383002836953234187999201747067461171212628264150414101647019556210052542995893494414519460700995290727429881906151 : Int) * 1099511627776 < ((1678352517490 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 168269618939663225648920549161715120993804638571083942711241488551748537712148085690961745648922002049294237779992906722314094531406466771212805919190752411412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G035082P06AtanPositive.lo) = N3.frac (1678352517490) 1099511627776 := root129_rdn_cert (1678352517490 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1678352517492 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (643072201816463312002649338102894528203442787598402778437362526259306408554029656795073567656204530499211080365702073517960866737211164381079957772313691783338227748030200857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 253015938845857217881017670354400487549217123139936380709750772991455113300302778387303057189967647544739597816755031775623381666402243218433051476849327203696921888300204031 rfl
  have hInt17 : (643072201816463312002649338102894528203442787598402778437362526259306408554029656795073567656204530499211080365702073517960866737211164381079957772313691783338227748030200857 : Int) * 1099511627776 ≤ (1678352517492 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 168269432390376240789679843627311523341064708185806057696748826082517306296978836826173803692376217480579518430461949363262879251053206867530330023903363996303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G035082P06AtanPositive.hi) = N3.frac (1678352517492) 1099511627776 := root129_rup_cert (1678352517492 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082P06AtanValue.lo = N3.frac (839176258745) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G035082P06AtanValue.hi = N3.frac (419588129373) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678352517490 : Int) * 549755813888 = (839176258745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082P06AtanPositive.lo) = q11EdgeS000G035082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678352517492 : Int) * 274877906944 = (419588129373 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082P06AtanPositive.hi) = q11EdgeS000G035082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082P06 : EV := ⟨⟨((-913587927015 : Rat) / 1099511627776), ((-913587927013 : Rat) / 1099511627776)⟩, ⟨((749137912067 : Rat) / 2199023255552), ((749137912069 : Rat) / 2199023255552)⟩, ⟨((839176258745 : Rat) / 549755813888), ((419588129373 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G035082P06AtU_exact : edge q11EdgeS000G035082P06U q11EdgeS000G035082Y = q11EdgeS000G035082P06 := by
  refine q11Edge082_exact q11EdgeS000G035082P06U q11EdgeS000G035082Y q11EdgeS000G035082P06LogArgument q11EdgeS000G035082P06AtanArgument q11EdgeS000G035082P06LogValue q11EdgeS000G035082P06AtanValue q11EdgeS000G035082P06
    q11EdgeS000G035082P06LogArgument_exact q11EdgeS000G035082P06AtanArgument_exact q11EdgeS000G035082P06LogValue_exact q11EdgeS000G035082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P06U = N3.frac (70277342576692221129) (50037086961665605000) := rfl
  have hBridge5 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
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
  have hInt17 : 0 < (50037086961665605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50037086961665604999 rfl
  have hInt18 : (0 : Int) * 50037086961665605000 ≤ (70277342576692221129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70277342576692221129 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082P06LogValue.lo = N3.frac (749137912067) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G035082P06LogValue.hi = N3.frac (749137912069) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749137912067 : Int) * (2199023255552 : Int) = (749137912067 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P06LogValue.lo) = N3.frac (749137912067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749137912069 : Int) * (2199023255552 : Int) = (749137912069 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P06LogValue.hi) = N3.frac (749137912069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082P06AtanValue.lo = N3.frac (839176258745) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G035082P06AtanValue.hi = N3.frac (419588129373) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749137912067 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449885343485 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449885343485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22006543573756086186296737792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (70277342576692221129 : Int) * (-1449885343485 : Int) * (22006543573756086186296737792000 : Int) = (-20378817796204083197349547898913 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P06LogValue.lo) - (1 : Rat))) = N3.frac (-20378817796204083197349547898913) (22006543573756086186296737792000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (839176258745 : Int) * (85963060834984711665221632 : Int) = (8177759280210530294453125 : Int) * 10007417392333121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082P06AtanValue.lo) = N3.frac (8177759280210530294453125) (85963060834984711665221632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22006543573756086186296737792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (22006543573756086186296737792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20378817796204083197349547898913 : Int) * 85963060834984711665221632 + (8177759280210530294453125 : Int) * 22006543573756086186296737792000) * (22006543573756086186296737792000 : Int) = (-18285311420470187441969547898913 : Int) * 22006543573756086186296737792000 * 85963060834984711665221632 := rfl
  have hBridge57 : ((q11EdgeS000G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P06AtanValue.lo)) = N3.frac (-18285311420470187441969547898913) (22006543573756086186296737792000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749137912069 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449885343483 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449885343483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (70277342576692221129 : Int) * (-1449885343483 : Int) * (110032717868780430931483688960000 : Int) = (-101894088980879861301594355052307 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P06LogValue.hi) - (1 : Rat))) = N3.frac (-101894088980879861301594355052307) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2528325318676020931330048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (419588129373 : Int) * (2528325318676020931330048 : Int) = (240522331771184567015625 : Int) * 10007417392333121 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082P06AtanValue.hi) = N3.frac (240522331771184567015625) (2528325318676020931330048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2528325318676020931330048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-101894088980879861301594355052307 : Int) * 2528325318676020931330048 + (240522331771184567015625 : Int) * 110032717868780430931483688960000) * (110032717868780430931483688960000 : Int) = (-91426557102197908945074355052307 : Int) * 110032717868780430931483688960000 * 2528325318676020931330048 := rfl
  have hBridge77 : ((q11EdgeS000G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P06AtanValue.hi)) = N3.frac (-91426557102197908945074355052307) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22006543573756086186296737792000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-913587927015 : Int) * 22006543573756086186296737792000 ≤ (-18285311420470187441969547898913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 833974578742629293654919872512 rfl
  have hInt80 : (-18285311420470187441969547898913 : Int) * 1099511627776 < ((-913587927015 : Int)+1) * 22006543573756086186296737792000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21172568995013456892641817919487 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P06AtanValue.lo))) = N3.frac (-913587927015) 1099511627776 := root129_rdn_cert (-913587927015 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110032717868780430931483688960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-913587927013 : Int)-1) * 110032717868780430931483688960000 < (-91426557102197908945074355052307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62393511521653363404518371360767 rfl
  have hInt84 : (-91426557102197908945074355052307 : Int) * 1099511627776 ≤ (-913587927013 : Int) * 110032717868780430931483688960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47639206347127067526965317599232 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P06AtanValue.hi))) = N3.frac (-913587927013) 1099511627776 := root129_rup_cert (-913587927013 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082P06.g.lo = N3.frac (-913587927015) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-913587927015 : Int) * 1099511627776 = (-913587927015 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P06AtanValue.lo))) = q11EdgeS000G035082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082P06.g.hi = N3.frac (-913587927013) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-913587927013 : Int) * 1099511627776 = (-913587927013 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P06AtanValue.hi))) = q11EdgeS000G035082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082P06.l.lo = N3.frac (749137912067) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749137912067 : Int) * 2199023255552 = (749137912067 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P06LogValue.lo) = q11EdgeS000G035082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082P06.l.hi = N3.frac (749137912069) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749137912069 : Int) * 2199023255552 = (749137912069 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P06LogValue.hi) = q11EdgeS000G035082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082P06.a.lo = N3.frac (839176258745) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (839176258745 : Int) * 549755813888 = (839176258745 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G035082P06AtanValue.lo = q11EdgeS000G035082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082P06.a.hi = N3.frac (419588129373) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (419588129373 : Int) * 274877906944 = (419588129373 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G035082P06AtanValue.hi = q11EdgeS000G035082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082P06_exact : edge (q11EdgeS000G035082X - pinnedEdge 6) q11EdgeS000G035082Y = q11EdgeS000G035082P06 := by
  rw [q11EdgeS000G035082P06U_exact]
  exact q11EdgeS000G035082P06AtU_exact

end Li2Lean.P0.Q11Data
end
