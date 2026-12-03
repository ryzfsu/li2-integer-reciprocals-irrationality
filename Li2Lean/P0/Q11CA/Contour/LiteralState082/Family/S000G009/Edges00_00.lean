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
def q11EdgeS000G009082P00U : Rat := ((2695473439908578271639 : Rat) / 1250066367045031805000)
def q11EdgeS000G009082P00LogArgument : Rat := ((7266012109528648029487042468736512471746321 : Rat) / 1562665922017164178753632733461558025000000)
def q11EdgeS000G009082P00AtanArgument : Rat := ((898491146636192757213 : Rat) / 6952571675000000000)
theorem q11EdgeS000G009082P00U_exact : q11EdgeS000G009082X - pinnedEdge 0 = q11EdgeS000G009082P00U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007990031669836222889 : Int) * 32 - (8 : Int) * 1250066367045031805000) * (1250066367045031805000 : Int) = (2695473439908578271639 : Int) * 1250066367045031805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G009082X - pinnedEdge 0) = N3.frac (2695473439908578271639) (1250066367045031805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082P00U = N3.frac (2695473439908578271639) (1250066367045031805000) := rfl
  have hInt9 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2695473439908578271639 : Int) * 1250066367045031805000 = (2695473439908578271639 : Int) * 1250066367045031805000 := rfl
  have hBridge12 : (q11EdgeS000G009082X - pinnedEdge 0) = q11EdgeS000G009082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G009082P00LogArgument_exact : q11EdgeS000G009082P00U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082P00LogArgument := by
  have hBridge1 : q11EdgeS000G009082P00U = N3.frac (2695473439908578271639) (1250066367045031805000) := rfl
  have hInt2 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695473439908578271639 : Int) * (2695473439908578271639 : Int) * (1562665922017164178753632733461558025000000 : Int) = (7265577065252583918736417468736512471746321 : Int) * 1250066367045031805000 * 1250066367045031805000 := rfl
  have hBridge6 : (q11EdgeS000G009082P00U * q11EdgeS000G009082P00U) = N3.frac (7265577065252583918736417468736512471746321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P00U ^ 2) = (q11EdgeS000G009082P00U * q11EdgeS000G009082P00U) := pow_two q11EdgeS000G009082P00U
  have hBridge8 : (q11EdgeS000G009082P00U ^ 2) = N3.frac (7265577065252583918736417468736512471746321) (1562665922017164178753632733461558025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7265577065252583918736417468736512471746321 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 1562665922017164178753632733461558025000000) * (1562665922017164178753632733461558025000000 : Int) = (7266012109528648029487042468736512471746321 : Int) * 1562665922017164178753632733461558025000000 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082P00U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (7266012109528648029487042468736512471746321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082P00LogArgument = N3.frac (7266012109528648029487042468736512471746321) (1562665922017164178753632733461558025000000) := rfl
  have hInt23 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7266012109528648029487042468736512471746321 : Int) * 1562665922017164178753632733461558025000000 = (7266012109528648029487042468736512471746321 : Int) * 1562665922017164178753632733461558025000000 := rfl
  have hBridge26 : ((q11EdgeS000G009082P00U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082P00AtanArgument_exact : q11EdgeS000G009082P00U / q11EdgeS000G009082Y = q11EdgeS000G009082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G009082P00U = N3.frac (2695473439908578271639) (1250066367045031805000) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6952571675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2695473439908578271639 : Int) * 250013273409006361 * (6952571675000000000 : Int) = (898491146636192757213 : Int) * 1250066367045031805000 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082P00U / q11EdgeS000G009082Y) = N3.frac (898491146636192757213) (6952571675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082P00AtanArgument = N3.frac (898491146636192757213) (6952571675000000000) := rfl
  have hInt10 : (6952571675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6952571675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898491146636192757213 : Int) * 6952571675000000000 = (898491146636192757213 : Int) * 6952571675000000000 := rfl
  have hBridge13 : (q11EdgeS000G009082P00U / q11EdgeS000G009082Y) = q11EdgeS000G009082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082P00LogK : Int := 2
def q11EdgeS000G009082P00LogDown : Rat := ((1278114645207 : Rat) / 1099511627776)
def q11EdgeS000G009082P00LogUp : Rat := ((159764330651 : Rat) / 137438953472)
def q11EdgeS000G009082P00LogY : Rat := ((178603017431 : Rat) / 2377626272983)
theorem q11EdgeS000G009082P00LogK_exact : logRed q11EdgeS000G009082P00LogArgument = q11EdgeS000G009082P00LogK := by
  have hBridge1 : q11EdgeS000G009082P00LogArgument = N3.frac (7266012109528648029487042468736512471746321) (1562665922017164178753632733461558025000000) := rfl
  have hInt2 : (1562665922017164178753632733461558025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (131612314038078104959919260014965996388081 : Int) * 7266012109528648029487042468736512471746321 + (-611964882634241583955477152644575830141140 : Int) * 1562665922017164178753632733461558025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082P00LogArgument.num = (7266012109528648029487042468736512471746321 : Int) ∧ q11EdgeS000G009082P00LogArgument.den = (1562665922017164178753632733461558025000000 : Nat) := N3.canonical hInt2 (131612314038078104959919260014965996388081) (-611964882634241583955477152644575830141140) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7266012109528648029487042468736512471746321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7266012109528648029487042468736512471746321 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7266012109528648029487042468736512471746321 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562665922017164178753632733461558025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562665922017164178753632733461558025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562665922017164178753632733461558025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250663688068656715014530933846232100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7266012109528648029487042468736512471746321 : Int) * 1 * (6250663688068656715014530933846232100000000 : Int) = (7266012109528648029487042468736512471746321 : Int) * 1562665922017164178753632733461558025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G009082P00LogArgument / pow2z (2 : Int)) = N3.frac (7266012109528648029487042468736512471746321) (6250663688068656715014530933846232100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6250663688068656715014530933846232100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250663688068656715014530933846232099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7266012109528648029487042468736512471746321 : Int) * 3 ≤ (4 : Int) * 6250663688068656715014530933846232100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3204618423688682771596996329175390984761037 rfl
  have hBridge42 : (q11EdgeS000G009082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6250663688068656715014530933846232100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250663688068656715014530933846232099999999 rfl
  have hInt45 : (2 : Int) * 6250663688068656715014530933846232100000000 ≤ (7266012109528648029487042468736512471746321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9296708952448630658432065538517073215238963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G009082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G009082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7266012109528648029487042468736512471746321 : Int) - (Nat.log2 1562665922017164178753632733461558025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G009082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G009082P00LogDown_exact : rdn (q11EdgeS000G009082P00LogArgument / pow2z q11EdgeS000G009082P00LogK) = q11EdgeS000G009082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G009082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P00LogArgument = N3.frac (7266012109528648029487042468736512471746321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250663688068656715014530933846232100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7266012109528648029487042468736512471746321 : Int) * 1 * (6250663688068656715014530933846232100000000 : Int) = (7266012109528648029487042468736512471746321 : Int) * 1562665922017164178753632733461558025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P00LogArgument / pow2z q11EdgeS000G009082P00LogK) = N3.frac (7266012109528648029487042468736512471746321) (6250663688068656715014530933846232100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250663688068656715014530933846232100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278114645207 : Int) * 6250663688068656715014530933846232100000000 ≤ (7266012109528648029487042468736512471746321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3822098637997596738121089469848067349412096 rfl
  have hInt18 : (7266012109528648029487042468736512471746321 : Int) * 1099511627776 < ((1278114645207 : Int)+1) * 6250663688068656715014530933846232100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2428565050071059976893441463998164750587903 rfl
  have hBridge19 : (rdn (q11EdgeS000G009082P00LogArgument / pow2z q11EdgeS000G009082P00LogK)) = N3.frac (1278114645207) 1099511627776 := root129_rdn_cert (1278114645207 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P00LogDown = N3.frac (1278114645207) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278114645207 : Int) * 1099511627776 = (1278114645207 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G009082P00LogArgument / pow2z q11EdgeS000G009082P00LogK)) = q11EdgeS000G009082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P00LogUp_exact : rup (q11EdgeS000G009082P00LogArgument / pow2z q11EdgeS000G009082P00LogK) = q11EdgeS000G009082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G009082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P00LogArgument = N3.frac (7266012109528648029487042468736512471746321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250663688068656715014530933846232100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7266012109528648029487042468736512471746321 : Int) * 1 * (6250663688068656715014530933846232100000000 : Int) = (7266012109528648029487042468736512471746321 : Int) * 1562665922017164178753632733461558025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P00LogArgument / pow2z q11EdgeS000G009082P00LogK) = N3.frac (7266012109528648029487042468736512471746321) (6250663688068656715014530933846232100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250663688068656715014530933846232100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278114645208 : Int)-1) * 6250663688068656715014530933846232100000000 < (7266012109528648029487042468736512471746321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3822098637997596738121089469848067349412095 rfl
  have hInt18 : (7266012109528648029487042468736512471746321 : Int) * 1099511627776 ≤ (1278114645208 : Int) * 6250663688068656715014530933846232100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2428565050071059976893441463998164750587904 rfl
  have hBridge19 : (rup (q11EdgeS000G009082P00LogArgument / pow2z q11EdgeS000G009082P00LogK)) = N3.frac (1278114645208) 1099511627776 := root129_rup_cert (1278114645208 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P00LogUp = N3.frac (159764330651) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278114645208 : Int) * 137438953472 = (159764330651 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G009082P00LogArgument / pow2z q11EdgeS000G009082P00LogK)) = q11EdgeS000G009082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P00LogY_exact : logCoordinate q11EdgeS000G009082P00LogDown = q11EdgeS000G009082P00LogY := by
  have hBridge1 : q11EdgeS000G009082P00LogDown = N3.frac (1278114645207) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1278114645207 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178603017431 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082P00LogDown - (1 : Rat)) = N3.frac (178603017431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1278114645207 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377626272983 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082P00LogDown + (1 : Rat)) = N3.frac (2377626272983) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178603017431 : Int) * 1099511627776 * (2377626272983 : Int) = (178603017431 : Int) * 1099511627776 * (2377626272983 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082P00LogDown - (1 : Rat)) / (q11EdgeS000G009082P00LogDown + (1 : Rat))) = N3.frac (178603017431) (2377626272983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082P00LogDown = ((q11EdgeS000G009082P00LogDown - (1 : Rat)) / (q11EdgeS000G009082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082P00LogDown = N3.frac (178603017431) (2377626272983) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082P00LogY = N3.frac (178603017431) (2377626272983) := rfl
  have hInt23 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178603017431 : Int) * 2377626272983 = (178603017431 : Int) * 2377626272983 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082P00LogDown = q11EdgeS000G009082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082P00LogH0 : Rat := ((20042783036307467665037172549066938913908356824765332741067843440603475214931279673624222430421826591919679893558300616621596972 : Rat) / 20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785)
def q11EdgeS000G009082P00LogH1 : Rat := ((1183598836741867882606027159214754881269766249171089205192329609321930701052304651441713493572684975267 : Rat) / 3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065)
def q11EdgeS000G009082P00LogH2 : Rat := ((125704083962982679542635742796926382994177083201272496351130187062055648368992 : Rat) / 625986237974851399592599094048097502525318270658605167911440658889465852486585)
def q11EdgeS000G009082P00LogH3 : Rat := ((3177753326772848987748267561416666876192979027350735 : Rat) / 22146627398402798892596278606088743333607629977652053)
def q11EdgeS000G009082P00LogH4 : Rat := ((62471264974288466401459028 : Rat) / 559657562703924092336110611)
def q11EdgeS000G009082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P00LogP1 : Rat := ((31899037835458089839761 : Rat) / 5653106693979031235718289)
def q11EdgeS000G009082P00LogP2 : Rat := ((1017548614827986737485940299016162258656537121 : Rat) / 31957615293510532312548742577328633959029769087521)
def q11EdgeS000G009082P00LogP3 : Rat := ((32458821763815919637857802332020940728950660087878121959894038268081 : Rat) / 180659808939351053273477372019652958881765734677808129267371041526541371569)
def q11EdgeS000G009082P00LogP4 : Rat := ((1035405183538354510963962828953894354144668670849270123680735546371559167103399427250968641 : Rat) / 1021289175248018266327417346436471942369471739041223164515705869053734004110410573649849832957925441)
def q11EdgeS000G009082P00LogP5 : Rat := ((33028429124719398313497166215259002723414724710907083115068691657076475637332390010822105585805307636487725934801 : Rat) / 5773456673082895999630559065529133348259747219983627812214128868597646114771498861260383413495313937973795047205664942090449)
def q11EdgeS000G009082P00LogP6 : Rat := ((1053575110295170008365981550923348932713649923340016195302633206546173067529419727712618620425521002643814572518669814206151274023422561 : Rat) / 32637966566002826740348788328821475387880744902823870820805172443901037483739986982966778793650497722339540053071928947542879371188482631763721521761)
theorem q11EdgeS000G009082P00LogH6_exact : hsum (q11EdgeS000G009082P00LogY ^ 2) 6 0 = q11EdgeS000G009082P00LogH6 := by
  have hBridge1 : q11EdgeS000G009082P00LogY = N3.frac (178603017431) (2377626272983) := rfl
  have hInt2 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178603017431 : Int) * (178603017431 : Int) * (5653106693979031235718289 : Int) = (31899037835458089839761 : Int) * 2377626272983 * 2377626272983 := rfl
  have hBridge6 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) = N3.frac (31899037835458089839761) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P00LogY ^ 2) = (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) := pow_two q11EdgeS000G009082P00LogY
  have hBridge8 : (q11EdgeS000G009082P00LogY ^ 2) = N3.frac (31899037835458089839761) (5653106693979031235718289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082P00LogH5_exact : hsum (q11EdgeS000G009082P00LogY ^ 2) 5 1 = q11EdgeS000G009082P00LogH5 := by
  have hBridge1 : q11EdgeS000G009082P00LogY = N3.frac (178603017431) (2377626272983) := rfl
  have hInt2 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178603017431 : Int) * (178603017431 : Int) * (5653106693979031235718289 : Int) = (31899037835458089839761 : Int) * 2377626272983 * 2377626272983 := rfl
  have hBridge6 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) = N3.frac (31899037835458089839761) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P00LogY ^ 2) = (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) := pow_two q11EdgeS000G009082P00LogY
  have hBridge8 : (q11EdgeS000G009082P00LogY ^ 2) = N3.frac (31899037835458089839761) (5653106693979031235718289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31899037835458089839761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5653106693979031235718289 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH6)) = q11EdgeS000G009082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P00LogY ^ 2) 5 0 q11EdgeS000G009082P00LogH6 q11EdgeS000G009082P00LogH5 q11EdgeS000G009082P00LogH6_exact hBridge32
theorem q11EdgeS000G009082P00LogH4_exact : hsum (q11EdgeS000G009082P00LogY ^ 2) 4 2 = q11EdgeS000G009082P00LogH4 := by
  have hBridge1 : q11EdgeS000G009082P00LogY = N3.frac (178603017431) (2377626272983) := rfl
  have hInt2 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178603017431 : Int) * (178603017431 : Int) * (5653106693979031235718289 : Int) = (31899037835458089839761 : Int) * 2377626272983 * 2377626272983 := rfl
  have hBridge6 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) = N3.frac (31899037835458089839761) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P00LogY ^ 2) = (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) := pow_two q11EdgeS000G009082P00LogY
  have hBridge8 : (q11EdgeS000G009082P00LogY ^ 2) = N3.frac (31899037835458089839761) (5653106693979031235718289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P00LogH4 = N3.frac (62471264974288466401459028) (559657562703924092336110611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62184173633769343592901179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31899037835458089839761 : Int) * (1 : Int) * (62184173633769343592901179 : Int) = (31899037835458089839761 : Int) * 5653106693979031235718289 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH5) = N3.frac (31899037835458089839761) (62184173633769343592901179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62184173633769343592901179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559657562703924092336110611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62184173633769343592901179 + (31899037835458089839761 : Int) * 9) * (559657562703924092336110611 : Int) = (62471264974288466401459028 : Int) * 9 * 62184173633769343592901179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH5)) = N3.frac (62471264974288466401459028) (559657562703924092336110611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559657562703924092336110611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559657562703924092336110611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62471264974288466401459028 : Int) * 559657562703924092336110611 = (62471264974288466401459028 : Int) * 559657562703924092336110611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH5)) = q11EdgeS000G009082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P00LogY ^ 2) 4 1 q11EdgeS000G009082P00LogH5 q11EdgeS000G009082P00LogH4 q11EdgeS000G009082P00LogH5_exact hBridge32
theorem q11EdgeS000G009082P00LogH3_exact : hsum (q11EdgeS000G009082P00LogY ^ 2) 3 3 = q11EdgeS000G009082P00LogH3 := by
  have hBridge1 : q11EdgeS000G009082P00LogY = N3.frac (178603017431) (2377626272983) := rfl
  have hInt2 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178603017431 : Int) * (178603017431 : Int) * (5653106693979031235718289 : Int) = (31899037835458089839761 : Int) * 2377626272983 * 2377626272983 := rfl
  have hBridge6 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) = N3.frac (31899037835458089839761) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P00LogY ^ 2) = (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) := pow_two q11EdgeS000G009082P00LogY
  have hBridge8 : (q11EdgeS000G009082P00LogY ^ 2) = N3.frac (31899037835458089839761) (5653106693979031235718289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P00LogH3 = N3.frac (3177753326772848987748267561416666876192979027350735) (22146627398402798892596278606088743333607629977652053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P00LogH4 = N3.frac (62471264974288466401459028) (559657562703924092336110611) := rfl
  have hInt19 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559657562703924092336110611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3163803914057542698942325515155534761943947139664579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31899037835458089839761 : Int) * (62471264974288466401459028 : Int) * (3163803914057542698942325515155534761943947139664579 : Int) = (1992773245043755543706006608733159178433126812308 : Int) * 5653106693979031235718289 * 559657562703924092336110611 := rfl
  have hBridge23 : ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH4) = N3.frac (1992773245043755543706006608733159178433126812308) (3163803914057542698942325515155534761943947139664579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3163803914057542698942325515155534761943947139664579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22146627398402798892596278606088743333607629977652053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3163803914057542698942325515155534761943947139664579 + (1992773245043755543706006608733159178433126812308 : Int) * 7) * (22146627398402798892596278606088743333607629977652053 : Int) = (3177753326772848987748267561416666876192979027350735 : Int) * 7 * 3163803914057542698942325515155534761943947139664579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH4)) = N3.frac (3177753326772848987748267561416666876192979027350735) (22146627398402798892596278606088743333607629977652053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22146627398402798892596278606088743333607629977652053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22146627398402798892596278606088743333607629977652053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3177753326772848987748267561416666876192979027350735 : Int) * 22146627398402798892596278606088743333607629977652053 = (3177753326772848987748267561416666876192979027350735 : Int) * 22146627398402798892596278606088743333607629977652053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH4)) = q11EdgeS000G009082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P00LogY ^ 2) 3 2 q11EdgeS000G009082P00LogH4 q11EdgeS000G009082P00LogH3 q11EdgeS000G009082P00LogH4_exact hBridge32
theorem q11EdgeS000G009082P00LogH2_exact : hsum (q11EdgeS000G009082P00LogY ^ 2) 2 4 = q11EdgeS000G009082P00LogH2 := by
  have hBridge1 : q11EdgeS000G009082P00LogY = N3.frac (178603017431) (2377626272983) := rfl
  have hInt2 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178603017431 : Int) * (178603017431 : Int) * (5653106693979031235718289 : Int) = (31899037835458089839761 : Int) * 2377626272983 * 2377626272983 := rfl
  have hBridge6 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) = N3.frac (31899037835458089839761) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P00LogY ^ 2) = (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) := pow_two q11EdgeS000G009082P00LogY
  have hBridge8 : (q11EdgeS000G009082P00LogY ^ 2) = N3.frac (31899037835458089839761) (5653106693979031235718289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P00LogH2 = N3.frac (125704083962982679542635742796926382994177083201272496351130187062055648368992) (625986237974851399592599094048097502525318270658605167911440658889465852486585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P00LogH3 = N3.frac (3177753326772848987748267561416666876192979027350735) (22146627398402798892596278606088743333607629977652053) := rfl
  have hInt19 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22146627398402798892596278606088743333607629977652053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125197247594970279918519818809619500505063654131721033582288131777893170497317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31899037835458089839761 : Int) * (3177753326772848987748267561416666876192979027350735 : Int) * (125197247594970279918519818809619500505063654131721033582288131777893170497317 : Int) = (101367273602479924823184797461376497822685813910292553768411056832495574335 : Int) * 5653106693979031235718289 * 22146627398402798892596278606088743333607629977652053 := rfl
  have hBridge23 : ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH3) = N3.frac (101367273602479924823184797461376497822685813910292553768411056832495574335) (125197247594970279918519818809619500505063654131721033582288131777893170497317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125197247594970279918519818809619500505063654131721033582288131777893170497317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (625986237974851399592599094048097502525318270658605167911440658889465852486585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125197247594970279918519818809619500505063654131721033582288131777893170497317 + (101367273602479924823184797461376497822685813910292553768411056832495574335 : Int) * 5) * (625986237974851399592599094048097502525318270658605167911440658889465852486585 : Int) = (125704083962982679542635742796926382994177083201272496351130187062055648368992 : Int) * 5 * 125197247594970279918519818809619500505063654131721033582288131777893170497317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH3)) = N3.frac (125704083962982679542635742796926382994177083201272496351130187062055648368992) (625986237974851399592599094048097502525318270658605167911440658889465852486585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (625986237974851399592599094048097502525318270658605167911440658889465852486585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (625986237974851399592599094048097502525318270658605167911440658889465852486585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125704083962982679542635742796926382994177083201272496351130187062055648368992 : Int) * 625986237974851399592599094048097502525318270658605167911440658889465852486585 = (125704083962982679542635742796926382994177083201272496351130187062055648368992 : Int) * 625986237974851399592599094048097502525318270658605167911440658889465852486585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH3)) = q11EdgeS000G009082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P00LogY ^ 2) 2 3 q11EdgeS000G009082P00LogH3 q11EdgeS000G009082P00LogH2 q11EdgeS000G009082P00LogH3_exact hBridge32
theorem q11EdgeS000G009082P00LogH1_exact : hsum (q11EdgeS000G009082P00LogY ^ 2) 1 5 = q11EdgeS000G009082P00LogH1 := by
  have hBridge1 : q11EdgeS000G009082P00LogY = N3.frac (178603017431) (2377626272983) := rfl
  have hInt2 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178603017431 : Int) * (178603017431 : Int) * (5653106693979031235718289 : Int) = (31899037835458089839761 : Int) * 2377626272983 * 2377626272983 := rfl
  have hBridge6 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) = N3.frac (31899037835458089839761) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P00LogY ^ 2) = (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) := pow_two q11EdgeS000G009082P00LogY
  have hBridge8 : (q11EdgeS000G009082P00LogY ^ 2) = N3.frac (31899037835458089839761) (5653106693979031235718289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P00LogH1 = N3.frac (1183598836741867882606027159214754881269766249171089205192329609321930701052304651441713493572684975267) (3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P00LogH2 = N3.frac (125704083962982679542635742796926382994177083201272496351130187062055648368992) (625986237974851399592599094048097502525318270658605167911440658889465852486585) := rfl
  have hInt19 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (625986237974851399592599094048097502525318270658605167911440658889465852486585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31899037835458089839761 : Int) * (125704083962982679542635742796926382994177083201272496351130187062055648368992 : Int) * (3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065 : Int) = (4009839330406784997860124080629787833026390578476450176689330564867926304780438876136936506281090912 : Int) * 5653106693979031235718289 * 625986237974851399592599094048097502525318270658605167911440658889465852486585 := rfl
  have hBridge23 : ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH2) = N3.frac (4009839330406784997860124080629787833026390578476450176689330564867926304780438876136936506281090912) (3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065 + (4009839330406784997860124080629787833026390578476450176689330564867926304780438876136936506281090912 : Int) * 3) * (3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065 : Int) = (1183598836741867882606027159214754881269766249171089205192329609321930701052304651441713493572684975267 : Int) * 3 * 3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH2)) = N3.frac (1183598836741867882606027159214754881269766249171089205192329609321930701052304651441713493572684975267) (3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1183598836741867882606027159214754881269766249171089205192329609321930701052304651441713493572684975267 : Int) * 3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065 = (1183598836741867882606027159214754881269766249171089205192329609321930701052304651441713493572684975267 : Int) * 3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH2)) = q11EdgeS000G009082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P00LogY ^ 2) 1 4 q11EdgeS000G009082P00LogH2 q11EdgeS000G009082P00LogH1 q11EdgeS000G009082P00LogH2_exact hBridge32
theorem q11EdgeS000G009082P00LogH0_exact : hsum (q11EdgeS000G009082P00LogY ^ 2) 0 6 = q11EdgeS000G009082P00LogH0 := by
  have hBridge1 : q11EdgeS000G009082P00LogY = N3.frac (178603017431) (2377626272983) := rfl
  have hInt2 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178603017431 : Int) * (178603017431 : Int) * (5653106693979031235718289 : Int) = (31899037835458089839761 : Int) * 2377626272983 * 2377626272983 := rfl
  have hBridge6 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) = N3.frac (31899037835458089839761) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P00LogY ^ 2) = (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) := pow_two q11EdgeS000G009082P00LogY
  have hBridge8 : (q11EdgeS000G009082P00LogY ^ 2) = N3.frac (31899037835458089839761) (5653106693979031235718289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P00LogH0 = N3.frac (20042783036307467665037172549066938913908356824765332741067843440603475214931279673624222430421826591919679893558300616621596972) (20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P00LogH1 = N3.frac (1183598836741867882606027159214754881269766249171089205192329609321930701052304651441713493572684975267) (3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065) := rfl
  have hInt19 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31899037835458089839761 : Int) * (1183598836741867882606027159214754881269766249171089205192329609321930701052304651441713493572684975267 : Int) * (20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785 : Int) = (37755664075233026317285387008491862188332707522062371745886910912631427248036119356993902660563796840480054990671592278191187 : Int) * 5653106693979031235718289 * 3538766992234383292824501105402375280310219575777838265046920836271188324242572637696729671199211653065 := rfl
  have hBridge23 : ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH1) = N3.frac (37755664075233026317285387008491862188332707522062371745886910912631427248036119356993902660563796840480054990671592278191187) (20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785 + (37755664075233026317285387008491862188332707522062371745886910912631427248036119356993902660563796840480054990671592278191187 : Int) * 1) * (20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785 : Int) = (20042783036307467665037172549066938913908356824765332741067843440603475214931279673624222430421826591919679893558300616621596972 : Int) * 1 * 20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH1)) = N3.frac (20042783036307467665037172549066938913908356824765332741067843440603475214931279673624222430421826591919679893558300616621596972) (20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20042783036307467665037172549066938913908356824765332741067843440603475214931279673624222430421826591919679893558300616621596972 : Int) * 20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785 = (20042783036307467665037172549066938913908356824765332741067843440603475214931279673624222430421826591919679893558300616621596972 : Int) * 20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P00LogY ^ 2) * q11EdgeS000G009082P00LogH1)) = q11EdgeS000G009082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P00LogY ^ 2) 0 5 q11EdgeS000G009082P00LogH1 q11EdgeS000G009082P00LogH0 q11EdgeS000G009082P00LogH1_exact hBridge32
theorem q11EdgeS000G009082P00LogP0_exact : (q11EdgeS000G009082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P00LogP0 := by
  have hBridge1 : q11EdgeS000G009082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082P00LogP1_exact : (q11EdgeS000G009082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P00LogP1 := by
  have hBridge1 : q11EdgeS000G009082P00LogP1 = N3.frac (31899037835458089839761) (5653106693979031235718289) := rfl
  have hBridge2 : q11EdgeS000G009082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P00LogY = N3.frac (178603017431) (2377626272983) := rfl
  have hInt4 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178603017431 : Int) * (178603017431 : Int) * (5653106693979031235718289 : Int) = (31899037835458089839761 : Int) * 2377626272983 * 2377626272983 := rfl
  have hBridge8 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) = N3.frac (31899037835458089839761) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P00LogY ^ 2) = (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) := pow_two q11EdgeS000G009082P00LogY
  have hBridge10 : (q11EdgeS000G009082P00LogY ^ 2) = N3.frac (31899037835458089839761) (5653106693979031235718289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31899037835458089839761 : Int) * (5653106693979031235718289 : Int) = (31899037835458089839761 : Int) * 1 * 5653106693979031235718289 := rfl
  have hBridge15 : (q11EdgeS000G009082P00LogP0 * (q11EdgeS000G009082P00LogY ^ 2)) = N3.frac (31899037835458089839761) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31899037835458089839761 : Int) * 5653106693979031235718289 = (31899037835458089839761 : Int) * 5653106693979031235718289 := rfl
  have hBridge19 : (q11EdgeS000G009082P00LogP0 * (q11EdgeS000G009082P00LogY ^ 2)) = q11EdgeS000G009082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P00LogY ^ 2) 0 q11EdgeS000G009082P00LogP0 q11EdgeS000G009082P00LogP1 q11EdgeS000G009082P00LogP0_exact hBridge19
theorem q11EdgeS000G009082P00LogP2_exact : (q11EdgeS000G009082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P00LogP2 := by
  have hBridge1 : q11EdgeS000G009082P00LogP2 = N3.frac (1017548614827986737485940299016162258656537121) (31957615293510532312548742577328633959029769087521) := rfl
  have hBridge2 : q11EdgeS000G009082P00LogP1 = N3.frac (31899037835458089839761) (5653106693979031235718289) := rfl
  have hBridge3 : q11EdgeS000G009082P00LogY = N3.frac (178603017431) (2377626272983) := rfl
  have hInt4 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178603017431 : Int) * (178603017431 : Int) * (5653106693979031235718289 : Int) = (31899037835458089839761 : Int) * 2377626272983 * 2377626272983 := rfl
  have hBridge8 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) = N3.frac (31899037835458089839761) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P00LogY ^ 2) = (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) := pow_two q11EdgeS000G009082P00LogY
  have hBridge10 : (q11EdgeS000G009082P00LogY ^ 2) = N3.frac (31899037835458089839761) (5653106693979031235718289) := hBridge9.trans hBridge8
  have hInt11 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31957615293510532312548742577328633959029769087521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31899037835458089839761 : Int) * (31899037835458089839761 : Int) * (31957615293510532312548742577328633959029769087521 : Int) = (1017548614827986737485940299016162258656537121 : Int) * 5653106693979031235718289 * 5653106693979031235718289 := rfl
  have hBridge15 : (q11EdgeS000G009082P00LogP1 * (q11EdgeS000G009082P00LogY ^ 2)) = N3.frac (1017548614827986737485940299016162258656537121) (31957615293510532312548742577328633959029769087521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31957615293510532312548742577328633959029769087521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31957615293510532312548742577328633959029769087521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017548614827986737485940299016162258656537121 : Int) * 31957615293510532312548742577328633959029769087521 = (1017548614827986737485940299016162258656537121 : Int) * 31957615293510532312548742577328633959029769087521 := rfl
  have hBridge19 : (q11EdgeS000G009082P00LogP1 * (q11EdgeS000G009082P00LogY ^ 2)) = q11EdgeS000G009082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P00LogY ^ 2) 1 q11EdgeS000G009082P00LogP1 q11EdgeS000G009082P00LogP2 q11EdgeS000G009082P00LogP1_exact hBridge19
theorem q11EdgeS000G009082P00LogP3_exact : (q11EdgeS000G009082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P00LogP3 := by
  have hBridge1 : q11EdgeS000G009082P00LogP3 = N3.frac (32458821763815919637857802332020940728950660087878121959894038268081) (180659808939351053273477372019652958881765734677808129267371041526541371569) := rfl
  have hBridge2 : q11EdgeS000G009082P00LogP2 = N3.frac (1017548614827986737485940299016162258656537121) (31957615293510532312548742577328633959029769087521) := rfl
  have hBridge3 : q11EdgeS000G009082P00LogY = N3.frac (178603017431) (2377626272983) := rfl
  have hInt4 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178603017431 : Int) * (178603017431 : Int) * (5653106693979031235718289 : Int) = (31899037835458089839761 : Int) * 2377626272983 * 2377626272983 := rfl
  have hBridge8 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) = N3.frac (31899037835458089839761) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P00LogY ^ 2) = (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) := pow_two q11EdgeS000G009082P00LogY
  have hBridge10 : (q11EdgeS000G009082P00LogY ^ 2) = N3.frac (31899037835458089839761) (5653106693979031235718289) := hBridge9.trans hBridge8
  have hInt11 : (31957615293510532312548742577328633959029769087521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180659808939351053273477372019652958881765734677808129267371041526541371569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1017548614827986737485940299016162258656537121 : Int) * (31899037835458089839761 : Int) * (180659808939351053273477372019652958881765734677808129267371041526541371569 : Int) = (32458821763815919637857802332020940728950660087878121959894038268081 : Int) * 31957615293510532312548742577328633959029769087521 * 5653106693979031235718289 := rfl
  have hBridge15 : (q11EdgeS000G009082P00LogP2 * (q11EdgeS000G009082P00LogY ^ 2)) = N3.frac (32458821763815919637857802332020940728950660087878121959894038268081) (180659808939351053273477372019652958881765734677808129267371041526541371569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180659808939351053273477372019652958881765734677808129267371041526541371569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180659808939351053273477372019652958881765734677808129267371041526541371569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32458821763815919637857802332020940728950660087878121959894038268081 : Int) * 180659808939351053273477372019652958881765734677808129267371041526541371569 = (32458821763815919637857802332020940728950660087878121959894038268081 : Int) * 180659808939351053273477372019652958881765734677808129267371041526541371569 := rfl
  have hBridge19 : (q11EdgeS000G009082P00LogP2 * (q11EdgeS000G009082P00LogY ^ 2)) = q11EdgeS000G009082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P00LogY ^ 2) 2 q11EdgeS000G009082P00LogP2 q11EdgeS000G009082P00LogP3 q11EdgeS000G009082P00LogP2_exact hBridge19
theorem q11EdgeS000G009082P00LogP4_exact : (q11EdgeS000G009082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P00LogP4 := by
  have hBridge1 : q11EdgeS000G009082P00LogP4 = N3.frac (1035405183538354510963962828953894354144668670849270123680735546371559167103399427250968641) (1021289175248018266327417346436471942369471739041223164515705869053734004110410573649849832957925441) := rfl
  have hBridge2 : q11EdgeS000G009082P00LogP3 = N3.frac (32458821763815919637857802332020940728950660087878121959894038268081) (180659808939351053273477372019652958881765734677808129267371041526541371569) := rfl
  have hBridge3 : q11EdgeS000G009082P00LogY = N3.frac (178603017431) (2377626272983) := rfl
  have hInt4 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178603017431 : Int) * (178603017431 : Int) * (5653106693979031235718289 : Int) = (31899037835458089839761 : Int) * 2377626272983 * 2377626272983 := rfl
  have hBridge8 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) = N3.frac (31899037835458089839761) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P00LogY ^ 2) = (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) := pow_two q11EdgeS000G009082P00LogY
  have hBridge10 : (q11EdgeS000G009082P00LogY ^ 2) = N3.frac (31899037835458089839761) (5653106693979031235718289) := hBridge9.trans hBridge8
  have hInt11 : (180659808939351053273477372019652958881765734677808129267371041526541371569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1021289175248018266327417346436471942369471739041223164515705869053734004110410573649849832957925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32458821763815919637857802332020940728950660087878121959894038268081 : Int) * (31899037835458089839761 : Int) * (1021289175248018266327417346436471942369471739041223164515705869053734004110410573649849832957925441 : Int) = (1035405183538354510963962828953894354144668670849270123680735546371559167103399427250968641 : Int) * 180659808939351053273477372019652958881765734677808129267371041526541371569 * 5653106693979031235718289 := rfl
  have hBridge15 : (q11EdgeS000G009082P00LogP3 * (q11EdgeS000G009082P00LogY ^ 2)) = N3.frac (1035405183538354510963962828953894354144668670849270123680735546371559167103399427250968641) (1021289175248018266327417346436471942369471739041223164515705869053734004110410573649849832957925441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1021289175248018266327417346436471942369471739041223164515705869053734004110410573649849832957925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1021289175248018266327417346436471942369471739041223164515705869053734004110410573649849832957925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1035405183538354510963962828953894354144668670849270123680735546371559167103399427250968641 : Int) * 1021289175248018266327417346436471942369471739041223164515705869053734004110410573649849832957925441 = (1035405183538354510963962828953894354144668670849270123680735546371559167103399427250968641 : Int) * 1021289175248018266327417346436471942369471739041223164515705869053734004110410573649849832957925441 := rfl
  have hBridge19 : (q11EdgeS000G009082P00LogP3 * (q11EdgeS000G009082P00LogY ^ 2)) = q11EdgeS000G009082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P00LogY ^ 2) 3 q11EdgeS000G009082P00LogP3 q11EdgeS000G009082P00LogP4 q11EdgeS000G009082P00LogP3_exact hBridge19
theorem q11EdgeS000G009082P00LogP5_exact : (q11EdgeS000G009082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P00LogP5 := by
  have hBridge1 : q11EdgeS000G009082P00LogP5 = N3.frac (33028429124719398313497166215259002723414724710907083115068691657076475637332390010822105585805307636487725934801) (5773456673082895999630559065529133348259747219983627812214128868597646114771498861260383413495313937973795047205664942090449) := rfl
  have hBridge2 : q11EdgeS000G009082P00LogP4 = N3.frac (1035405183538354510963962828953894354144668670849270123680735546371559167103399427250968641) (1021289175248018266327417346436471942369471739041223164515705869053734004110410573649849832957925441) := rfl
  have hBridge3 : q11EdgeS000G009082P00LogY = N3.frac (178603017431) (2377626272983) := rfl
  have hInt4 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178603017431 : Int) * (178603017431 : Int) * (5653106693979031235718289 : Int) = (31899037835458089839761 : Int) * 2377626272983 * 2377626272983 := rfl
  have hBridge8 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) = N3.frac (31899037835458089839761) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P00LogY ^ 2) = (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) := pow_two q11EdgeS000G009082P00LogY
  have hBridge10 : (q11EdgeS000G009082P00LogY ^ 2) = N3.frac (31899037835458089839761) (5653106693979031235718289) := hBridge9.trans hBridge8
  have hInt11 : (1021289175248018266327417346436471942369471739041223164515705869053734004110410573649849832957925441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5773456673082895999630559065529133348259747219983627812214128868597646114771498861260383413495313937973795047205664942090449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1035405183538354510963962828953894354144668670849270123680735546371559167103399427250968641 : Int) * (31899037835458089839761 : Int) * (5773456673082895999630559065529133348259747219983627812214128868597646114771498861260383413495313937973795047205664942090449 : Int) = (33028429124719398313497166215259002723414724710907083115068691657076475637332390010822105585805307636487725934801 : Int) * 1021289175248018266327417346436471942369471739041223164515705869053734004110410573649849832957925441 * 5653106693979031235718289 := rfl
  have hBridge15 : (q11EdgeS000G009082P00LogP4 * (q11EdgeS000G009082P00LogY ^ 2)) = N3.frac (33028429124719398313497166215259002723414724710907083115068691657076475637332390010822105585805307636487725934801) (5773456673082895999630559065529133348259747219983627812214128868597646114771498861260383413495313937973795047205664942090449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5773456673082895999630559065529133348259747219983627812214128868597646114771498861260383413495313937973795047205664942090449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5773456673082895999630559065529133348259747219983627812214128868597646114771498861260383413495313937973795047205664942090449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33028429124719398313497166215259002723414724710907083115068691657076475637332390010822105585805307636487725934801 : Int) * 5773456673082895999630559065529133348259747219983627812214128868597646114771498861260383413495313937973795047205664942090449 = (33028429124719398313497166215259002723414724710907083115068691657076475637332390010822105585805307636487725934801 : Int) * 5773456673082895999630559065529133348259747219983627812214128868597646114771498861260383413495313937973795047205664942090449 := rfl
  have hBridge19 : (q11EdgeS000G009082P00LogP4 * (q11EdgeS000G009082P00LogY ^ 2)) = q11EdgeS000G009082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P00LogY ^ 2) 4 q11EdgeS000G009082P00LogP4 q11EdgeS000G009082P00LogP5 q11EdgeS000G009082P00LogP4_exact hBridge19
theorem q11EdgeS000G009082P00LogP6_exact : (q11EdgeS000G009082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P00LogP6 := by
  have hBridge1 : q11EdgeS000G009082P00LogP6 = N3.frac (1053575110295170008365981550923348932713649923340016195302633206546173067529419727712618620425521002643814572518669814206151274023422561) (32637966566002826740348788328821475387880744902823870820805172443901037483739986982966778793650497722339540053071928947542879371188482631763721521761) := rfl
  have hBridge2 : q11EdgeS000G009082P00LogP5 = N3.frac (33028429124719398313497166215259002723414724710907083115068691657076475637332390010822105585805307636487725934801) (5773456673082895999630559065529133348259747219983627812214128868597646114771498861260383413495313937973795047205664942090449) := rfl
  have hBridge3 : q11EdgeS000G009082P00LogY = N3.frac (178603017431) (2377626272983) := rfl
  have hInt4 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178603017431 : Int) * (178603017431 : Int) * (5653106693979031235718289 : Int) = (31899037835458089839761 : Int) * 2377626272983 * 2377626272983 := rfl
  have hBridge8 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) = N3.frac (31899037835458089839761) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P00LogY ^ 2) = (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) := pow_two q11EdgeS000G009082P00LogY
  have hBridge10 : (q11EdgeS000G009082P00LogY ^ 2) = N3.frac (31899037835458089839761) (5653106693979031235718289) := hBridge9.trans hBridge8
  have hInt11 : (5773456673082895999630559065529133348259747219983627812214128868597646114771498861260383413495313937973795047205664942090449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32637966566002826740348788328821475387880744902823870820805172443901037483739986982966778793650497722339540053071928947542879371188482631763721521761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33028429124719398313497166215259002723414724710907083115068691657076475637332390010822105585805307636487725934801 : Int) * (31899037835458089839761 : Int) * (32637966566002826740348788328821475387880744902823870820805172443901037483739986982966778793650497722339540053071928947542879371188482631763721521761 : Int) = (1053575110295170008365981550923348932713649923340016195302633206546173067529419727712618620425521002643814572518669814206151274023422561 : Int) * 5773456673082895999630559065529133348259747219983627812214128868597646114771498861260383413495313937973795047205664942090449 * 5653106693979031235718289 := rfl
  have hBridge15 : (q11EdgeS000G009082P00LogP5 * (q11EdgeS000G009082P00LogY ^ 2)) = N3.frac (1053575110295170008365981550923348932713649923340016195302633206546173067529419727712618620425521002643814572518669814206151274023422561) (32637966566002826740348788328821475387880744902823870820805172443901037483739986982966778793650497722339540053071928947542879371188482631763721521761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32637966566002826740348788328821475387880744902823870820805172443901037483739986982966778793650497722339540053071928947542879371188482631763721521761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32637966566002826740348788328821475387880744902823870820805172443901037483739986982966778793650497722339540053071928947542879371188482631763721521761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1053575110295170008365981550923348932713649923340016195302633206546173067529419727712618620425521002643814572518669814206151274023422561 : Int) * 32637966566002826740348788328821475387880744902823870820805172443901037483739986982966778793650497722339540053071928947542879371188482631763721521761 = (1053575110295170008365981550923348932713649923340016195302633206546173067529419727712618620425521002643814572518669814206151274023422561 : Int) * 32637966566002826740348788328821475387880744902823870820805172443901037483739986982966778793650497722339540053071928947542879371188482631763721521761 := rfl
  have hBridge19 : (q11EdgeS000G009082P00LogP5 * (q11EdgeS000G009082P00LogY ^ 2)) = q11EdgeS000G009082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P00LogY ^ 2) 5 q11EdgeS000G009082P00LogP5 q11EdgeS000G009082P00LogP6 q11EdgeS000G009082P00LogP5_exact hBridge19
def q11EdgeS000G009082P00LogPositive : QI := ⟨((211218150903 : Rat) / 137438953472), ((844872603613 : Rat) / 549755813888)⟩
theorem q11EdgeS000G009082P00LogPositive_exact : logPos q11EdgeS000G009082P00LogArgument q11EdgeS000G009082P00LogK = q11EdgeS000G009082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082P00LogArgument q11EdgeS000G009082P00LogK q11EdgeS000G009082P00LogDown q11EdgeS000G009082P00LogUp q11EdgeS000G009082P00LogY q11EdgeS000G009082P00LogH0 q11EdgeS000G009082P00LogP6 q11EdgeS000G009082P00LogPositive
    q11EdgeS000G009082P00LogDown_exact q11EdgeS000G009082P00LogUp_exact q11EdgeS000G009082P00LogY_exact q11EdgeS000G009082P00LogH0_exact q11EdgeS000G009082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P00LogDown = N3.frac (1278114645207) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G009082P00LogUp = N3.frac (159764330651) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G009082P00LogY = N3.frac (178603017431) (2377626272983) := rfl
  have hBridge7 : q11EdgeS000G009082P00LogH0 = N3.frac (20042783036307467665037172549066938913908356824765332741067843440603475214931279673624222430421826591919679893558300616621596972) (20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785) := rfl
  have hBridge8 : q11EdgeS000G009082P00LogP6 = N3.frac (1053575110295170008365981550923348932713649923340016195302633206546173067529419727712618620425521002643814572518669814206151274023422561) (32637966566002826740348788328821475387880744902823870820805172443901037483739986982966778793650497722339540053071928947542879371188482631763721521761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1278114645207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278114645206 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377626272983 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377626272982 rfl
  have hInt15 : (0 : Int) * 2377626272983 ≤ (178603017431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178603017431 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G009082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47564478671963426269193118815247334389993925581471991552549161444478381496129769332093048670077745408265779184479407058340588475302351406655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178603017431 : Int) * (20042783036307467665037172549066938913908356824765332741067843440603475214931279673624222430421826591919679893558300616621596972 : Int) * (47564478671963426269193118815247334389993925581471991552549161444478381496129769332093048670077745408265779184479407058340588475302351406655 : Int) = (3579701527999373753254102998043957193626586462310130536037455051575681496971547815015442989684450679479489911781133389645205132321172818932 : Int) * 2377626272983 * 20005027372232234638719887162058447051720024117243270369321956529690843787683243554267228527761262795079199838567629024343405785 := rfl
  have hBridge21 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogH0) = N3.frac (3579701527999373753254102998043957193626586462310130536037455051575681496971547815015442989684450679479489911781133389645205132321172818932) (47564478671963426269193118815247334389993925581471991552549161444478381496129769332093048670077745408265779184479407058340588475302351406655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (47564478671963426269193118815247334389993925581471991552549161444478381496129769332093048670077745408265779184479407058340588475302351406655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47564478671963426269193118815247334389993925581471991552549161444478381496129769332093048670077745408265779184479407058340588475302351406655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3579701527999373753254102998043957193626586462310130536037455051575681496971547815015442989684450679479489911781133389645205132321172818932 : Int) * (47564478671963426269193118815247334389993925581471991552549161444478381496129769332093048670077745408265779184479407058340588475302351406655 : Int) = (7159403055998747506508205996087914387253172924620261072074910103151362993943095630030885979368901358958979823562266779290410264642345637864 : Int) * 1 * 47564478671963426269193118815247334389993925581471991552549161444478381496129769332093048670077745408265779184479407058340588475302351406655 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogH0)) = N3.frac (7159403055998747506508205996087914387253172924620261072074910103151362993943095630030885979368901358958979823562266779290410264642345637864) (47564478671963426269193118815247334389993925581471991552549161444478381496129769332093048670077745408265779184479407058340588475302351406655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32637966566002826740348788328821475387880744902823870820805172443901037483739986982966778793650497722339540053071928947542879371188482631763721521761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77600886804069064018498180259735773607258159790170894491756447212961037401751685714156236967252233724669090995639860443564965994899226590975404413654511560883063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178603017431 : Int) * (1053575110295170008365981550923348932713649923340016195302633206546173067529419727712618620425521002643814572518669814206151274023422561 : Int) * (77600886804069064018498180259735773607258159790170894491756447212961037401751685714156236967252233724669090995639860443564965994899226590975404413654511560883063 : Int) = (188171693788915996559297818766987303574351263389928726269458498908965571686299691733972097222514500272449811179883798399594767421828197164561660791 : Int) * 2377626272983 * 32637966566002826740348788328821475387880744902823870820805172443901037483739986982966778793650497722339540053071928947542879371188482631763721521761 := rfl
  have hBridge31 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogP6) = N3.frac (188171693788915996559297818766987303574351263389928726269458498908965571686299691733972097222514500272449811179883798399594767421828197164561660791) (77600886804069064018498180259735773607258159790170894491756447212961037401751685714156236967252233724669090995639860443564965994899226590975404413654511560883063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377626272983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178603017431 : Int) * (178603017431 : Int) * (5653106693979031235718289 : Int) = (31899037835458089839761 : Int) * 2377626272983 * 2377626272983 := rfl
  have hBridge36 : (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) = N3.frac (31899037835458089839761) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G009082P00LogY ^ 2) = (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogY) := pow_two q11EdgeS000G009082P00LogY
  have hBridge38 : (q11EdgeS000G009082P00LogY ^ 2) = N3.frac (31899037835458089839761) (5653106693979031235718289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5653106693979031235718289 - (31899037835458089839761 : Int) * 1) * (5653106693979031235718289 : Int) = (5621207656143573145878528 : Int) * 1 * 5653106693979031235718289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G009082P00LogY ^ 2)) = N3.frac (5621207656143573145878528) (5653106693979031235718289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77600886804069064018498180259735773607258159790170894491756447212961037401751685714156236967252233724669090995639860443564965994899226590975404413654511560883063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5653106693979031235718289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77163004811347332216850163111097351584620886092301386804720676374584195862311055573009902319996156717503207734314911331055906697661883386606409604634648328011776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5621207656143573145878528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (188171693788915996559297818766987303574351263389928726269458498908965571686299691733972097222514500272449811179883798399594767421828197164561660791 : Int) * 5653106693979031235718289 * (77163004811347332216850163111097351584620886092301386804720676374584195862311055573009902319996156717503207734314911331055906697661883386606409604634648328011776 : Int) = (188171693788915996559297818766987303574351263389928726269458498908965571686299691733972097222514500272449811179883798399594767421828197164561660791 : Int) * 77600886804069064018498180259735773607258159790170894491756447212961037401751685714156236967252233724669090995639860443564965994899226590975404413654511560883063 * (5621207656143573145878528 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogP6) / ((1 : Rat) - (q11EdgeS000G009082P00LogY ^ 2))) = N3.frac (188171693788915996559297818766987303574351263389928726269458498908965571686299691733972097222514500272449811179883798399594767421828197164561660791) (77163004811347332216850163111097351584620886092301386804720676374584195862311055573009902319996156717503207734314911331055906697661883386606409604634648328011776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77163004811347332216850163111097351584620886092301386804720676374584195862311055573009902319996156717503207734314911331055906697661883386606409604634648328011776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38581502405673666108425081555548675792310443046150693402360338187292097931155527786504951159998078358751603867157455665527953348830941693303204802317324164005888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (188171693788915996559297818766987303574351263389928726269458498908965571686299691733972097222514500272449811179883798399594767421828197164561660791 : Int) * (38581502405673666108425081555548675792310443046150693402360338187292097931155527786504951159998078358751603867157455665527953348830941693303204802317324164005888 : Int) = (188171693788915996559297818766987303574351263389928726269458498908965571686299691733972097222514500272449811179883798399594767421828197164561660791 : Int) * 1 * 77163004811347332216850163111097351584620886092301386804720676374584195862311055573009902319996156717503207734314911331055906697661883386606409604634648328011776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogP6) / ((1 : Rat) - (q11EdgeS000G009082P00LogY ^ 2)))) = N3.frac (188171693788915996559297818766987303574351263389928726269458498908965571686299691733972097222514500272449811179883798399594767421828197164561660791) (38581502405673666108425081555548675792310443046150693402360338187292097931155527786504951159998078358751603867157455665527953348830941693303204802317324164005888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G009082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G009082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G009082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G009082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((159764330651 : Int) * 1099511627776 - (1278114645207 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G009082P00LogUp - q11EdgeS000G009082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278114645207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1278114645207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1278114645207 : Int) = (1 : Int) * 1099511627776 * (1278114645207 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G009082P00LogUp - q11EdgeS000G009082P00LogDown) / q11EdgeS000G009082P00LogDown) = N3.frac (1) (1278114645207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (47564478671963426269193118815247334389993925581471991552549161444478381496129769332093048670077745408265779184479407058340588475302351406655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38581502405673666108425081555548675792310443046150693402360338187292097931155527786504951159998078358751603867157455665527953348830941693303204802317324164005888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7159403055998747506508205996087914387253172924620261072074910103151362993943095630030885979368901358958979823562266779290410264642345637864 : Int) * 38581502405673666108425081555548675792310443046150693402360338187292097931155527786504951159998078358751603867157455665527953348830941693303204802317324164005888 - (188171693788915996559297818766987303574351263389928726269458498908965571686299691733972097222514500272449811179883798399594767421828197164561660791 : Int) * 47564478671963426269193118815247334389993925581471991552549161444478381496129769332093048670077745408265779184479407058340588475302351406655) * (44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640 : Int) = (6707415211966091699919827921288182203563311665758893562605382431205466546536685645272726757634990100918240338275728661269022367255314398122086071626420963085350427 : Int) * 47564478671963426269193118815247334389993925581471991552549161444478381496129769332093048670077745408265779184479407058340588475302351406655 * 38581502405673666108425081555548675792310443046150693402360338187292097931155527786504951159998078358751603867157455665527953348830941693303204802317324164005888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogP6) / ((1 : Rat) - (q11EdgeS000G009082P00LogY ^ 2))))) = N3.frac (6707415211966091699919827921288182203563311665758893562605382431205466546536685645272726757634990100918240338275728661269022367255314398122086071626420963085350427) (44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G009082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4249728706221874652407738608995315603267532512503056610081309376365887938545669040051767214755800295291719671875654343956450092115377202583809046428347531264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6707415211966091699919827921288182203563311665758893562605382431205466546536685645272726757634990100918240338275728661269022367255314398122086071626420963085350427 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640) * (4249728706221874652407738608995315603267532512503056610081309376365887938545669040051767214755800295291719671875654343956450092115377202583809046428347531264000000000000000000000 : Int) = (6531043903437177544644792234673396235637050046723532759548605417032312243843936113775486347826452264922350160210109047015389353745242376088588347218369172074408058701552776523051 : Int) * 44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogP6) / ((1 : Rat) - (q11EdgeS000G009082P00LogY ^ 2))))) + ((q11EdgeS000G009082P00LogK : Rat) * L2.lo)) = N3.frac (6531043903437177544644792234673396235637050046723532759548605417032312243843936113775486347826452264922350160210109047015389353745242376088588347218369172074408058701552776523051) (4249728706221874652407738608995315603267532512503056610081309376365887938545669040051767214755800295291719671875654343956450092115377202583809046428347531264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (47564478671963426269193118815247334389993925581471991552549161444478381496129769332093048670077745408265779184479407058340588475302351406655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38581502405673666108425081555548675792310443046150693402360338187292097931155527786504951159998078358751603867157455665527953348830941693303204802317324164005888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7159403055998747506508205996087914387253172924620261072074910103151362993943095630030885979368901358958979823562266779290410264642345637864 : Int) * 38581502405673666108425081555548675792310443046150693402360338187292097931155527786504951159998078358751603867157455665527953348830941693303204802317324164005888 + (188171693788915996559297818766987303574351263389928726269458498908965571686299691733972097222514500272449811179883798399594767421828197164561660791 : Int) * 47564478671963426269193118815247334389993925581471991552549161444478381496129769332093048670077745408265779184479407058340588475302351406655) * (44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640 : Int) = (6707415211966526376532480317240234181524663406430150314023813166563148995669165355743322109922895576462824346771358020332847898829617462034830494761871100521777637 : Int) * 47564478671963426269193118815247334389993925581471991552549161444478381496129769332093048670077745408265779184479407058340588475302351406655 * 38581502405673666108425081555548675792310443046150693402360338187292097931155527786504951159998078358751603867157455665527953348830941693303204802317324164005888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogP6) / ((1 : Rat) - (q11EdgeS000G009082P00LogY ^ 2))))) = N3.frac (6707415211966526376532480317240234181524663406430150314023813166563148995669165355743322109922895576462824346771358020332847898829617462034830494761871100521777637) (44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278114645207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6707415211966526376532480317240234181524663406430150314023813166563148995669165355743322109922895576462824346771358020332847898829617462034830494761871100521777637 : Int) * 1278114645207 + (1 : Int) * 44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640) * (44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640 : Int) = (6707415212001391508111765211607686638078430585925608450772370817721879562297220185534023150537869597969712062663567631370423852596195704856090117674465502101277157 : Int) * 44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640 * 1278114645207 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogP6) / ((1 : Rat) - (q11EdgeS000G009082P00LogY ^ 2))))) + ((q11EdgeS000G009082P00LogUp - q11EdgeS000G009082P00LogDown) / q11EdgeS000G009082P00LogDown)) = N3.frac (6707415212001391508111765211607686638078430585925608450772370817721879562297220185534023150537869597969712062663567631370423852596195704856090117674465502101277157) (44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G009082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4249728706221874652407738608995315603267532512503056610081309376365887938545669040051767214755800295291719671875654343956450092115377202583809046428347531264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6707415212001391508111765211607686638078430585925608450772370817721879562297220185534023150537869597969712062663567631370423852596195704856090117674465502101277157 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640) * (4249728706221874652407738608995315603267532512503056610081309376365887938545669040051767214755800295291719671875654343956450092115377202583809046428347531264000000000000000000000 : Int) = (6531043903440543996697963445999672118665612674378565139580880188718200640824220511041296469279150854842231805562227971262188602466748020822148300744278978738632409925818162991829 : Int) * 44561635278553084355230969196658720540118561718304050879726190606322373110484634593413218589797780504358102466566861293684786117899737655765201546676509409426800640 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogP6) / ((1 : Rat) - (q11EdgeS000G009082P00LogY ^ 2))))) + ((q11EdgeS000G009082P00LogUp - q11EdgeS000G009082P00LogDown) / q11EdgeS000G009082P00LogDown)) + ((q11EdgeS000G009082P00LogK : Rat) * L2.hi)) = N3.frac (6531043903440543996697963445999672118665612674378565139580880188718200640824220511041296469279150854842231805562227971262188602466748020822148300744278978738632409925818162991829) (4249728706221874652407738608995315603267532512503056610081309376365887938545669040051767214755800295291719671875654343956450092115377202583809046428347531264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4249728706221874652407738608995315603267532512503056610081309376365887938545669040051767214755800295291719671875654343956450092115377202583809046428347531264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689745207224 : Int) * 4249728706221874652407738608995315603267532512503056610081309376365887938545669040051767214755800295291719671875654343956450092115377202583809046428347531264000000000000000000000 ≤ (6531043903437177544644792234673396235637050046723532759548605417032312243843936113775486347826452264922350160210109047015389353745242376088588347218369172074408058701552776523051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4069040813043175269055408278946460357133597361303269415297427655327522494241983319778768832267962411226550265067329925940187251913908243740633832053348563460454293632162595864576 rfl
  have hInt114 : (6531043903437177544644792234673396235637050046723532759548605417032312243843936113775486347826452264922350160210109047015389353745242376088588347218369172074408058701552776523051 : Int) * 1099511627776 < ((1689745207224 : Int)+1) * 4249728706221874652407738608995315603267532512503056610081309376365887938545669040051767214755800295291719671875654343956450092115377202583809046428347531264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180687893178699383352330330048855246133935151199787194783881721038365444303685720272998382487837884065169406808324418016262840201468958843175214374998967803545706367837404135423 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogP6) / ((1 : Rat) - (q11EdgeS000G009082P00LogY ^ 2))))) + ((q11EdgeS000G009082P00LogK : Rat) * L2.lo))) = N3.frac (1689745207224) 1099511627776 := root129_rdn_cert (1689745207224 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4249728706221874652407738608995315603267532512503056610081309376365887938545669040051767214755800295291719671875654343956450092115377202583809046428347531264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689745207226 : Int)-1) * 4249728706221874652407738608995315603267532512503056610081309376365887938545669040051767214755800295291719671875654343956450092115377202583809046428347531264000000000000000000000 < (6531043903440543996697963445999672118665612674378565139580880188718200640824220511041296469279150854842231805562227971262188602466748020822148300744278978738632409925818162991829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3520765283633436484822953658737812188410510816074086437666025411425415172842244669519886008221135422308253682523952301660295498367397357716826902367770111246027799731985977442303 rfl
  have hInt118 : (6531043903440543996697963445999672118665612674378565139580880188718200640824220511041296469279150854842231805562227971262188602466748020822148300744278978738632409925818162991829 : Int) * 1099511627776 ≤ (1689745207226 : Int) * 4249728706221874652407738608995315603267532512503056610081309376365887938545669040051767214755800295291719671875654343956450092115377202583809046428347531264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 728963422588438167584784950257503414857021696428970172415283964940472765703424370531881206534664872983465989351702042296154593747979844866982144060577420017972200268014022557696 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogP6) / ((1 : Rat) - (q11EdgeS000G009082P00LogY ^ 2))))) + ((q11EdgeS000G009082P00LogUp - q11EdgeS000G009082P00LogDown) / q11EdgeS000G009082P00LogDown)) + ((q11EdgeS000G009082P00LogK : Rat) * L2.hi))) = N3.frac (1689745207226) 1099511627776 := root129_rup_cert (1689745207226 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G009082P00LogPositive.lo = N3.frac (211218150903) (137438953472) := rfl
  have hBridge121 : q11EdgeS000G009082P00LogPositive.hi = N3.frac (844872603613) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689745207224 : Int) * 137438953472 = (211218150903 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogP6) / ((1 : Rat) - (q11EdgeS000G009082P00LogY ^ 2))))) + ((q11EdgeS000G009082P00LogK : Rat) * L2.lo))) = q11EdgeS000G009082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689745207226 : Int) * 549755813888 = (844872603613 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082P00LogY * q11EdgeS000G009082P00LogP6) / ((1 : Rat) - (q11EdgeS000G009082P00LogY ^ 2))))) + ((q11EdgeS000G009082P00LogUp - q11EdgeS000G009082P00LogDown) / q11EdgeS000G009082P00LogDown)) + ((q11EdgeS000G009082P00LogK : Rat) * L2.hi))) = q11EdgeS000G009082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G009082P00LogValue : QI := ⟨((211218150903 : Rat) / 137438953472), ((844872603613 : Rat) / 549755813888)⟩
theorem q11EdgeS000G009082P00LogValue_exact : logI q11EdgeS000G009082P00LogArgument = q11EdgeS000G009082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082P00LogArgument q11EdgeS000G009082P00LogK q11EdgeS000G009082P00LogPositive q11EdgeS000G009082P00LogValue q11EdgeS000G009082P00LogK_exact q11EdgeS000G009082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P00LogArgument = N3.frac (7266012109528648029487042468736512471746321) (1562665922017164178753632733461558025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562665922017164178753632733461558025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562665922017164178753632733461558024999999 rfl
  have hInt7 : (0 : Int) * 1562665922017164178753632733461558025000000 < (7266012109528648029487042468736512471746321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7266012109528648029487042468736512471746320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P00LogPositive.lo = N3.frac (211218150903) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G009082P00LogPositive.hi = N3.frac (844872603613) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G009082P00LogValue.lo = N3.frac (211218150903) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G009082P00LogValue.hi = N3.frac (844872603613) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (211218150903 : Int) * 137438953472 = (211218150903 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G009082P00LogPositive.lo = q11EdgeS000G009082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (844872603613 : Int) * 549755813888 = (844872603613 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G009082P00LogPositive.hi = q11EdgeS000G009082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082P00AtanMagnitude : Rat := ((898491146636192757213 : Rat) / 6952571675000000000)
def q11EdgeS000G009082P00AtanReduced : Rat := ((6952571675000000000 : Rat) / 898491146636192757213)
def q11EdgeS000G009082P00AtanRatio : Rat := ((6952571675000000000 : Rat) / 898491146636192757213)
def q11EdgeS000G009082P00AtanDown : Rat := ((4254039357 : Rat) / 549755813888)
def q11EdgeS000G009082P00AtanUp : Rat := ((8508078715 : Rat) / 1099511627776)
def q11EdgeS000G009082P00AtanIndex : Nat := 0
theorem q11EdgeS000G009082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082P00AtanArgument = q11EdgeS000G009082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082P00AtanArgument = N3.frac (898491146636192757213) (6952571675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6952571675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6952571674999999999 rfl
  have hInt5 : (0 : Int) * 6952571675000000000 ≤ (898491146636192757213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 898491146636192757213 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082P00AtanMagnitude = N3.frac (898491146636192757213) (6952571675000000000) := rfl
  have hInt8 : (6952571675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6952571675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (898491146636192757213 : Int) * 6952571675000000000 = (898491146636192757213 : Int) * 6952571675000000000 := rfl
  have hBridge11 : q11EdgeS000G009082P00AtanArgument = q11EdgeS000G009082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082P00AtanMagnitude = q11EdgeS000G009082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G009082P00AtanMagnitude = N3.frac (898491146636192757213) (6952571675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6952571675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6952571674999999999 rfl
  have hInt5 : (1 : Int) * 6952571675000000000 < (898491146636192757213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 891538574961192757212 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6952571675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (898491146636192757213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (898491146636192757213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6952571675000000000 * (898491146636192757213 : Int) = (6952571675000000000 : Int) * 1 * (898491146636192757213 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082P00AtanMagnitude) = N3.frac (6952571675000000000) (898491146636192757213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082P00AtanReduced = N3.frac (6952571675000000000) (898491146636192757213) := rfl
  have hInt14 : (898491146636192757213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (898491146636192757213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6952571675000000000 : Int) * 898491146636192757213 = (6952571675000000000 : Int) * 898491146636192757213 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082P00AtanMagnitude) = q11EdgeS000G009082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082P00AtanIndex_exact : atIdx q11EdgeS000G009082P00AtanReduced = q11EdgeS000G009082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G009082P00AtanReduced = N3.frac (6952571675000000000) (898491146636192757213) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (898491146636192757213 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898491146636192757212 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6952571675000000000 : Int) * 8 < (1 : Int) * 898491146636192757213 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 842870573236192757212 rfl
  have hBridge13 : q11EdgeS000G009082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082P00AtanIndex]
theorem q11EdgeS000G009082P00AtanRatio_exact : (q11EdgeS000G009082P00AtanReduced - (q11EdgeS000G009082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082P00AtanReduced * ((q11EdgeS000G009082P00AtanIndex : Rat) / 4)) = q11EdgeS000G009082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G009082P00AtanReduced = N3.frac (6952571675000000000) (898491146636192757213) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (898491146636192757213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (898491146636192757213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6952571675000000000 : Int) * 1 - (0 : Int) * 898491146636192757213) * (898491146636192757213 : Int) = (6952571675000000000 : Int) * 898491146636192757213 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082P00AtanReduced - ((q11EdgeS000G009082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (6952571675000000000) (898491146636192757213) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (898491146636192757213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6952571675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 898491146636192757213 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082P00AtanReduced * ((q11EdgeS000G009082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082P00AtanReduced * ((q11EdgeS000G009082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (898491146636192757213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (898491146636192757213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6952571675000000000 : Int) * 1 * (898491146636192757213 : Int) = (6952571675000000000 : Int) * 898491146636192757213 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P00AtanReduced - ((q11EdgeS000G009082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P00AtanReduced * ((q11EdgeS000G009082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6952571675000000000) (898491146636192757213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082P00AtanRatio = N3.frac (6952571675000000000) (898491146636192757213) := rfl
  have hInt35 : (898491146636192757213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (898491146636192757213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6952571675000000000 : Int) * 898491146636192757213 = (6952571675000000000 : Int) * 898491146636192757213 := rfl
  have hBridge38 : ((q11EdgeS000G009082P00AtanReduced - ((q11EdgeS000G009082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P00AtanReduced * ((q11EdgeS000G009082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082P00AtanDown_exact : rdn q11EdgeS000G009082P00AtanRatio = q11EdgeS000G009082P00AtanDown := by
  have hBridge1 : q11EdgeS000G009082P00AtanRatio = N3.frac (6952571675000000000) (898491146636192757213) := rfl
  have hInt2 : 0 < (898491146636192757213 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8508078714 : Int) * 898491146636192757213 ≤ (6952571675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195716545155104735918 rfl
  have hInt4 : (6952571675000000000 : Int) * 1099511627776 < ((8508078714 : Int)+1) * 898491146636192757213 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 702774601481088021294 rfl
  have hBridge5 : (rdn q11EdgeS000G009082P00AtanRatio) = N3.frac (8508078714) 1099511627776 := root129_rdn_cert (8508078714 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P00AtanDown = N3.frac (4254039357) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8508078714 : Int) * 549755813888 = (4254039357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082P00AtanRatio) = q11EdgeS000G009082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082P00AtanUp_exact : rup q11EdgeS000G009082P00AtanRatio = q11EdgeS000G009082P00AtanUp := by
  have hBridge1 : q11EdgeS000G009082P00AtanRatio = N3.frac (6952571675000000000) (898491146636192757213) := rfl
  have hInt2 : 0 < (898491146636192757213 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8508078715 : Int)-1) * 898491146636192757213 < (6952571675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195716545155104735917 rfl
  have hInt4 : (6952571675000000000 : Int) * 1099511627776 ≤ (8508078715 : Int) * 898491146636192757213 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 702774601481088021295 rfl
  have hBridge5 : (rup q11EdgeS000G009082P00AtanRatio) = N3.frac (8508078715) 1099511627776 := root129_rup_cert (8508078715 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P00AtanUp = N3.frac (8508078715) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8508078715 : Int) * 1099511627776 = (8508078715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082P00AtanRatio) = q11EdgeS000G009082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082P00AtanH0 : Rat := ((970846055724335655804430306475268117423780927458535590562278895275384805319981744768591325771201023634946488423656132453 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G009082P00AtanH1 : Rat := ((3212208850692328861913862428919325890799053444422601910300220207927447786947224047164161767015689 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G009082P00AtanH2 : Rat := ((2125646962061463230361697085700276835416650562509592069220684318600667093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G009082P00AtanH3 : Rat := ((1004735583880549836927377130892374659402842292535 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G009082P00AtanH4 : Rat := ((3324383132282572085680943 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G009082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P00AtanP1 : Rat := ((18096850850904973449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G009082P00AtanP2 : Rat := ((327496010719900061560345140243394955601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G009082P00AtanP3 : Rat := ((5926646460264407735318313209152629072350122943289438837849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G009082P00AtanP4 : Rat := ((107253637037448896037790913939793276225443146982894344324313362692012761271201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G009082P00AtanP5 : Rat := ((1940953072683810229920632402662186877413652505636815436824166792085076865413759610690462393342249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G009082P00AtanP6 : Rat := ((35125138264964633937111707358887496557080459188573806536898184919125804372562829124742962296792158180069379714946801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G009082P00AtanH6_exact : hsum (-q11EdgeS000G009082P00AtanDown ^ 2) 6 0 = q11EdgeS000G009082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G009082P00AtanDown = N3.frac (4254039357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4254039357 : Int) * (4254039357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18096850850904973449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P00AtanDown ^ 2) = (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) := pow_two q11EdgeS000G009082P00AtanDown
  have hBridge8 : (q11EdgeS000G009082P00AtanDown ^ 2) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P00AtanDown ^ 2)) = N3.frac (-18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082P00AtanH5_exact : hsum (-q11EdgeS000G009082P00AtanDown ^ 2) 5 1 = q11EdgeS000G009082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G009082P00AtanDown = N3.frac (4254039357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4254039357 : Int) * (4254039357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18096850850904973449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P00AtanDown ^ 2) = (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) := pow_two q11EdgeS000G009082P00AtanDown
  have hBridge8 : (q11EdgeS000G009082P00AtanDown ^ 2) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P00AtanDown ^ 2)) = N3.frac (-18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18096850850904973449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH6)) = q11EdgeS000G009082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P00AtanDown ^ 2) 5 0 q11EdgeS000G009082P00AtanH6 q11EdgeS000G009082P00AtanH5 q11EdgeS000G009082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_60e997a60ece54f8 : q11EdgeS000G009082P00AtanH4 = N3.frac (3324383132282572085680943) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P00AtanH4_exact : hsum (-q11EdgeS000G009082P00AtanDown ^ 2) 4 2 = q11EdgeS000G009082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G009082P00AtanDown = N3.frac (4254039357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4254039357 : Int) * (4254039357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18096850850904973449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P00AtanDown ^ 2) = (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) := pow_two q11EdgeS000G009082P00AtanDown
  have hBridge8 : (q11EdgeS000G009082P00AtanDown ^ 2) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P00AtanDown ^ 2)) = N3.frac (-18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P00AtanH4 = N3.frac (3324383132282572085680943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_60e997a60ece54f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18096850850904973449 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-18096850850904973449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH5) = N3.frac (-18096850850904973449) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-18096850850904973449 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324383132282572085680943 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH5)) = N3.frac (3324383132282572085680943) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324383132282572085680943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324383132282572085680943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH5)) = q11EdgeS000G009082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P00AtanDown ^ 2) 4 1 q11EdgeS000G009082P00AtanH5 q11EdgeS000G009082P00AtanH4 q11EdgeS000G009082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_10319ff90c7b660b : q11EdgeS000G009082P00AtanH3 = N3.frac (1004735583880549836927377130892374659402842292535) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P00AtanH3_exact : hsum (-q11EdgeS000G009082P00AtanDown ^ 2) 3 3 = q11EdgeS000G009082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G009082P00AtanDown = N3.frac (4254039357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4254039357 : Int) * (4254039357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18096850850904973449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P00AtanDown ^ 2) = (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) := pow_two q11EdgeS000G009082P00AtanDown
  have hBridge8 : (q11EdgeS000G009082P00AtanDown ^ 2) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P00AtanDown ^ 2)) = N3.frac (-18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P00AtanH3 = N3.frac (1004735583880549836927377130892374659402842292535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_10319ff90c7b660b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P00AtanH4 = N3.frac (3324383132282572085680943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_60e997a60ece54f8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18096850850904973449 : Int) * (3324383132282572085680943 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-6684540635131333950884514295702372944475823 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH4) = N3.frac (-6684540635131333950884514295702372944475823) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-6684540635131333950884514295702372944475823 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004735583880549836927377130892374659402842292535 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH4)) = N3.frac (1004735583880549836927377130892374659402842292535) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004735583880549836927377130892374659402842292535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004735583880549836927377130892374659402842292535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH4)) = q11EdgeS000G009082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P00AtanDown ^ 2) 3 2 q11EdgeS000G009082P00AtanH4 q11EdgeS000G009082P00AtanH3 q11EdgeS000G009082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7c877edddcefb8b9 : q11EdgeS000G009082P00AtanH2 = N3.frac (2125646962061463230361697085700276835416650562509592069220684318600667093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P00AtanH2_exact : hsum (-q11EdgeS000G009082P00AtanDown ^ 2) 2 4 = q11EdgeS000G009082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G009082P00AtanDown = N3.frac (4254039357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4254039357 : Int) * (4254039357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18096850850904973449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P00AtanDown ^ 2) = (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) := pow_two q11EdgeS000G009082P00AtanDown
  have hBridge8 : (q11EdgeS000G009082P00AtanDown ^ 2) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P00AtanDown ^ 2)) = N3.frac (-18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P00AtanH2 = N3.frac (2125646962061463230361697085700276835416650562509592069220684318600667093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7c877edddcefb8b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P00AtanH3 = N3.frac (1004735583880549836927377130892374659402842292535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_10319ff90c7b660b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-18096850850904973449 : Int) * (1004735583880549836927377130892374659402842292535 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-18182550006083233641543976209400787658200183777397953874628465903215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH3) = N3.frac (-18182550006083233641543976209400787658200183777397953874628465903215) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-18182550006083233641543976209400787658200183777397953874628465903215 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125646962061463230361697085700276835416650562509592069220684318600667093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH3)) = N3.frac (2125646962061463230361697085700276835416650562509592069220684318600667093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125646962061463230361697085700276835416650562509592069220684318600667093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125646962061463230361697085700276835416650562509592069220684318600667093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH3)) = q11EdgeS000G009082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P00AtanDown ^ 2) 2 3 q11EdgeS000G009082P00AtanH3 q11EdgeS000G009082P00AtanH2 q11EdgeS000G009082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_998d1352bc8a8585 : q11EdgeS000G009082P00AtanH1 = N3.frac (3212208850692328861913862428919325890799053444422601910300220207927447786947224047164161767015689) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P00AtanH1_exact : hsum (-q11EdgeS000G009082P00AtanDown ^ 2) 1 5 = q11EdgeS000G009082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G009082P00AtanDown = N3.frac (4254039357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4254039357 : Int) * (4254039357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18096850850904973449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P00AtanDown ^ 2) = (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) := pow_two q11EdgeS000G009082P00AtanDown
  have hBridge8 : (q11EdgeS000G009082P00AtanDown ^ 2) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P00AtanDown ^ 2)) = N3.frac (-18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P00AtanH1 = N3.frac (3212208850692328861913862428919325890799053444422601910300220207927447786947224047164161767015689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_998d1352bc8a8585
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P00AtanH2 = N3.frac (2125646962061463230361697085700276835416650562509592069220684318600667093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7c877edddcefb8b9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-18096850850904973449 : Int) * (2125646962061463230361697085700276835416650562509592069220684318600667093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-38467516034105562675227958242364684223384550944306500982611695479115842522468339602853013757 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH2) = N3.frac (-38467516034105562675227958242364684223384550944306500982611695479115842522468339602853013757) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-38467516034105562675227958242364684223384550944306500982611695479115842522468339602853013757 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212208850692328861913862428919325890799053444422601910300220207927447786947224047164161767015689 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH2)) = N3.frac (3212208850692328861913862428919325890799053444422601910300220207927447786947224047164161767015689) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212208850692328861913862428919325890799053444422601910300220207927447786947224047164161767015689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212208850692328861913862428919325890799053444422601910300220207927447786947224047164161767015689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH2)) = q11EdgeS000G009082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P00AtanDown ^ 2) 1 4 q11EdgeS000G009082P00AtanH2 q11EdgeS000G009082P00AtanH1 q11EdgeS000G009082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8b2613238bdfb345 : q11EdgeS000G009082P00AtanH0 = N3.frac (970846055724335655804430306475268117423780927458535590562278895275384805319981744768591325771201023634946488423656132453) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P00AtanH0_exact : hsum (-q11EdgeS000G009082P00AtanDown ^ 2) 0 6 = q11EdgeS000G009082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G009082P00AtanDown = N3.frac (4254039357) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4254039357 : Int) * (4254039357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18096850850904973449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P00AtanDown ^ 2) = (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) := pow_two q11EdgeS000G009082P00AtanDown
  have hBridge8 : (q11EdgeS000G009082P00AtanDown ^ 2) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P00AtanDown ^ 2)) = N3.frac (-18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P00AtanH0 = N3.frac (970846055724335655804430306475268117423780927458535590562278895275384805319981744768591325771201023634946488423656132453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b2613238bdfb345
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P00AtanH1 = N3.frac (3212208850692328861913862428919325890799053444422601910300220207927447786947224047164161767015689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_998d1352bc8a8585
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-18096850850904973449 : Int) * (3212208850692328861913862428919325890799053444422601910300220207927447786947224047164161767015689 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-19376954824311986125241592270526733383848165733015335967054205229779129709524696656194749163297754528825257503813787 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH1) = N3.frac (-19376954824311986125241592270526733383848165733015335967054205229779129709524696656194749163297754528825257503813787) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-19376954824311986125241592270526733383848165733015335967054205229779129709524696656194749163297754528825257503813787 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970846055724335655804430306475268117423780927458535590562278895275384805319981744768591325771201023634946488423656132453 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH1)) = N3.frac (970846055724335655804430306475268117423780927458535590562278895275384805319981744768591325771201023634946488423656132453) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970846055724335655804430306475268117423780927458535590562278895275384805319981744768591325771201023634946488423656132453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970846055724335655804430306475268117423780927458535590562278895275384805319981744768591325771201023634946488423656132453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P00AtanDown ^ 2)) * q11EdgeS000G009082P00AtanH1)) = q11EdgeS000G009082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P00AtanDown ^ 2) 0 5 q11EdgeS000G009082P00AtanH1 q11EdgeS000G009082P00AtanH0 q11EdgeS000G009082P00AtanH1_exact hBridge33
theorem q11EdgeS000G009082P00AtanP0_exact : (q11EdgeS000G009082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G009082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3df8f2421f31d1db : q11EdgeS000G009082P00AtanP1 = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P00AtanP1_exact : (q11EdgeS000G009082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G009082P00AtanP1 = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3df8f2421f31d1db
  have hBridge2 : q11EdgeS000G009082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P00AtanDown = N3.frac (4254039357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4254039357 : Int) * (4254039357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18096850850904973449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P00AtanDown ^ 2) = (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) := pow_two q11EdgeS000G009082P00AtanDown
  have hBridge10 : (q11EdgeS000G009082P00AtanDown ^ 2) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18096850850904973449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18096850850904973449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P00AtanP0 * (q11EdgeS000G009082P00AtanDown ^ 2)) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18096850850904973449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (18096850850904973449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P00AtanP0 * (q11EdgeS000G009082P00AtanDown ^ 2)) = q11EdgeS000G009082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P00AtanDown ^ 2) 0 q11EdgeS000G009082P00AtanP0 q11EdgeS000G009082P00AtanP1 q11EdgeS000G009082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_36e86810c10b401e : q11EdgeS000G009082P00AtanP2 = N3.frac (327496010719900061560345140243394955601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P00AtanP2_exact : (q11EdgeS000G009082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G009082P00AtanP2 = N3.frac (327496010719900061560345140243394955601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_36e86810c10b401e
  have hBridge2 : q11EdgeS000G009082P00AtanP1 = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3df8f2421f31d1db
  have hBridge3 : q11EdgeS000G009082P00AtanDown = N3.frac (4254039357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4254039357 : Int) * (4254039357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18096850850904973449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P00AtanDown ^ 2) = (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) := pow_two q11EdgeS000G009082P00AtanDown
  have hBridge10 : (q11EdgeS000G009082P00AtanDown ^ 2) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18096850850904973449 : Int) * (18096850850904973449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (327496010719900061560345140243394955601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P00AtanP1 * (q11EdgeS000G009082P00AtanDown ^ 2)) = N3.frac (327496010719900061560345140243394955601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (327496010719900061560345140243394955601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (327496010719900061560345140243394955601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P00AtanP1 * (q11EdgeS000G009082P00AtanDown ^ 2)) = q11EdgeS000G009082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P00AtanDown ^ 2) 1 q11EdgeS000G009082P00AtanP1 q11EdgeS000G009082P00AtanP2 q11EdgeS000G009082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_25cd6b306b3d3897 : q11EdgeS000G009082P00AtanP3 = N3.frac (5926646460264407735318313209152629072350122943289438837849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P00AtanP3_exact : (q11EdgeS000G009082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G009082P00AtanP3 = N3.frac (5926646460264407735318313209152629072350122943289438837849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_25cd6b306b3d3897
  have hBridge2 : q11EdgeS000G009082P00AtanP2 = N3.frac (327496010719900061560345140243394955601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_36e86810c10b401e
  have hBridge3 : q11EdgeS000G009082P00AtanDown = N3.frac (4254039357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4254039357 : Int) * (4254039357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18096850850904973449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P00AtanDown ^ 2) = (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) := pow_two q11EdgeS000G009082P00AtanDown
  have hBridge10 : (q11EdgeS000G009082P00AtanDown ^ 2) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (327496010719900061560345140243394955601 : Int) * (18096850850904973449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5926646460264407735318313209152629072350122943289438837849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P00AtanP2 * (q11EdgeS000G009082P00AtanDown ^ 2)) = N3.frac (5926646460264407735318313209152629072350122943289438837849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5926646460264407735318313209152629072350122943289438837849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5926646460264407735318313209152629072350122943289438837849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P00AtanP2 * (q11EdgeS000G009082P00AtanDown ^ 2)) = q11EdgeS000G009082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P00AtanDown ^ 2) 2 q11EdgeS000G009082P00AtanP2 q11EdgeS000G009082P00AtanP3 q11EdgeS000G009082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_78284f5428e9edc1 : q11EdgeS000G009082P00AtanP4 = N3.frac (107253637037448896037790913939793276225443146982894344324313362692012761271201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P00AtanP4_exact : (q11EdgeS000G009082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G009082P00AtanP4 = N3.frac (107253637037448896037790913939793276225443146982894344324313362692012761271201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_78284f5428e9edc1
  have hBridge2 : q11EdgeS000G009082P00AtanP3 = N3.frac (5926646460264407735318313209152629072350122943289438837849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_25cd6b306b3d3897
  have hBridge3 : q11EdgeS000G009082P00AtanDown = N3.frac (4254039357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4254039357 : Int) * (4254039357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18096850850904973449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P00AtanDown ^ 2) = (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) := pow_two q11EdgeS000G009082P00AtanDown
  have hBridge10 : (q11EdgeS000G009082P00AtanDown ^ 2) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5926646460264407735318313209152629072350122943289438837849 : Int) * (18096850850904973449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (107253637037448896037790913939793276225443146982894344324313362692012761271201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P00AtanP3 * (q11EdgeS000G009082P00AtanDown ^ 2)) = N3.frac (107253637037448896037790913939793276225443146982894344324313362692012761271201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107253637037448896037790913939793276225443146982894344324313362692012761271201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (107253637037448896037790913939793276225443146982894344324313362692012761271201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P00AtanP3 * (q11EdgeS000G009082P00AtanDown ^ 2)) = q11EdgeS000G009082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P00AtanDown ^ 2) 3 q11EdgeS000G009082P00AtanP3 q11EdgeS000G009082P00AtanP4 q11EdgeS000G009082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_02b4ad039a14ec34 : q11EdgeS000G009082P00AtanP5 = N3.frac (1940953072683810229920632402662186877413652505636815436824166792085076865413759610690462393342249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P00AtanP5_exact : (q11EdgeS000G009082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G009082P00AtanP5 = N3.frac (1940953072683810229920632402662186877413652505636815436824166792085076865413759610690462393342249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_02b4ad039a14ec34
  have hBridge2 : q11EdgeS000G009082P00AtanP4 = N3.frac (107253637037448896037790913939793276225443146982894344324313362692012761271201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_78284f5428e9edc1
  have hBridge3 : q11EdgeS000G009082P00AtanDown = N3.frac (4254039357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4254039357 : Int) * (4254039357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18096850850904973449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P00AtanDown ^ 2) = (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) := pow_two q11EdgeS000G009082P00AtanDown
  have hBridge10 : (q11EdgeS000G009082P00AtanDown ^ 2) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107253637037448896037790913939793276225443146982894344324313362692012761271201 : Int) * (18096850850904973449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1940953072683810229920632402662186877413652505636815436824166792085076865413759610690462393342249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P00AtanP4 * (q11EdgeS000G009082P00AtanDown ^ 2)) = N3.frac (1940953072683810229920632402662186877413652505636815436824166792085076865413759610690462393342249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1940953072683810229920632402662186877413652505636815436824166792085076865413759610690462393342249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1940953072683810229920632402662186877413652505636815436824166792085076865413759610690462393342249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P00AtanP4 * (q11EdgeS000G009082P00AtanDown ^ 2)) = q11EdgeS000G009082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P00AtanDown ^ 2) 4 q11EdgeS000G009082P00AtanP4 q11EdgeS000G009082P00AtanP5 q11EdgeS000G009082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_254fb397ed8ff359 : q11EdgeS000G009082P00AtanP6 = N3.frac (35125138264964633937111707358887496557080459188573806536898184919125804372562829124742962296792158180069379714946801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P00AtanP6_exact : (q11EdgeS000G009082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G009082P00AtanP6 = N3.frac (35125138264964633937111707358887496557080459188573806536898184919125804372562829124742962296792158180069379714946801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_254fb397ed8ff359
  have hBridge2 : q11EdgeS000G009082P00AtanP5 = N3.frac (1940953072683810229920632402662186877413652505636815436824166792085076865413759610690462393342249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_02b4ad039a14ec34
  have hBridge3 : q11EdgeS000G009082P00AtanDown = N3.frac (4254039357) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4254039357 : Int) * (4254039357 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18096850850904973449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P00AtanDown ^ 2) = (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanDown) := pow_two q11EdgeS000G009082P00AtanDown
  have hBridge10 : (q11EdgeS000G009082P00AtanDown ^ 2) = N3.frac (18096850850904973449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1940953072683810229920632402662186877413652505636815436824166792085076865413759610690462393342249 : Int) * (18096850850904973449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (35125138264964633937111707358887496557080459188573806536898184919125804372562829124742962296792158180069379714946801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P00AtanP5 * (q11EdgeS000G009082P00AtanDown ^ 2)) = N3.frac (35125138264964633937111707358887496557080459188573806536898184919125804372562829124742962296792158180069379714946801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35125138264964633937111707358887496557080459188573806536898184919125804372562829124742962296792158180069379714946801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (35125138264964633937111707358887496557080459188573806536898184919125804372562829124742962296792158180069379714946801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P00AtanP5 * (q11EdgeS000G009082P00AtanDown ^ 2)) = q11EdgeS000G009082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P00AtanDown ^ 2) 5 q11EdgeS000G009082P00AtanP5 q11EdgeS000G009082P00AtanP6 q11EdgeS000G009082P00AtanP5_exact hBridge19
def q11EdgeS000G009082P00AtanSeries : QI := ⟨((16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467 : Rat) / (5005 * 2 ^ 507)), ((16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G009082P00AtanShifted : QI := ⟨((16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467 : Rat) / (5005 * 2 ^ 507)), ((16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G009082P00AtanPositive : QI := ⟨((62519742199067305112156133801147708889334294818837381308474656935183658608860822965103783567040984964945099233071367628263300952162508769975559012839260360994679551139719 : Rat) / (95462799072265625 * 2 ^ 507)), ((62519742199103683390507120627341670367029442141488871177599698901992598491559381057132780838625401622689128966145241370901069241569612038788238413270633988104749244506233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G009082P00AtanValue : QI := ⟨((1718600917271 : Rat) / 1099511627776), ((1718600917273 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f842c73bf234e730 : q11EdgeS000G009082P00AtanSeries.lo = N3.frac (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6d5ad94132bc588 : q11EdgeS000G009082P00AtanSeries.hi = N3.frac (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P00AtanSeries_exact : atser q11EdgeS000G009082P00AtanRatio = q11EdgeS000G009082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082P00AtanRatio q11EdgeS000G009082P00AtanDown q11EdgeS000G009082P00AtanUp q11EdgeS000G009082P00AtanH0 q11EdgeS000G009082P00AtanP6 q11EdgeS000G009082P00AtanSeries
    q11EdgeS000G009082P00AtanDown_exact q11EdgeS000G009082P00AtanUp_exact q11EdgeS000G009082P00AtanH0_exact q11EdgeS000G009082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P00AtanDown = N3.frac (4254039357) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G009082P00AtanUp = N3.frac (8508078715) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082P00AtanH0 = N3.frac (970846055724335655804430306475268117423780927458535590562278895275384805319981744768591325771201023634946488423656132453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b2613238bdfb345
  have hBridge7 : q11EdgeS000G009082P00AtanP6 = N3.frac (35125138264964633937111707358887496557080459188573806536898184919125804372562829124742962296792158180069379714946801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_254fb397ed8ff359
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (4254039357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4254039357 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4254039357 : Int) * (970846055724335655804430306475268117423780927458535590562278895275384805319981744768591325771201023634946488423656132453 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (4130017330639539022470452018709362518648061513154572387837172180111968315150985320767116357279497531701749562343178077289466952721 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanH0) = N3.frac (4130017330639539022470452018709362518648061513154572387837172180111968315150985320767116357279497531701749562343178077289466952721) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4254039357 : Int) * (35125138264964633937111707358887496557080459188573806536898184919125804372562829124742962296792158180069379714946801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (149423720599226246981571066010173934089022270403825257707268751347825033835164966051922424119320955746984634297961132615246957 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanP6) = N3.frac (149423720599226246981571066010173934089022270403825257707268751347825033835164966051922424119320955746984634297961132615246957) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (149423720599226246981571066010173934089022270403825257707268751347825033835164966051922424119320955746984634297961132615246957 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (149423720599226246981571066010173934089022270403825257707268751347825033835164966051922424119320955746984634297961132615246957 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanP6) / (13 : Rat)) = N3.frac (149423720599226246981571066010173934089022270403825257707268751347825033835164966051922424119320955746984634297961132615246957) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((4130017330639539022470452018709362518648061513154572387837172180111968315150985320767116357279497531701749562343178077289466952721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (149423720599226246981571066010173934089022270403825257707268751347825033835164966051922424119320955746984634297961132615246957 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanH0) - ((q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanP6) / (13 : Rat))) = N3.frac (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((4130017330639539022470452018709362518648061513154572387837172180111968315150985320767116357279497531701749562343178077289466952721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (149423720599226246981571066010173934089022270403825257707268751347825033835164966051922424119320955746984634297961132615246957 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (16226874906014589862421137148799333034925465690870156580115336384414963034396307036569957955218140758629347354733189853041921075865924516454094722960869357 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanH0) + ((q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanP6) / (13 : Rat))) = N3.frac (16226874906014589862421137148799333034925465690870156580115336384414963034396307036569957955218140758629347354733189853041921075865924516454094722960869357) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8508078715 : Int) * 549755813888 - (4254039357 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G009082P00AtanUp - q11EdgeS000G009082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((16226874906014589862421137148799333034925465690870156580115336384414963034396307036569957955218140758629347354733189853041921075865924516454094722960869357 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanH0) + ((q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P00AtanUp - q11EdgeS000G009082P00AtanDown)) = N3.frac (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082P00AtanSeries.lo = N3.frac (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f842c73bf234e730
  have hBridge52 : q11EdgeS000G009082P00AtanSeries.hi = N3.frac (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6d5ad94132bc588
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanH0) - ((q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanP6) / (13 : Rat))) = q11EdgeS000G009082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanH0) + ((q11EdgeS000G009082P00AtanDown * q11EdgeS000G009082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P00AtanUp - q11EdgeS000G009082P00AtanDown)) = q11EdgeS000G009082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ad6b44fc3f9bdc28 : q11EdgeS000G009082P00AtanShifted.lo = N3.frac (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b312c504817fb7f : q11EdgeS000G009082P00AtanShifted.hi = N3.frac (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P00AtanShifted_exact : atanS q11EdgeS000G009082P00AtanReduced = q11EdgeS000G009082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082P00AtanReduced q11EdgeS000G009082P00AtanRatio q11EdgeS000G009082P00AtanIndex q11EdgeS000G009082P00AtanSeries q11EdgeS000G009082P00AtanShifted
    q11EdgeS000G009082P00AtanIndex_exact q11EdgeS000G009082P00AtanRatio_exact q11EdgeS000G009082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P00AtanSeries.lo = N3.frac (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f842c73bf234e730
  have hBridge5 : q11EdgeS000G009082P00AtanSeries.hi = N3.frac (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6d5ad94132bc588
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082P00AtanSeries.lo) = N3.frac (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082P00AtanSeries.hi) = N3.frac (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082P00AtanShifted.lo = N3.frac (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad6b44fc3f9bdc28
  have hBridge17 : q11EdgeS000G009082P00AtanShifted.hi = N3.frac (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b312c504817fb7f
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082P00AtanSeries.lo) = q11EdgeS000G009082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082P00AtanSeries.hi) = q11EdgeS000G009082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_694b7a7da8517752 : q11EdgeS000G009082P00AtanPositive.lo = N3.frac (62519742199067305112156133801147708889334294818837381308474656935183658608860822965103783567040984964945099233071367628263300952162508769975559012839260360994679551139719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d4ec42f1d193bb4 : q11EdgeS000G009082P00AtanPositive.hi = N3.frac (62519742199103683390507120627341670367029442141488871177599698901992598491559381057132780838625401622689128966145241370901069241569612038788238413270633988104749244506233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G009082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P00AtanPositive_exact : atanP q11EdgeS000G009082P00AtanMagnitude = q11EdgeS000G009082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082P00AtanMagnitude q11EdgeS000G009082P00AtanReduced q11EdgeS000G009082P00AtanShifted q11EdgeS000G009082P00AtanPositive
    q11EdgeS000G009082P00AtanReduced_exact q11EdgeS000G009082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P00AtanMagnitude = N3.frac (898491146636192757213) (6952571675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6952571675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6952571674999999999 rfl
  have hInt7 : (1 : Int) * 6952571675000000000 < (898491146636192757213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 891538574961192757212 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082P00AtanShifted.lo = N3.frac (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad6b44fc3f9bdc28
  have hBridge24 : q11EdgeS000G009082P00AtanShifted.hi = N3.frac (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6b312c504817fb7f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (16226874907921859331944030351688114057278346228012702198284059603415217011804142187057375793194475236880418804398098762986091015757491547493503642389333997 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62519742199067305112156133801147708889334294818837381308474656935183658608860822965103783567040984964945099233071367628263300952162508769975559012839260360994679551139719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P00AtanShifted.hi) = N3.frac (62519742199067305112156133801147708889334294818837381308474656935183658608860822965103783567040984964945099233071367628263300952162508769975559012839260360994679551139719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (16226874906014589862421137033743068173521255515060435752281407135867814823450858601973019417392864705552323494752923281164785150687756107024022609220712467 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62519742199103683390507120627341670367029442141488871177599698901992598491559381057132780838625401622689128966145241370901069241569612038788238413270633988104749244506233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P00AtanShifted.lo) = N3.frac (62519742199103683390507120627341670367029442141488871177599698901992598491559381057132780838625401622689128966145241370901069241569612038788238413270633988104749244506233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082P00AtanPositive.lo = N3.frac (62519742199067305112156133801147708889334294818837381308474656935183658608860822965103783567040984964945099233071367628263300952162508769975559012839260360994679551139719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_694b7a7da8517752
  have hBridge46 : q11EdgeS000G009082P00AtanPositive.hi = N3.frac (62519742199103683390507120627341670367029442141488871177599698901992598491559381057132780838625401622689128966145241370901069241569612038788238413270633988104749244506233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d4ec42f1d193bb4
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62519742199067305112156133801147708889334294818837381308474656935183658608860822965103783567040984964945099233071367628263300952162508769975559012839260360994679551139719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62519742199067305112156133801147708889334294818837381308474656935183658608860822965103783567040984964945099233071367628263300952162508769975559012839260360994679551139719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P00AtanShifted.hi) = q11EdgeS000G009082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62519742199103683390507120627341670367029442141488871177599698901992598491559381057132780838625401622689128966145241370901069241569612038788238413270633988104749244506233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62519742199103683390507120627341670367029442141488871177599698901992598491559381057132780838625401622689128966145241370901069241569612038788238413270633988104749244506233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P00AtanShifted.lo) = q11EdgeS000G009082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082P00AtanValue_exact : atanI q11EdgeS000G009082P00AtanArgument = q11EdgeS000G009082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082P00AtanArgument q11EdgeS000G009082P00AtanMagnitude q11EdgeS000G009082P00AtanPositive q11EdgeS000G009082P00AtanValue
    q11EdgeS000G009082P00AtanMagnitude_exact q11EdgeS000G009082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P00AtanArgument = N3.frac (898491146636192757213) (6952571675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6952571675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6952571674999999999 rfl
  have hInt7 : (0 : Int) * 6952571675000000000 ≤ (898491146636192757213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 898491146636192757213 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P00AtanPositive.lo = N3.frac (62519742199067305112156133801147708889334294818837381308474656935183658608860822965103783567040984964945099233071367628263300952162508769975559012839260360994679551139719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_694b7a7da8517752
  have hBridge10 : q11EdgeS000G009082P00AtanPositive.hi = N3.frac (62519742199103683390507120627341670367029442141488871177599698901992598491559381057132780838625401622689128966145241370901069241569612038788238413270633988104749244506233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d4ec42f1d193bb4
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1718600917271 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62519742199067305112156133801147708889334294818837381308474656935183658608860822965103783567040984964945099233071367628263300952162508769975559012839260360994679551139719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30242799265384199836566375049310587492905249228797611727344631434910283490019878729601238642279536869054653657805889498302483160132747288289553668224691749133473697234944 rfl
  have hInt13 : (62519742199067305112156133801147708889334294818837381308474656935183658608860822965103783567040984964945099233071367628263300952162508769975559012839260360994679551139719 : Int) * 1099511627776 < ((1718600917271 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9755540560104545425679753936583293749390389053540130634383574857377679525130014207876219395052373059021976845266469279532312662650837653682881098828108250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G009082P00AtanPositive.lo) = N3.frac (1718600917271) 1099511627776 := root129_rdn_cert (1718600917271 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1718600917273 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62519742199103683390507120627341670367029442141488871177599698901992598491559381057132780838625401622689128966145241370901069241569612038788238413270633988104749244506233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30242799485277400898774825105846455675277513299707967176026479957440427769769586464968490556495234698775725980291438542386860366508784742640452224601863023354471207927807 rfl
  have hInt17 : (62519742199103683390507120627341670367029442141488871177599698901992598491559381057132780838625401622689128966145241370901069241569612038788238413270633988104749244506233 : Int) * 1099511627776 ≤ (1718600917273 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9755540340211344363471303880047425567018124982629775185701726334847535245380306472508967480836675229300904522780920235447935456274800199331982542450936976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G009082P00AtanPositive.hi) = N3.frac (1718600917273) 1099511627776 := root129_rup_cert (1718600917273 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082P00AtanValue.lo = N3.frac (1718600917271) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G009082P00AtanValue.hi = N3.frac (1718600917273) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718600917271 : Int) * 1099511627776 = (1718600917271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082P00AtanPositive.lo) = q11EdgeS000G009082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718600917273 : Int) * 1099511627776 = (1718600917273 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082P00AtanPositive.hi) = q11EdgeS000G009082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082P00 : EV := ⟨⟨((-520393680987 : Rat) / 1099511627776), ((-65049210123 : Rat) / 137438953472)⟩, ⟨((211218150903 : Rat) / 274877906944), ((844872603613 : Rat) / 1099511627776)⟩, ⟨((1718600917271 : Rat) / 1099511627776), ((1718600917273 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G009082P00AtU_exact : edge q11EdgeS000G009082P00U q11EdgeS000G009082Y = q11EdgeS000G009082P00 := by
  refine q11Edge082_exact q11EdgeS000G009082P00U q11EdgeS000G009082Y q11EdgeS000G009082P00LogArgument q11EdgeS000G009082P00AtanArgument q11EdgeS000G009082P00LogValue q11EdgeS000G009082P00AtanValue q11EdgeS000G009082P00
    q11EdgeS000G009082P00LogArgument_exact q11EdgeS000G009082P00AtanArgument_exact q11EdgeS000G009082P00LogValue_exact q11EdgeS000G009082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P00U = N3.frac (2695473439908578271639) (1250066367045031805000) := rfl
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
  have hInt18 : (0 : Int) * 1250066367045031805000 ≤ (2695473439908578271639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695473439908578271639 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082P00LogValue.lo = N3.frac (211218150903) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G009082P00LogValue.hi = N3.frac (844872603613) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (211218150903 : Int) * (274877906944 : Int) = (211218150903 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P00LogValue.lo) = N3.frac (211218150903) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (844872603613 : Int) * (1099511627776 : Int) = (844872603613 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P00LogValue.hi) = N3.frac (844872603613) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082P00AtanValue.lo = N3.frac (1718600917271) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G009082P00AtanValue.hi = N3.frac (1718600917273) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((211218150903 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-63659756041 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P00LogValue.lo) - (1 : Rat)) = N3.frac (-63659756041) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343615626514428400752310353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2695473439908578271639 : Int) * (-63659756041 : Int) * (343615626514428400752310353920000 : Int) = (-171593181599575166115692169221199 : Int) * 1250066367045031805000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P00LogValue.lo) - (1 : Rat))) = N3.frac (-171593181599575166115692169221199) (343615626514428400752310353920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (1718600917271 : Int) * (4295195331430355009403879424 : Int) = (112019025544194120927421875 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082P00AtanValue.lo) = N3.frac (112019025544194120927421875) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343615626514428400752310353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343615626514428400752310353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-171593181599575166115692169221199 : Int) * 4295195331430355009403879424 + (112019025544194120927421875 : Int) * 343615626514428400752310353920000) * (343615626514428400752310353920000 : Int) = (-162631659556039636441498419221199 : Int) * 343615626514428400752310353920000 * 4295195331430355009403879424 := rfl
  have hBridge57 : ((q11EdgeS000G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P00AtanValue.lo)) = N3.frac (-162631659556039636441498419221199) (343615626514428400752310353920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((844872603613 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254639024163 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P00LogValue.hi) - (1 : Rat)) = N3.frac (-254639024163) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2695473439908578271639 : Int) * (-254639024163 : Int) * (1374462506057713603009241415680000 : Int) = (-686372726395605191022860098613157 : Int) * 1250066367045031805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P00LogValue.hi) - (1 : Rat))) = N3.frac (-686372726395605191022860098613157) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (1718600917273 : Int) * (4295195331430355009403879424 : Int) = (112019025544324481646328125 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082P00AtanValue.hi) = N3.frac (112019025544324481646328125) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-686372726395605191022860098613157 : Int) * 4295195331430355009403879424 + (112019025544324481646328125 : Int) * 1374462506057713603009241415680000) * (1374462506057713603009241415680000 : Int) = (-650526638221421356896035098613157 : Int) * 1374462506057713603009241415680000 * 4295195331430355009403879424 := rfl
  have hBridge77 : ((q11EdgeS000G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P00AtanValue.hi)) = N3.frac (-650526638221421356896035098613157) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343615626514428400752310353920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-520393680987 : Int) * 343615626514428400752310353920000 ≤ (-162631659556039636441498419221199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124185777983210006630186222616576 rfl
  have hInt80 : (-162631659556039636441498419221199 : Int) * 1099511627776 < ((-520393680987 : Int)+1) * 343615626514428400752310353920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219429848531218394122124131303423 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P00AtanValue.lo))) = N3.frac (-520393680987) 1099511627776 := root129_rdn_cert (-520393680987 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374462506057713603009241415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-520393680984 : Int)-1) * 1374462506057713603009241415680000 < (-650526638221421356896035098613157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 757389089755919201646763644551167 rfl
  have hInt84 : (-650526638221421356896035098613157 : Int) * 1099511627776 ≤ (-520393680984 : Int) * 1374462506057713603009241415680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 617073416301794401362477771128832 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P00AtanValue.hi))) = N3.frac (-520393680984) 1099511627776 := root129_rup_cert (-520393680984 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082P00.g.lo = N3.frac (-520393680987) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-520393680987 : Int) * 1099511627776 = (-520393680987 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P00AtanValue.lo))) = q11EdgeS000G009082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082P00.g.hi = N3.frac (-65049210123) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-520393680984 : Int) * 137438953472 = (-65049210123 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P00AtanValue.hi))) = q11EdgeS000G009082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082P00.l.lo = N3.frac (211218150903) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (211218150903 : Int) * 274877906944 = (211218150903 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P00LogValue.lo) = q11EdgeS000G009082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082P00.l.hi = N3.frac (844872603613) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (844872603613 : Int) * 1099511627776 = (844872603613 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P00LogValue.hi) = q11EdgeS000G009082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082P00.a.lo = N3.frac (1718600917271) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1718600917271 : Int) * 1099511627776 = (1718600917271 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G009082P00AtanValue.lo = q11EdgeS000G009082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082P00.a.hi = N3.frac (1718600917273) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1718600917273 : Int) * 1099511627776 = (1718600917273 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G009082P00AtanValue.hi = q11EdgeS000G009082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082P00_exact : edge (q11EdgeS000G009082X - pinnedEdge 0) q11EdgeS000G009082Y = q11EdgeS000G009082P00 := by
  rw [q11EdgeS000G009082P00U_exact]
  exact q11EdgeS000G009082P00AtU_exact

end Li2Lean.P0.Q11Data
end
