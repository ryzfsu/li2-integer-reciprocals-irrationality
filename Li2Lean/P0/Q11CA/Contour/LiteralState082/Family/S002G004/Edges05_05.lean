/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G004.Coordinates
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
def q11EdgeS002G004082P05U : Rat := ((152708163642795286693 : Rat) / 100421221573551222500)
def q11EdgeS002G004082P05LogArgument : Rat := ((23540676048540740836303530512736062876249 : Rat) / 10084421742324269467946349831244506250000)
def q11EdgeS002G004082P05AtanArgument : Rat := ((152708163642795286693 : Rat) / 14862462965000000000)
theorem q11EdgeS002G004082P05U_exact : q11EdgeS002G004082X - pinnedEdge 5 = q11EdgeS002G004082P05U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481153465039305212761 : Int) * 32 - (28 : Int) * 200842443147102445000) * (100421221573551222500 : Int) = (152708163642795286693 : Int) * 200842443147102445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G004082X - pinnedEdge 5) = N3.frac (152708163642795286693) (100421221573551222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G004082P05U = N3.frac (152708163642795286693) (100421221573551222500) := rfl
  have hInt9 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (152708163642795286693 : Int) * 100421221573551222500 = (152708163642795286693 : Int) * 100421221573551222500 := rfl
  have hBridge12 : (q11EdgeS002G004082X - pinnedEdge 5) = q11EdgeS002G004082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G004082P05LogArgument_exact : q11EdgeS002G004082P05U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082P05LogArgument := by
  have hBridge1 : q11EdgeS002G004082P05U = N3.frac (152708163642795286693) (100421221573551222500) := rfl
  have hInt2 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152708163642795286693 : Int) * (152708163642795286693 : Int) * (10084421742324269467946349831244506250000 : Int) = (23319783243154744245078530512736062876249 : Int) * 100421221573551222500 * 100421221573551222500 := rfl
  have hBridge6 : (q11EdgeS002G004082P05U * q11EdgeS002G004082P05U) = N3.frac (23319783243154744245078530512736062876249) (10084421742324269467946349831244506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P05U ^ 2) = (q11EdgeS002G004082P05U * q11EdgeS002G004082P05U) := pow_two q11EdgeS002G004082P05U
  have hBridge8 : (q11EdgeS002G004082P05U ^ 2) = N3.frac (23319783243154744245078530512736062876249) (10084421742324269467946349831244506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt10 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613507478771883114871415972999121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5944985186000000 : Int) * (5944985186000000 : Int) * (1613507478771883114871415972999121 : Int) = (35342848861759454596000000000000 : Int) * 40168488629420489 * 40168488629420489 := rfl
  have hBridge14 : (q11EdgeS002G004082Y * q11EdgeS002G004082Y) = N3.frac (35342848861759454596000000000000) (1613507478771883114871415972999121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G004082Y ^ 2) = (q11EdgeS002G004082Y * q11EdgeS002G004082Y) := pow_two q11EdgeS002G004082Y
  have hBridge16 : (q11EdgeS002G004082Y ^ 2) = N3.frac (35342848861759454596000000000000) (1613507478771883114871415972999121) := hBridge15.trans hBridge14
  have hInt17 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613507478771883114871415972999121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23319783243154744245078530512736062876249 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 10084421742324269467946349831244506250000) * (10084421742324269467946349831244506250000 : Int) = (23540676048540740836303530512736062876249 : Int) * 10084421742324269467946349831244506250000 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082P05U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (23540676048540740836303530512736062876249) (10084421742324269467946349831244506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082P05LogArgument = N3.frac (23540676048540740836303530512736062876249) (10084421742324269467946349831244506250000) := rfl
  have hInt23 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23540676048540740836303530512736062876249 : Int) * 10084421742324269467946349831244506250000 = (23540676048540740836303530512736062876249 : Int) * 10084421742324269467946349831244506250000 := rfl
  have hBridge26 : ((q11EdgeS002G004082P05U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082P05AtanArgument_exact : q11EdgeS002G004082P05U / q11EdgeS002G004082Y = q11EdgeS002G004082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G004082P05U = N3.frac (152708163642795286693) (100421221573551222500) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14862462965000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152708163642795286693 : Int) * 40168488629420489 * (14862462965000000000 : Int) = (152708163642795286693 : Int) * 100421221573551222500 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082P05U / q11EdgeS002G004082Y) = N3.frac (152708163642795286693) (14862462965000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082P05AtanArgument = N3.frac (152708163642795286693) (14862462965000000000) := rfl
  have hInt10 : (14862462965000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14862462965000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (152708163642795286693 : Int) * 14862462965000000000 = (152708163642795286693 : Int) * 14862462965000000000 := rfl
  have hBridge13 : (q11EdgeS002G004082P05U / q11EdgeS002G004082Y) = q11EdgeS002G004082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082P05LogK : Int := 1
def q11EdgeS002G004082P05LogDown : Rat := ((1283328271191 : Rat) / 1099511627776)
def q11EdgeS002G004082P05LogUp : Rat := ((160416033899 : Rat) / 137438953472)
def q11EdgeS002G004082P05LogY : Rat := ((183816643415 : Rat) / 2382839898967)
theorem q11EdgeS002G004082P05LogK_exact : logRed q11EdgeS002G004082P05LogArgument = q11EdgeS002G004082P05LogK := by
  have hBridge1 : q11EdgeS002G004082P05LogArgument = N3.frac (23540676048540740836303530512736062876249) (10084421742324269467946349831244506250000) := rfl
  have hInt2 : (10084421742324269467946349831244506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1412111454544178045379562425286994936249 : Int) * 23540676048540740836303530512736062876249 + (-3296377238601733670559758502869509897413 : Int) * 10084421742324269467946349831244506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082P05LogArgument.num = (23540676048540740836303530512736062876249 : Int) ∧ q11EdgeS002G004082P05LogArgument.den = (10084421742324269467946349831244506250000 : Nat) := N3.canonical hInt2 (1412111454544178045379562425286994936249) (-3296377238601733670559758502869509897413) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23540676048540740836303530512736062876249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23540676048540740836303530512736062876249 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23540676048540740836303530512736062876249 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10084421742324269467946349831244506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10084421742324269467946349831244506250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10084421742324269467946349831244506250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23540676048540740836303530512736062876249 : Int) * 1 * (40337686969297077871785399324978025000000 : Int) = (23540676048540740836303530512736062876249 : Int) * 10084421742324269467946349831244506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G004082P05LogArgument / pow2z (2 : Int)) = N3.frac (23540676048540740836303530512736062876249) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23540676048540740836303530512736062876249 : Int) * 3 ≤ (4 : Int) * 40337686969297077871785399324978025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90728719731566088978231005761703911371253 rfl
  have hBridge42 : (q11EdgeS002G004082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (23540676048540740836303530512736062876249 : Int) * 3 < (2 : Int) * 40337686969297077871785399324978025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10053345792971933234660207111747861371252 rfl
  have hBridge46 : (q11EdgeS002G004082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G004082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23540676048540740836303530512736062876249 : Int) - (Nat.log2 10084421742324269467946349831244506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS002G004082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS002G004082P05LogDown_exact : rdn (q11EdgeS002G004082P05LogArgument / pow2z q11EdgeS002G004082P05LogK) = q11EdgeS002G004082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G004082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P05LogArgument = N3.frac (23540676048540740836303530512736062876249) (10084421742324269467946349831244506250000) := rfl
  have hInt10 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20168843484648538935892699662489012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23540676048540740836303530512736062876249 : Int) * 1 * (20168843484648538935892699662489012500000 : Int) = (23540676048540740836303530512736062876249 : Int) * 10084421742324269467946349831244506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P05LogArgument / pow2z q11EdgeS002G004082P05LogK) = N3.frac (23540676048540740836303530512736062876249) (20168843484648538935892699662489012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20168843484648538935892699662489012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1283328271191 : Int) * 20168843484648538935892699662489012500000 ≤ (23540676048540740836303530512736062876249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2651925533821352734298788864233551592224 rfl
  have hInt18 : (23540676048540740836303530512736062876249 : Int) * 1099511627776 < ((1283328271191 : Int)+1) * 20168843484648538935892699662489012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17516917950827186201593910798255460907775 rfl
  have hBridge19 : (rdn (q11EdgeS002G004082P05LogArgument / pow2z q11EdgeS002G004082P05LogK)) = N3.frac (1283328271191) 1099511627776 := root129_rdn_cert (1283328271191 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P05LogDown = N3.frac (1283328271191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1283328271191 : Int) * 1099511627776 = (1283328271191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G004082P05LogArgument / pow2z q11EdgeS002G004082P05LogK)) = q11EdgeS002G004082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P05LogUp_exact : rup (q11EdgeS002G004082P05LogArgument / pow2z q11EdgeS002G004082P05LogK) = q11EdgeS002G004082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G004082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P05LogArgument = N3.frac (23540676048540740836303530512736062876249) (10084421742324269467946349831244506250000) := rfl
  have hInt10 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20168843484648538935892699662489012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23540676048540740836303530512736062876249 : Int) * 1 * (20168843484648538935892699662489012500000 : Int) = (23540676048540740836303530512736062876249 : Int) * 10084421742324269467946349831244506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P05LogArgument / pow2z q11EdgeS002G004082P05LogK) = N3.frac (23540676048540740836303530512736062876249) (20168843484648538935892699662489012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20168843484648538935892699662489012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1283328271192 : Int)-1) * 20168843484648538935892699662489012500000 < (23540676048540740836303530512736062876249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2651925533821352734298788864233551592223 rfl
  have hInt18 : (23540676048540740836303530512736062876249 : Int) * 1099511627776 ≤ (1283328271192 : Int) * 20168843484648538935892699662489012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17516917950827186201593910798255460907776 rfl
  have hBridge19 : (rup (q11EdgeS002G004082P05LogArgument / pow2z q11EdgeS002G004082P05LogK)) = N3.frac (1283328271192) 1099511627776 := root129_rup_cert (1283328271192 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P05LogUp = N3.frac (160416033899) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1283328271192 : Int) * 137438953472 = (160416033899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G004082P05LogArgument / pow2z q11EdgeS002G004082P05LogK)) = q11EdgeS002G004082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P05LogY_exact : logCoordinate q11EdgeS002G004082P05LogDown = q11EdgeS002G004082P05LogY := by
  have hBridge1 : q11EdgeS002G004082P05LogDown = N3.frac (1283328271191) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1283328271191 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (183816643415 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082P05LogDown - (1 : Rat)) = N3.frac (183816643415) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1283328271191 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2382839898967 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082P05LogDown + (1 : Rat)) = N3.frac (2382839898967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183816643415 : Int) * 1099511627776 * (2382839898967 : Int) = (183816643415 : Int) * 1099511627776 * (2382839898967 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082P05LogDown - (1 : Rat)) / (q11EdgeS002G004082P05LogDown + (1 : Rat))) = N3.frac (183816643415) (2382839898967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082P05LogDown = ((q11EdgeS002G004082P05LogDown - (1 : Rat)) / (q11EdgeS002G004082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082P05LogDown = N3.frac (183816643415) (2382839898967) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082P05LogY = N3.frac (183816643415) (2382839898967) := rfl
  have hInt23 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183816643415 : Int) * 2382839898967 = (183816643415 : Int) * 2382839898967 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082P05LogDown = q11EdgeS002G004082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082P05LogH0 : Rat := ((4097751088052035599859619038174974500808352576325720757200740092746190262327714782193388839060815776871883597018283760626435132 : Rat) / 4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157)
def q11EdgeS002G004082P05LogH1 : Rat := ((240949139741579370613595851488381782761440913915769103496652358082839340334055820780760852876933183111 : Rat) / 720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013)
def q11EdgeS002G004082P05LogH2 : Rat := ((127395201938123208938311446915742475779610759229999181413909078733763919575392 : Rat) / 634267442996349138466442671464272006233627878799507055132837914559735978982585)
def q11EdgeS002G004082P05LogH3 : Rat := ((3206489797515500053766392014809064835200275436150479 : Rat) / 22341518532347462148295795715203243701620304877607253)
def q11EdgeS002G004082P05LogH4 : Rat := ((62761282850766905810098004 : Rat) / 562114672426797213999041811)
def q11EdgeS002G004082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P05LogP1 : Rat := ((33788558396357262862225 : Rat) / 5677925984109062767667089)
def q11EdgeS002G004082P05LogP2 : Rat := ((1141666678504044886982150666734925199331950625 : Rat) / 32238843481020868900859734076772357433795533733921)
def q11EdgeS002G004082P05LogP3 : Rat := ((38575271235809153691270881970206474540003465353485808838179877640625 : Rat) / 183049767098513459874875229859818760817785823607361343472680494822434625969)
def q11EdgeS002G004082P05LogP4 : Rat := ((1303402804806458187621656042066343356462670439407006262379738671458839859382789967437890625 : Rat) / 1039343028993761775817875381983715231360730715592333127851850052654658023858817131091392288426034241)
def q11EdgeS002G004082P05LogP5 : Rat := ((44040101784178859367063897770859373909008670966876077800504943516822753876780731376619117951546312854603994140625 : Rat) / 5901312790726298988119852669917212903488561210053003294771601903682712419039245235424288333333185713068449303454039602794449)
def q11EdgeS002G004082P05LogP6 : Rat := ((1488051550916245071448806177412869182440620286555346060959769928026737406418223185094509935016174300909296828070430781653096816650390625 : Rat) / 33507217234820020762624421736341185599077179239239399501613819359264893587206424086775244504411958859222005317455407076050679981863011364768929188961)
theorem q11EdgeS002G004082P05LogH6_exact : hsum (q11EdgeS002G004082P05LogY ^ 2) 6 0 = q11EdgeS002G004082P05LogH6 := by
  have hBridge1 : q11EdgeS002G004082P05LogY = N3.frac (183816643415) (2382839898967) := rfl
  have hInt2 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183816643415 : Int) * (183816643415 : Int) * (5677925984109062767667089 : Int) = (33788558396357262862225 : Int) * 2382839898967 * 2382839898967 := rfl
  have hBridge6 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) = N3.frac (33788558396357262862225) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P05LogY ^ 2) = (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) := pow_two q11EdgeS002G004082P05LogY
  have hBridge8 : (q11EdgeS002G004082P05LogY ^ 2) = N3.frac (33788558396357262862225) (5677925984109062767667089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082P05LogH5_exact : hsum (q11EdgeS002G004082P05LogY ^ 2) 5 1 = q11EdgeS002G004082P05LogH5 := by
  have hBridge1 : q11EdgeS002G004082P05LogY = N3.frac (183816643415) (2382839898967) := rfl
  have hInt2 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183816643415 : Int) * (183816643415 : Int) * (5677925984109062767667089 : Int) = (33788558396357262862225 : Int) * 2382839898967 * 2382839898967 := rfl
  have hBridge6 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) = N3.frac (33788558396357262862225) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P05LogY ^ 2) = (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) := pow_two q11EdgeS002G004082P05LogY
  have hBridge8 : (q11EdgeS002G004082P05LogY ^ 2) = N3.frac (33788558396357262862225) (5677925984109062767667089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33788558396357262862225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5677925984109062767667089 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH6)) = q11EdgeS002G004082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P05LogY ^ 2) 5 0 q11EdgeS002G004082P05LogH6 q11EdgeS002G004082P05LogH5 q11EdgeS002G004082P05LogH6_exact hBridge32
theorem q11EdgeS002G004082P05LogH4_exact : hsum (q11EdgeS002G004082P05LogY ^ 2) 4 2 = q11EdgeS002G004082P05LogH4 := by
  have hBridge1 : q11EdgeS002G004082P05LogY = N3.frac (183816643415) (2382839898967) := rfl
  have hInt2 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183816643415 : Int) * (183816643415 : Int) * (5677925984109062767667089 : Int) = (33788558396357262862225 : Int) * 2382839898967 * 2382839898967 := rfl
  have hBridge6 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) = N3.frac (33788558396357262862225) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P05LogY ^ 2) = (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) := pow_two q11EdgeS002G004082P05LogY
  have hBridge8 : (q11EdgeS002G004082P05LogY ^ 2) = N3.frac (33788558396357262862225) (5677925984109062767667089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P05LogH4 = N3.frac (62761282850766905810098004) (562114672426797213999041811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62457185825199690444337979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33788558396357262862225 : Int) * (1 : Int) * (62457185825199690444337979 : Int) = (33788558396357262862225 : Int) * 5677925984109062767667089 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH5) = N3.frac (33788558396357262862225) (62457185825199690444337979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62457185825199690444337979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (562114672426797213999041811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62457185825199690444337979 + (33788558396357262862225 : Int) * 9) * (562114672426797213999041811 : Int) = (62761282850766905810098004 : Int) * 9 * 62457185825199690444337979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH5)) = N3.frac (62761282850766905810098004) (562114672426797213999041811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (562114672426797213999041811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (562114672426797213999041811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62761282850766905810098004 : Int) * 562114672426797213999041811 = (62761282850766905810098004 : Int) * 562114672426797213999041811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH5)) = q11EdgeS002G004082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P05LogY ^ 2) 4 1 q11EdgeS002G004082P05LogH5 q11EdgeS002G004082P05LogH4 q11EdgeS002G004082P05LogH5_exact hBridge32
theorem q11EdgeS002G004082P05LogH3_exact : hsum (q11EdgeS002G004082P05LogY ^ 2) 3 3 = q11EdgeS002G004082P05LogH3 := by
  have hBridge1 : q11EdgeS002G004082P05LogY = N3.frac (183816643415) (2382839898967) := rfl
  have hInt2 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183816643415 : Int) * (183816643415 : Int) * (5677925984109062767667089 : Int) = (33788558396357262862225 : Int) * 2382839898967 * 2382839898967 := rfl
  have hBridge6 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) = N3.frac (33788558396357262862225) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P05LogY ^ 2) = (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) := pow_two q11EdgeS002G004082P05LogY
  have hBridge8 : (q11EdgeS002G004082P05LogY ^ 2) = N3.frac (33788558396357262862225) (5677925984109062767667089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P05LogH3 = N3.frac (3206489797515500053766392014809064835200275436150479) (22341518532347462148295795715203243701620304877607253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P05LogH4 = N3.frac (62761282850766905810098004) (562114672426797213999041811) := rfl
  have hInt19 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (562114672426797213999041811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3191645504621066021185113673600463385945757839658179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33788558396357262862225 : Int) * (62761282850766905810098004 : Int) * (3191645504621066021185113673600463385945757839658179 : Int) = (2120613270633433225896905886943064179216799498900 : Int) * 5677925984109062767667089 * 562114672426797213999041811 := rfl
  have hBridge23 : ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH4) = N3.frac (2120613270633433225896905886943064179216799498900) (3191645504621066021185113673600463385945757839658179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3191645504621066021185113673600463385945757839658179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22341518532347462148295795715203243701620304877607253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3191645504621066021185113673600463385945757839658179 + (2120613270633433225896905886943064179216799498900 : Int) * 7) * (22341518532347462148295795715203243701620304877607253 : Int) = (3206489797515500053766392014809064835200275436150479 : Int) * 7 * 3191645504621066021185113673600463385945757839658179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH4)) = N3.frac (3206489797515500053766392014809064835200275436150479) (22341518532347462148295795715203243701620304877607253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22341518532347462148295795715203243701620304877607253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22341518532347462148295795715203243701620304877607253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3206489797515500053766392014809064835200275436150479 : Int) * 22341518532347462148295795715203243701620304877607253 = (3206489797515500053766392014809064835200275436150479 : Int) * 22341518532347462148295795715203243701620304877607253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH4)) = q11EdgeS002G004082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P05LogY ^ 2) 3 2 q11EdgeS002G004082P05LogH4 q11EdgeS002G004082P05LogH3 q11EdgeS002G004082P05LogH4_exact hBridge32
theorem q11EdgeS002G004082P05LogH2_exact : hsum (q11EdgeS002G004082P05LogY ^ 2) 2 4 = q11EdgeS002G004082P05LogH2 := by
  have hBridge1 : q11EdgeS002G004082P05LogY = N3.frac (183816643415) (2382839898967) := rfl
  have hInt2 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183816643415 : Int) * (183816643415 : Int) * (5677925984109062767667089 : Int) = (33788558396357262862225 : Int) * 2382839898967 * 2382839898967 := rfl
  have hBridge6 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) = N3.frac (33788558396357262862225) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P05LogY ^ 2) = (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) := pow_two q11EdgeS002G004082P05LogY
  have hBridge8 : (q11EdgeS002G004082P05LogY ^ 2) = N3.frac (33788558396357262862225) (5677925984109062767667089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P05LogH2 = N3.frac (127395201938123208938311446915742475779610759229999181413909078733763919575392) (634267442996349138466442671464272006233627878799507055132837914559735978982585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P05LogH3 = N3.frac (3206489797515500053766392014809064835200275436150479) (22341518532347462148295795715203243701620304877607253) := rfl
  have hInt19 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22341518532347462148295795715203243701620304877607253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126853488599269827693288534292854401246725575759901411026567582911947195796517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33788558396357262862225 : Int) * (3206489797515500053766392014809064835200275436150479 : Int) * (126853488599269827693288534292854401246725575759901411026567582911947195796517 : Int) = (108342667770676249004582524577614906577036694019554077468299164363344755775 : Int) * 5677925984109062767667089 * 22341518532347462148295795715203243701620304877607253 := rfl
  have hBridge23 : ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH3) = N3.frac (108342667770676249004582524577614906577036694019554077468299164363344755775) (126853488599269827693288534292854401246725575759901411026567582911947195796517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126853488599269827693288534292854401246725575759901411026567582911947195796517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (634267442996349138466442671464272006233627878799507055132837914559735978982585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126853488599269827693288534292854401246725575759901411026567582911947195796517 + (108342667770676249004582524577614906577036694019554077468299164363344755775 : Int) * 5) * (634267442996349138466442671464272006233627878799507055132837914559735978982585 : Int) = (127395201938123208938311446915742475779610759229999181413909078733763919575392 : Int) * 5 * 126853488599269827693288534292854401246725575759901411026567582911947195796517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH3)) = N3.frac (127395201938123208938311446915742475779610759229999181413909078733763919575392) (634267442996349138466442671464272006233627878799507055132837914559735978982585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (634267442996349138466442671464272006233627878799507055132837914559735978982585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (634267442996349138466442671464272006233627878799507055132837914559735978982585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127395201938123208938311446915742475779610759229999181413909078733763919575392 : Int) * 634267442996349138466442671464272006233627878799507055132837914559735978982585 = (127395201938123208938311446915742475779610759229999181413909078733763919575392 : Int) * 634267442996349138466442671464272006233627878799507055132837914559735978982585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH3)) = q11EdgeS002G004082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P05LogY ^ 2) 2 3 q11EdgeS002G004082P05LogH3 q11EdgeS002G004082P05LogH2 q11EdgeS002G004082P05LogH3_exact hBridge32
theorem q11EdgeS002G004082P05LogH1_exact : hsum (q11EdgeS002G004082P05LogY ^ 2) 1 5 = q11EdgeS002G004082P05LogH1 := by
  have hBridge1 : q11EdgeS002G004082P05LogY = N3.frac (183816643415) (2382839898967) := rfl
  have hInt2 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183816643415 : Int) * (183816643415 : Int) * (5677925984109062767667089 : Int) = (33788558396357262862225 : Int) * 2382839898967 * 2382839898967 := rfl
  have hBridge6 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) = N3.frac (33788558396357262862225) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P05LogY ^ 2) = (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) := pow_two q11EdgeS002G004082P05LogY
  have hBridge8 : (q11EdgeS002G004082P05LogY ^ 2) = N3.frac (33788558396357262862225) (5677925984109062767667089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P05LogH1 = N3.frac (240949139741579370613595851488381782761440913915769103496652358082839340334055820780760852876933183111) (720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P05LogH2 = N3.frac (127395201938123208938311446915742475779610759229999181413909078733763919575392) (634267442996349138466442671464272006233627878799507055132837914559735978982585) := rfl
  have hInt19 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (634267442996349138466442671464272006233627878799507055132837914559735978982585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33788558396357262862225 : Int) * (127395201938123208938311446915742475779610759229999181413909078733763919575392 : Int) * (720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013 : Int) = (860900044020400399666638250143564317112118613940150962874995919613336822669063498649234250519273440 : Int) * 5677925984109062767667089 * 634267442996349138466442671464272006233627878799507055132837914559735978982585 := rfl
  have hBridge23 : ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH2) = N3.frac (860900044020400399666638250143564317112118613940150962874995919613336822669063498649234250519273440) (720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013 + (860900044020400399666638250143564317112118613940150962874995919613336822669063498649234250519273440 : Int) * 3) * (720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013 : Int) = (240949139741579370613595851488381782761440913915769103496652358082839340334055820780760852876933183111 : Int) * 3 * 720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH2)) = N3.frac (240949139741579370613595851488381782761440913915769103496652358082839340334055820780760852876933183111) (720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (240949139741579370613595851488381782761440913915769103496652358082839340334055820780760852876933183111 : Int) * 720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013 = (240949139741579370613595851488381782761440913915769103496652358082839340334055820780760852876933183111 : Int) * 720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH2)) = q11EdgeS002G004082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P05LogY ^ 2) 1 4 q11EdgeS002G004082P05LogH2 q11EdgeS002G004082P05LogH1 q11EdgeS002G004082P05LogH2_exact hBridge32
theorem q11EdgeS002G004082P05LogH0_exact : hsum (q11EdgeS002G004082P05LogY ^ 2) 0 6 = q11EdgeS002G004082P05LogH0 := by
  have hBridge1 : q11EdgeS002G004082P05LogY = N3.frac (183816643415) (2382839898967) := rfl
  have hInt2 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183816643415 : Int) * (183816643415 : Int) * (5677925984109062767667089 : Int) = (33788558396357262862225 : Int) * 2382839898967 * 2382839898967 := rfl
  have hBridge6 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) = N3.frac (33788558396357262862225) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P05LogY ^ 2) = (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) := pow_two q11EdgeS002G004082P05LogY
  have hBridge8 : (q11EdgeS002G004082P05LogY ^ 2) = N3.frac (33788558396357262862225) (5677925984109062767667089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P05LogH0 = N3.frac (4097751088052035599859619038174974500808352576325720757200740092746190262327714782193388839060815776871883597018283760626435132) (4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P05LogH1 = N3.frac (240949139741579370613595851488381782761440913915769103496652358082839340334055820780760852876933183111) (720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013) := rfl
  have hInt19 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33788558396357262862225 : Int) * (240949139741579370613595851488381782761440913915769103496652358082839340334055820780760852876933183111 : Int) * (4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157 : Int) = (8141324078710401092561137922345958690779657758989473924019973494070555933517834044357024060918077715448229724634315889881975 : Int) * 5677925984109062767667089 * 720264719092676910641787639714714655332986385905486857601332086489678010534160271846334855879241729013 := rfl
  have hBridge23 : ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH1) = N3.frac (8141324078710401092561137922345958690779657758989473924019973494070555933517834044357024060918077715448229724634315889881975) (4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157 + (8141324078710401092561137922345958690779657758989473924019973494070555933517834044357024060918077715448229724634315889881975 : Int) * 1) * (4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157 : Int) = (4097751088052035599859619038174974500808352576325720757200740092746190262327714782193388839060815776871883597018283760626435132 : Int) * 1 * 4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH1)) = N3.frac (4097751088052035599859619038174974500808352576325720757200740092746190262327714782193388839060815776871883597018283760626435132) (4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4097751088052035599859619038174974500808352576325720757200740092746190262327714782193388839060815776871883597018283760626435132 : Int) * 4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157 = (4097751088052035599859619038174974500808352576325720757200740092746190262327714782193388839060815776871883597018283760626435132 : Int) * 4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P05LogY ^ 2) * q11EdgeS002G004082P05LogH1)) = q11EdgeS002G004082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P05LogY ^ 2) 0 5 q11EdgeS002G004082P05LogH1 q11EdgeS002G004082P05LogH0 q11EdgeS002G004082P05LogH1_exact hBridge32
theorem q11EdgeS002G004082P05LogP0_exact : (q11EdgeS002G004082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P05LogP0 := by
  have hBridge1 : q11EdgeS002G004082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082P05LogP1_exact : (q11EdgeS002G004082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P05LogP1 := by
  have hBridge1 : q11EdgeS002G004082P05LogP1 = N3.frac (33788558396357262862225) (5677925984109062767667089) := rfl
  have hBridge2 : q11EdgeS002G004082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P05LogY = N3.frac (183816643415) (2382839898967) := rfl
  have hInt4 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183816643415 : Int) * (183816643415 : Int) * (5677925984109062767667089 : Int) = (33788558396357262862225 : Int) * 2382839898967 * 2382839898967 := rfl
  have hBridge8 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) = N3.frac (33788558396357262862225) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P05LogY ^ 2) = (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) := pow_two q11EdgeS002G004082P05LogY
  have hBridge10 : (q11EdgeS002G004082P05LogY ^ 2) = N3.frac (33788558396357262862225) (5677925984109062767667089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33788558396357262862225 : Int) * (5677925984109062767667089 : Int) = (33788558396357262862225 : Int) * 1 * 5677925984109062767667089 := rfl
  have hBridge15 : (q11EdgeS002G004082P05LogP0 * (q11EdgeS002G004082P05LogY ^ 2)) = N3.frac (33788558396357262862225) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33788558396357262862225 : Int) * 5677925984109062767667089 = (33788558396357262862225 : Int) * 5677925984109062767667089 := rfl
  have hBridge19 : (q11EdgeS002G004082P05LogP0 * (q11EdgeS002G004082P05LogY ^ 2)) = q11EdgeS002G004082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P05LogY ^ 2) 0 q11EdgeS002G004082P05LogP0 q11EdgeS002G004082P05LogP1 q11EdgeS002G004082P05LogP0_exact hBridge19
theorem q11EdgeS002G004082P05LogP2_exact : (q11EdgeS002G004082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P05LogP2 := by
  have hBridge1 : q11EdgeS002G004082P05LogP2 = N3.frac (1141666678504044886982150666734925199331950625) (32238843481020868900859734076772357433795533733921) := rfl
  have hBridge2 : q11EdgeS002G004082P05LogP1 = N3.frac (33788558396357262862225) (5677925984109062767667089) := rfl
  have hBridge3 : q11EdgeS002G004082P05LogY = N3.frac (183816643415) (2382839898967) := rfl
  have hInt4 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183816643415 : Int) * (183816643415 : Int) * (5677925984109062767667089 : Int) = (33788558396357262862225 : Int) * 2382839898967 * 2382839898967 := rfl
  have hBridge8 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) = N3.frac (33788558396357262862225) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P05LogY ^ 2) = (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) := pow_two q11EdgeS002G004082P05LogY
  have hBridge10 : (q11EdgeS002G004082P05LogY ^ 2) = N3.frac (33788558396357262862225) (5677925984109062767667089) := hBridge9.trans hBridge8
  have hInt11 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32238843481020868900859734076772357433795533733921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33788558396357262862225 : Int) * (33788558396357262862225 : Int) * (32238843481020868900859734076772357433795533733921 : Int) = (1141666678504044886982150666734925199331950625 : Int) * 5677925984109062767667089 * 5677925984109062767667089 := rfl
  have hBridge15 : (q11EdgeS002G004082P05LogP1 * (q11EdgeS002G004082P05LogY ^ 2)) = N3.frac (1141666678504044886982150666734925199331950625) (32238843481020868900859734076772357433795533733921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32238843481020868900859734076772357433795533733921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32238843481020868900859734076772357433795533733921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1141666678504044886982150666734925199331950625 : Int) * 32238843481020868900859734076772357433795533733921 = (1141666678504044886982150666734925199331950625 : Int) * 32238843481020868900859734076772357433795533733921 := rfl
  have hBridge19 : (q11EdgeS002G004082P05LogP1 * (q11EdgeS002G004082P05LogY ^ 2)) = q11EdgeS002G004082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P05LogY ^ 2) 1 q11EdgeS002G004082P05LogP1 q11EdgeS002G004082P05LogP2 q11EdgeS002G004082P05LogP1_exact hBridge19
theorem q11EdgeS002G004082P05LogP3_exact : (q11EdgeS002G004082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P05LogP3 := by
  have hBridge1 : q11EdgeS002G004082P05LogP3 = N3.frac (38575271235809153691270881970206474540003465353485808838179877640625) (183049767098513459874875229859818760817785823607361343472680494822434625969) := rfl
  have hBridge2 : q11EdgeS002G004082P05LogP2 = N3.frac (1141666678504044886982150666734925199331950625) (32238843481020868900859734076772357433795533733921) := rfl
  have hBridge3 : q11EdgeS002G004082P05LogY = N3.frac (183816643415) (2382839898967) := rfl
  have hInt4 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183816643415 : Int) * (183816643415 : Int) * (5677925984109062767667089 : Int) = (33788558396357262862225 : Int) * 2382839898967 * 2382839898967 := rfl
  have hBridge8 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) = N3.frac (33788558396357262862225) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P05LogY ^ 2) = (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) := pow_two q11EdgeS002G004082P05LogY
  have hBridge10 : (q11EdgeS002G004082P05LogY ^ 2) = N3.frac (33788558396357262862225) (5677925984109062767667089) := hBridge9.trans hBridge8
  have hInt11 : (32238843481020868900859734076772357433795533733921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183049767098513459874875229859818760817785823607361343472680494822434625969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1141666678504044886982150666734925199331950625 : Int) * (33788558396357262862225 : Int) * (183049767098513459874875229859818760817785823607361343472680494822434625969 : Int) = (38575271235809153691270881970206474540003465353485808838179877640625 : Int) * 32238843481020868900859734076772357433795533733921 * 5677925984109062767667089 := rfl
  have hBridge15 : (q11EdgeS002G004082P05LogP2 * (q11EdgeS002G004082P05LogY ^ 2)) = N3.frac (38575271235809153691270881970206474540003465353485808838179877640625) (183049767098513459874875229859818760817785823607361343472680494822434625969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183049767098513459874875229859818760817785823607361343472680494822434625969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183049767098513459874875229859818760817785823607361343472680494822434625969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38575271235809153691270881970206474540003465353485808838179877640625 : Int) * 183049767098513459874875229859818760817785823607361343472680494822434625969 = (38575271235809153691270881970206474540003465353485808838179877640625 : Int) * 183049767098513459874875229859818760817785823607361343472680494822434625969 := rfl
  have hBridge19 : (q11EdgeS002G004082P05LogP2 * (q11EdgeS002G004082P05LogY ^ 2)) = q11EdgeS002G004082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P05LogY ^ 2) 2 q11EdgeS002G004082P05LogP2 q11EdgeS002G004082P05LogP3 q11EdgeS002G004082P05LogP2_exact hBridge19
theorem q11EdgeS002G004082P05LogP4_exact : (q11EdgeS002G004082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P05LogP4 := by
  have hBridge1 : q11EdgeS002G004082P05LogP4 = N3.frac (1303402804806458187621656042066343356462670439407006262379738671458839859382789967437890625) (1039343028993761775817875381983715231360730715592333127851850052654658023858817131091392288426034241) := rfl
  have hBridge2 : q11EdgeS002G004082P05LogP3 = N3.frac (38575271235809153691270881970206474540003465353485808838179877640625) (183049767098513459874875229859818760817785823607361343472680494822434625969) := rfl
  have hBridge3 : q11EdgeS002G004082P05LogY = N3.frac (183816643415) (2382839898967) := rfl
  have hInt4 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183816643415 : Int) * (183816643415 : Int) * (5677925984109062767667089 : Int) = (33788558396357262862225 : Int) * 2382839898967 * 2382839898967 := rfl
  have hBridge8 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) = N3.frac (33788558396357262862225) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P05LogY ^ 2) = (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) := pow_two q11EdgeS002G004082P05LogY
  have hBridge10 : (q11EdgeS002G004082P05LogY ^ 2) = N3.frac (33788558396357262862225) (5677925984109062767667089) := hBridge9.trans hBridge8
  have hInt11 : (183049767098513459874875229859818760817785823607361343472680494822434625969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1039343028993761775817875381983715231360730715592333127851850052654658023858817131091392288426034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38575271235809153691270881970206474540003465353485808838179877640625 : Int) * (33788558396357262862225 : Int) * (1039343028993761775817875381983715231360730715592333127851850052654658023858817131091392288426034241 : Int) = (1303402804806458187621656042066343356462670439407006262379738671458839859382789967437890625 : Int) * 183049767098513459874875229859818760817785823607361343472680494822434625969 * 5677925984109062767667089 := rfl
  have hBridge15 : (q11EdgeS002G004082P05LogP3 * (q11EdgeS002G004082P05LogY ^ 2)) = N3.frac (1303402804806458187621656042066343356462670439407006262379738671458839859382789967437890625) (1039343028993761775817875381983715231360730715592333127851850052654658023858817131091392288426034241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1039343028993761775817875381983715231360730715592333127851850052654658023858817131091392288426034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1039343028993761775817875381983715231360730715592333127851850052654658023858817131091392288426034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1303402804806458187621656042066343356462670439407006262379738671458839859382789967437890625 : Int) * 1039343028993761775817875381983715231360730715592333127851850052654658023858817131091392288426034241 = (1303402804806458187621656042066343356462670439407006262379738671458839859382789967437890625 : Int) * 1039343028993761775817875381983715231360730715592333127851850052654658023858817131091392288426034241 := rfl
  have hBridge19 : (q11EdgeS002G004082P05LogP3 * (q11EdgeS002G004082P05LogY ^ 2)) = q11EdgeS002G004082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P05LogY ^ 2) 3 q11EdgeS002G004082P05LogP3 q11EdgeS002G004082P05LogP4 q11EdgeS002G004082P05LogP3_exact hBridge19
theorem q11EdgeS002G004082P05LogP5_exact : (q11EdgeS002G004082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P05LogP5 := by
  have hBridge1 : q11EdgeS002G004082P05LogP5 = N3.frac (44040101784178859367063897770859373909008670966876077800504943516822753876780731376619117951546312854603994140625) (5901312790726298988119852669917212903488561210053003294771601903682712419039245235424288333333185713068449303454039602794449) := rfl
  have hBridge2 : q11EdgeS002G004082P05LogP4 = N3.frac (1303402804806458187621656042066343356462670439407006262379738671458839859382789967437890625) (1039343028993761775817875381983715231360730715592333127851850052654658023858817131091392288426034241) := rfl
  have hBridge3 : q11EdgeS002G004082P05LogY = N3.frac (183816643415) (2382839898967) := rfl
  have hInt4 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183816643415 : Int) * (183816643415 : Int) * (5677925984109062767667089 : Int) = (33788558396357262862225 : Int) * 2382839898967 * 2382839898967 := rfl
  have hBridge8 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) = N3.frac (33788558396357262862225) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P05LogY ^ 2) = (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) := pow_two q11EdgeS002G004082P05LogY
  have hBridge10 : (q11EdgeS002G004082P05LogY ^ 2) = N3.frac (33788558396357262862225) (5677925984109062767667089) := hBridge9.trans hBridge8
  have hInt11 : (1039343028993761775817875381983715231360730715592333127851850052654658023858817131091392288426034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5901312790726298988119852669917212903488561210053003294771601903682712419039245235424288333333185713068449303454039602794449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1303402804806458187621656042066343356462670439407006262379738671458839859382789967437890625 : Int) * (33788558396357262862225 : Int) * (5901312790726298988119852669917212903488561210053003294771601903682712419039245235424288333333185713068449303454039602794449 : Int) = (44040101784178859367063897770859373909008670966876077800504943516822753876780731376619117951546312854603994140625 : Int) * 1039343028993761775817875381983715231360730715592333127851850052654658023858817131091392288426034241 * 5677925984109062767667089 := rfl
  have hBridge15 : (q11EdgeS002G004082P05LogP4 * (q11EdgeS002G004082P05LogY ^ 2)) = N3.frac (44040101784178859367063897770859373909008670966876077800504943516822753876780731376619117951546312854603994140625) (5901312790726298988119852669917212903488561210053003294771601903682712419039245235424288333333185713068449303454039602794449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5901312790726298988119852669917212903488561210053003294771601903682712419039245235424288333333185713068449303454039602794449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5901312790726298988119852669917212903488561210053003294771601903682712419039245235424288333333185713068449303454039602794449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44040101784178859367063897770859373909008670966876077800504943516822753876780731376619117951546312854603994140625 : Int) * 5901312790726298988119852669917212903488561210053003294771601903682712419039245235424288333333185713068449303454039602794449 = (44040101784178859367063897770859373909008670966876077800504943516822753876780731376619117951546312854603994140625 : Int) * 5901312790726298988119852669917212903488561210053003294771601903682712419039245235424288333333185713068449303454039602794449 := rfl
  have hBridge19 : (q11EdgeS002G004082P05LogP4 * (q11EdgeS002G004082P05LogY ^ 2)) = q11EdgeS002G004082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P05LogY ^ 2) 4 q11EdgeS002G004082P05LogP4 q11EdgeS002G004082P05LogP5 q11EdgeS002G004082P05LogP4_exact hBridge19
theorem q11EdgeS002G004082P05LogP6_exact : (q11EdgeS002G004082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P05LogP6 := by
  have hBridge1 : q11EdgeS002G004082P05LogP6 = N3.frac (1488051550916245071448806177412869182440620286555346060959769928026737406418223185094509935016174300909296828070430781653096816650390625) (33507217234820020762624421736341185599077179239239399501613819359264893587206424086775244504411958859222005317455407076050679981863011364768929188961) := rfl
  have hBridge2 : q11EdgeS002G004082P05LogP5 = N3.frac (44040101784178859367063897770859373909008670966876077800504943516822753876780731376619117951546312854603994140625) (5901312790726298988119852669917212903488561210053003294771601903682712419039245235424288333333185713068449303454039602794449) := rfl
  have hBridge3 : q11EdgeS002G004082P05LogY = N3.frac (183816643415) (2382839898967) := rfl
  have hInt4 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183816643415 : Int) * (183816643415 : Int) * (5677925984109062767667089 : Int) = (33788558396357262862225 : Int) * 2382839898967 * 2382839898967 := rfl
  have hBridge8 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) = N3.frac (33788558396357262862225) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P05LogY ^ 2) = (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) := pow_two q11EdgeS002G004082P05LogY
  have hBridge10 : (q11EdgeS002G004082P05LogY ^ 2) = N3.frac (33788558396357262862225) (5677925984109062767667089) := hBridge9.trans hBridge8
  have hInt11 : (5901312790726298988119852669917212903488561210053003294771601903682712419039245235424288333333185713068449303454039602794449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33507217234820020762624421736341185599077179239239399501613819359264893587206424086775244504411958859222005317455407076050679981863011364768929188961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44040101784178859367063897770859373909008670966876077800504943516822753876780731376619117951546312854603994140625 : Int) * (33788558396357262862225 : Int) * (33507217234820020762624421736341185599077179239239399501613819359264893587206424086775244504411958859222005317455407076050679981863011364768929188961 : Int) = (1488051550916245071448806177412869182440620286555346060959769928026737406418223185094509935016174300909296828070430781653096816650390625 : Int) * 5901312790726298988119852669917212903488561210053003294771601903682712419039245235424288333333185713068449303454039602794449 * 5677925984109062767667089 := rfl
  have hBridge15 : (q11EdgeS002G004082P05LogP5 * (q11EdgeS002G004082P05LogY ^ 2)) = N3.frac (1488051550916245071448806177412869182440620286555346060959769928026737406418223185094509935016174300909296828070430781653096816650390625) (33507217234820020762624421736341185599077179239239399501613819359264893587206424086775244504411958859222005317455407076050679981863011364768929188961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33507217234820020762624421736341185599077179239239399501613819359264893587206424086775244504411958859222005317455407076050679981863011364768929188961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33507217234820020762624421736341185599077179239239399501613819359264893587206424086775244504411958859222005317455407076050679981863011364768929188961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1488051550916245071448806177412869182440620286555346060959769928026737406418223185094509935016174300909296828070430781653096816650390625 : Int) * 33507217234820020762624421736341185599077179239239399501613819359264893587206424086775244504411958859222005317455407076050679981863011364768929188961 = (1488051550916245071448806177412869182440620286555346060959769928026737406418223185094509935016174300909296828070430781653096816650390625 : Int) * 33507217234820020762624421736341185599077179239239399501613819359264893587206424086775244504411958859222005317455407076050679981863011364768929188961 := rfl
  have hBridge19 : (q11EdgeS002G004082P05LogP5 * (q11EdgeS002G004082P05LogY ^ 2)) = q11EdgeS002G004082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P05LogY ^ 2) 5 q11EdgeS002G004082P05LogP5 q11EdgeS002G004082P05LogP6 q11EdgeS002G004082P05LogP5_exact hBridge19
def q11EdgeS002G004082P05LogPositive : QI := ⟨((932097776419 : Rat) / 1099511627776), ((932097776421 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G004082P05LogPositive_exact : logPos q11EdgeS002G004082P05LogArgument q11EdgeS002G004082P05LogK = q11EdgeS002G004082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082P05LogArgument q11EdgeS002G004082P05LogK q11EdgeS002G004082P05LogDown q11EdgeS002G004082P05LogUp q11EdgeS002G004082P05LogY q11EdgeS002G004082P05LogH0 q11EdgeS002G004082P05LogP6 q11EdgeS002G004082P05LogPositive
    q11EdgeS002G004082P05LogDown_exact q11EdgeS002G004082P05LogUp_exact q11EdgeS002G004082P05LogY_exact q11EdgeS002G004082P05LogH0_exact q11EdgeS002G004082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P05LogDown = N3.frac (1283328271191) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082P05LogUp = N3.frac (160416033899) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G004082P05LogY = N3.frac (183816643415) (2382839898967) := rfl
  have hBridge7 : q11EdgeS002G004082P05LogH0 = N3.frac (4097751088052035599859619038174974500808352576325720757200740092746190262327714782193388839060815776871883597018283760626435132) (4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157) := rfl
  have hBridge8 : q11EdgeS002G004082P05LogP6 = N3.frac (1488051550916245071448806177412869182440620286555346060959769928026737406418223185094509935016174300909296828070430781653096816650390625) (33507217234820020762624421736341185599077179239239399501613819359264893587206424086775244504411958859222005317455407076050679981863011364768929188961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1283328271191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1283328271190 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2382839898967 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382839898966 rfl
  have hInt15 : (0 : Int) * 2382839898967 ≤ (183816643415 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183816643415 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G004082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9744885316800654933113131440005812559075617957512805289490538025661857112784937959802538707713224868573256211729865179116763974557704888819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (183816643415 : Int) * (4097751088052035599859619038174974500808352576325720757200740092746190262327714782193388839060815776871883597018283760626435132 : Int) * (9744885316800654933113131440005812559075617957512805289490538025661857112784937959802538707713224868573256211729865179116763974557704888819 : Int) = (753234850555889294824281216797954560191806574776061583319232235202420483550038855990266547800082797156265231292497423262354643681472455780 : Int) * 2382839898967 * 4089609763973325198767057900252628542117572918566731283276720119252119706394196948149031814999897699156435367293649444736553157 := rfl
  have hBridge21 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogH0) = N3.frac (753234850555889294824281216797954560191806574776061583319232235202420483550038855990266547800082797156265231292497423262354643681472455780) (9744885316800654933113131440005812559075617957512805289490538025661857112784937959802538707713224868573256211729865179116763974557704888819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9744885316800654933113131440005812559075617957512805289490538025661857112784937959802538707713224868573256211729865179116763974557704888819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9744885316800654933113131440005812559075617957512805289490538025661857112784937959802538707713224868573256211729865179116763974557704888819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (753234850555889294824281216797954560191806574776061583319232235202420483550038855990266547800082797156265231292497423262354643681472455780 : Int) * (9744885316800654933113131440005812559075617957512805289490538025661857112784937959802538707713224868573256211729865179116763974557704888819 : Int) = (1506469701111778589648562433595909120383613149552123166638464470404840967100077711980533095600165594312530462584994846524709287362944911560 : Int) * 1 * 9744885316800654933113131440005812559075617957512805289490538025661857112784937959802538707713224868573256211729865179116763974557704888819 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogH0)) = N3.frac (1506469701111778589648562433595909120383613149552123166638464470404840967100077711980533095600165594312530462584994846524709287362944911560) (9744885316800654933113131440005812559075617957512805289490538025661857112784937959802538707713224868573256211729865179116763974557704888819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33507217234820020762624421736341185599077179239239399501613819359264893587206424086775244504411958859222005317455407076050679981863011364768929188961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79842334130483859388440819379990029405146061146864560630351223475481747710728961774704878855729714033855123726868578958624459173354107392860368011924606491703287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183816643415 : Int) * (1488051550916245071448806177412869182440620286555346060959769928026737406418223185094509935016174300909296828070430781653096816650390625 : Int) * (79842334130483859388440819379990029405146061146864560630351223475481747710728961774704878855729714033855123726868578958624459173354107392860368011924606491703287 : Int) = (273528641317909136829256402540950601740730078625159165549366881520531004421420463572403075799042933727731125303812937496567021776696488236083984375 : Int) * 2382839898967 * 33507217234820020762624421736341185599077179239239399501613819359264893587206424086775244504411958859222005317455407076050679981863011364768929188961 := rfl
  have hBridge31 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogP6) = N3.frac (273528641317909136829256402540950601740730078625159165549366881520531004421420463572403075799042933727731125303812937496567021776696488236083984375) (79842334130483859388440819379990029405146061146864560630351223475481747710728961774704878855729714033855123726868578958624459173354107392860368011924606491703287) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2382839898967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (183816643415 : Int) * (183816643415 : Int) * (5677925984109062767667089 : Int) = (33788558396357262862225 : Int) * 2382839898967 * 2382839898967 := rfl
  have hBridge36 : (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) = N3.frac (33788558396357262862225) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G004082P05LogY ^ 2) = (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogY) := pow_two q11EdgeS002G004082P05LogY
  have hBridge38 : (q11EdgeS002G004082P05LogY ^ 2) = N3.frac (33788558396357262862225) (5677925984109062767667089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5677925984109062767667089 - (33788558396357262862225 : Int) * 1) * (5677925984109062767667089 : Int) = (5644137425712705504804864 : Int) * 1 * 5677925984109062767667089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G004082P05LogY ^ 2)) = N3.frac (5644137425712705504804864) (5677925984109062767667089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (79842334130483859388440819379990029405146061146864560630351223475481747710728961774704878855729714033855123726868578958624459173354107392860368011924606491703287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5677925984109062767667089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79367203356180073854935952001063307137469660238346956192236590917863642782976804501954304972135187654247900246183245883951898348665367584342870578012152882266112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5644137425712705504804864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (273528641317909136829256402540950601740730078625159165549366881520531004421420463572403075799042933727731125303812937496567021776696488236083984375 : Int) * 5677925984109062767667089 * (79367203356180073854935952001063307137469660238346956192236590917863642782976804501954304972135187654247900246183245883951898348665367584342870578012152882266112 : Int) = (273528641317909136829256402540950601740730078625159165549366881520531004421420463572403075799042933727731125303812937496567021776696488236083984375 : Int) * 79842334130483859388440819379990029405146061146864560630351223475481747710728961774704878855729714033855123726868578958624459173354107392860368011924606491703287 * (5644137425712705504804864 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogP6) / ((1 : Rat) - (q11EdgeS002G004082P05LogY ^ 2))) = N3.frac (273528641317909136829256402540950601740730078625159165549366881520531004421420463572403075799042933727731125303812937496567021776696488236083984375) (79367203356180073854935952001063307137469660238346956192236590917863642782976804501954304972135187654247900246183245883951898348665367584342870578012152882266112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79367203356180073854935952001063307137469660238346956192236590917863642782976804501954304972135187654247900246183245883951898348665367584342870578012152882266112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39683601678090036927467976000531653568734830119173478096118295458931821391488402250977152486067593827123950123091622941975949174332683792171435289006076441133056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (273528641317909136829256402540950601740730078625159165549366881520531004421420463572403075799042933727731125303812937496567021776696488236083984375 : Int) * (39683601678090036927467976000531653568734830119173478096118295458931821391488402250977152486067593827123950123091622941975949174332683792171435289006076441133056 : Int) = (273528641317909136829256402540950601740730078625159165549366881520531004421420463572403075799042933727731125303812937496567021776696488236083984375 : Int) * 1 * 79367203356180073854935952001063307137469660238346956192236590917863642782976804501954304972135187654247900246183245883951898348665367584342870578012152882266112 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogP6) / ((1 : Rat) - (q11EdgeS002G004082P05LogY ^ 2)))) = N3.frac (273528641317909136829256402540950601740730078625159165549366881520531004421420463572403075799042933727731125303812937496567021776696488236083984375) (39683601678090036927467976000531653568734830119173478096118295458931821391488402250977152486067593827123950123091622941975949174332683792171435289006076441133056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G004082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G004082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G004082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G004082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((160416033899 : Int) * 1099511627776 - (1283328271191 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G004082P05LogUp - q11EdgeS002G004082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1283328271191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1283328271191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1283328271191 : Int) = (1 : Int) * 1099511627776 * (1283328271191 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G004082P05LogUp - q11EdgeS002G004082P05LogDown) / q11EdgeS002G004082P05LogDown) = N3.frac (1) (1283328271191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9744885316800654933113131440005812559075617957512805289490538025661857112784937959802538707713224868573256211729865179116763974557704888819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39683601678090036927467976000531653568734830119173478096118295458931821391488402250977152486067593827123950123091622941975949174332683792171435289006076441133056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1506469701111778589648562433595909120383613149552123166638464470404840967100077711980533095600165594312530462584994846524709287362944911560 : Int) * 39683601678090036927467976000531653568734830119173478096118295458931821391488402250977152486067593827123950123091622941975949174332683792171435289006076441133056 - (273528641317909136829256402540950601740730078625159165549366881520531004421420463572403075799042933727731125303812937496567021776696488236083984375 : Int) * 9744885316800654933113131440005812559075617957512805289490538025661857112784937959802538707713224868573256211729865179116763974557704888819) * (9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936 : Int) = (1417120336791140630709400826071936846462066512185030863750950670181929874607371868605066641977629290342926474776248043185887367414451927485613455274833217855914015 : Int) * 9744885316800654933113131440005812559075617957512805289490538025661857112784937959802538707713224868573256211729865179116763974557704888819 * 39683601678090036927467976000531653568734830119173478096118295458931821391488402250977152486067593827123950123091622941975949174332683792171435289006076441133056 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogP6) / ((1 : Rat) - (q11EdgeS002G004082P05LogY ^ 2))))) = N3.frac (1417120336791140630709400826071936846462066512185030863750950670181929874607371868605066641977629290342926474776248043185887367414451927485613455274833217855914015) (9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G004082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4371124261683844819185782650052457797230599287762200088597930074221253748623762569415913688793952071221176375596125078008863572726654985423851753120614842368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1417120336791140630709400826071936846462066512185030863750950670181929874607371868605066641977629290342926474776248043185887367414451927485613455274833217855914015 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936) * (4371124261683844819185782650052457797230599287762200088597930074221253748623762569415913688793952071221176375596125078008863572726654985423851753120614842368000000000000000000000 : Int) = (3705568092090672521521449959085825170428651740988889413394623266477444140282319685025410503132882622693996754341456286429771846830254626214373409260501486275693685252984345276331 : Int) * 9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogP6) / ((1 : Rat) - (q11EdgeS002G004082P05LogY ^ 2))))) + ((q11EdgeS002G004082P05LogK : Rat) * L2.lo)) = N3.frac (3705568092090672521521449959085825170428651740988889413394623266477444140282319685025410503132882622693996754341456286429771846830254626214373409260501486275693685252984345276331) (4371124261683844819185782650052457797230599287762200088597930074221253748623762569415913688793952071221176375596125078008863572726654985423851753120614842368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9744885316800654933113131440005812559075617957512805289490538025661857112784937959802538707713224868573256211729865179116763974557704888819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39683601678090036927467976000531653568734830119173478096118295458931821391488402250977152486067593827123950123091622941975949174332683792171435289006076441133056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1506469701111778589648562433595909120383613149552123166638464470404840967100077711980533095600165594312530462584994846524709287362944911560 : Int) * 39683601678090036927467976000531653568734830119173478096118295458931821391488402250977152486067593827123950123091622941975949174332683792171435289006076441133056 + (273528641317909136829256402540950601740730078625159165549366881520531004421420463572403075799042933727731125303812937496567021776696488236083984375 : Int) * 9744885316800654933113131440005812559075617957512805289490538025661857112784937959802538707713224868573256211729865179116763974557704888819) * (9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936 : Int) = (1417120336791267000941689700093151962920040431363035081047275493716413682106634353929109338231799740563945632611630254965777728991575341449674289052398288656695265 : Int) * 9744885316800654933113131440005812559075617957512805289490538025661857112784937959802538707713224868573256211729865179116763974557704888819 * 39683601678090036927467976000531653568734830119173478096118295458931821391488402250977152486067593827123950123091622941975949174332683792171435289006076441133056 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogP6) / ((1 : Rat) - (q11EdgeS002G004082P05LogY ^ 2))))) = N3.frac (1417120336791267000941689700093151962920040431363035081047275493716413682106634353929109338231799740563945632611630254965777728991575341449674289052398288656695265) (9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1283328271191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1417120336791267000941689700093151962920040431363035081047275493716413682106634353929109338231799740563945632611630254965777728991575341449674289052398288656695265 : Int) * 1283328271191 + (1 : Int) * 9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936) * (9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936 : Int) = (1417120336798410077419800319790492031955214720598855598955500827684554938353531349778331532069664848423982309519528458035150933903497804756097980753696963184852961 : Int) * 9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936 * 1283328271191 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogP6) / ((1 : Rat) - (q11EdgeS002G004082P05LogY ^ 2))))) + ((q11EdgeS002G004082P05LogUp - q11EdgeS002G004082P05LogDown) / q11EdgeS002G004082P05LogDown)) = N3.frac (1417120336798410077419800319790492031955214720598855598955500827684554938353531349778331532069664848423982309519528458035150933903497804756097980753696963184852961) (9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G004082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4371124261683844819185782650052457797230599287762200088597930074221253748623762569415913688793952071221176375596125078008863572726654985423851753120614842368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1417120336798410077419800319790492031955214720598855598955500827684554938353531349778331532069664848423982309519528458035150933903497804756097980753696963184852961 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936) * (4371124261683844819185782650052457797230599287762200088597930074221253748623762569415913688793952071221176375596125078008863572726654985423851753120614842368000000000000000000000 : Int) = (3705568092094138863836917033339953618926134665865077475670952260875634704049925851590484537267494410013671988643768197547005694909688087484744355066115287890898757442201151524949 : Int) * 9166911987638798530245102456122811974377745757529073440203326251013250741433820919975722224281614174065632478434164899596444259270849955991601551760403657901735936 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogP6) / ((1 : Rat) - (q11EdgeS002G004082P05LogY ^ 2))))) + ((q11EdgeS002G004082P05LogUp - q11EdgeS002G004082P05LogDown) / q11EdgeS002G004082P05LogDown)) + ((q11EdgeS002G004082P05LogK : Rat) * L2.hi)) = N3.frac (3705568092094138863836917033339953618926134665865077475670952260875634704049925851590484537267494410013671988643768197547005694909688087484744355066115287890898757442201151524949) (4371124261683844819185782650052457797230599287762200088597930074221253748623762569415913688793952071221176375596125078008863572726654985423851753120614842368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4371124261683844819185782650052457797230599287762200088597930074221253748623762569415913688793952071221176375596125078008863572726654985423851753120614842368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (932097776419 : Int) * 4371124261683844819185782650052457797230599287762200088597930074221253748623762569415913688793952071221176375596125078008863572726654985423851753120614842368000000000000000000000 ≤ (3705568092090672521521449959085825170428651740988889413394623266477444140282319685025410503132882622693996754341456286429771846830254626214373409260501486275693685252984345276331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2767178386882718442059107521679123093758317830480588063218568147348736697521429304176236668902388070673635606081890704987805228167072613884582715714295255881023836624314334969856 rfl
  have hInt114 : (3705568092090672521521449959085825170428651740988889413394623266477444140282319685025410503132882622693996754341456286429771846830254626214373409260501486275693685252984345276331 : Int) * 1099511627776 < ((932097776419 : Int)+1) * 4371124261683844819185782650052457797230599287762200088597930074221253748623762569415913688793952071221176375596125078008863572726654985423851753120614842368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603945874801126377126675128373334703472281457281612025379361926872517051102333265239677019891564000547540769514234373021058344559582371539269037406319586486976163375685665030143 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogP6) / ((1 : Rat) - (q11EdgeS002G004082P05LogY ^ 2))))) + ((q11EdgeS002G004082P05LogK : Rat) * L2.lo))) = N3.frac (932097776419) 1099511627776 := root129_rdn_cert (932097776419 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4371124261683844819185782650052457797230599287762200088597930074221253748623762569415913688793952071221176375596125078008863572726654985423851753120614842368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((932097776421 : Int)-1) * 4371124261683844819185782650052457797230599287762200088597930074221253748623762569415913688793952071221176375596125078008863572726654985423851753120614842368000000000000000000000 < (3705568092094138863836917033339953618926134665865077475670952260875634704049925851590484537267494410013671988643768197547005694909688087484744355066115287890898757442201151524949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2207337806906905337762356367283497465910778158064140519080330350291266527757604636058316757801268938861620303068984695241118004707829090527841655339347328330382349618299665383423 rfl
  have hInt118 : (3705568092094138863836917033339953618926134665865077475670952260875634704049925851590484537267494410013671988643768197547005694909688087484744355066115287890898757442201151524949 : Int) * 1099511627776 ≤ (932097776421 : Int) * 4371124261683844819185782650052457797230599287762200088597930074221253748623762569415913688793952071221176375596125078008863572726654985423851753120614842368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2163786454776939481423426282768960331319821129698059569517599723929987220866157933357596930992683132359556072527140382767745568018825894896010097781267514037617650381700334616576 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogP6) / ((1 : Rat) - (q11EdgeS002G004082P05LogY ^ 2))))) + ((q11EdgeS002G004082P05LogUp - q11EdgeS002G004082P05LogDown) / q11EdgeS002G004082P05LogDown)) + ((q11EdgeS002G004082P05LogK : Rat) * L2.hi))) = N3.frac (932097776421) 1099511627776 := root129_rup_cert (932097776421 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G004082P05LogPositive.lo = N3.frac (932097776419) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G004082P05LogPositive.hi = N3.frac (932097776421) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (932097776419 : Int) * 1099511627776 = (932097776419 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogP6) / ((1 : Rat) - (q11EdgeS002G004082P05LogY ^ 2))))) + ((q11EdgeS002G004082P05LogK : Rat) * L2.lo))) = q11EdgeS002G004082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (932097776421 : Int) * 1099511627776 = (932097776421 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082P05LogY * q11EdgeS002G004082P05LogP6) / ((1 : Rat) - (q11EdgeS002G004082P05LogY ^ 2))))) + ((q11EdgeS002G004082P05LogUp - q11EdgeS002G004082P05LogDown) / q11EdgeS002G004082P05LogDown)) + ((q11EdgeS002G004082P05LogK : Rat) * L2.hi))) = q11EdgeS002G004082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G004082P05LogValue : QI := ⟨((932097776419 : Rat) / 1099511627776), ((932097776421 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G004082P05LogValue_exact : logI q11EdgeS002G004082P05LogArgument = q11EdgeS002G004082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082P05LogArgument q11EdgeS002G004082P05LogK q11EdgeS002G004082P05LogPositive q11EdgeS002G004082P05LogValue q11EdgeS002G004082P05LogK_exact q11EdgeS002G004082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P05LogArgument = N3.frac (23540676048540740836303530512736062876249) (10084421742324269467946349831244506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10084421742324269467946349831244506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10084421742324269467946349831244506249999 rfl
  have hInt7 : (0 : Int) * 10084421742324269467946349831244506250000 < (23540676048540740836303530512736062876249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23540676048540740836303530512736062876248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P05LogPositive.lo = N3.frac (932097776419) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G004082P05LogPositive.hi = N3.frac (932097776421) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G004082P05LogValue.lo = N3.frac (932097776419) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G004082P05LogValue.hi = N3.frac (932097776421) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (932097776419 : Int) * 1099511627776 = (932097776419 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G004082P05LogPositive.lo = q11EdgeS002G004082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (932097776421 : Int) * 1099511627776 = (932097776421 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G004082P05LogPositive.hi = q11EdgeS002G004082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082P05AtanMagnitude : Rat := ((152708163642795286693 : Rat) / 14862462965000000000)
def q11EdgeS002G004082P05AtanReduced : Rat := ((14862462965000000000 : Rat) / 152708163642795286693)
def q11EdgeS002G004082P05AtanRatio : Rat := ((14862462965000000000 : Rat) / 152708163642795286693)
def q11EdgeS002G004082P05AtanDown : Rat := ((53505491971 : Rat) / 549755813888)
def q11EdgeS002G004082P05AtanUp : Rat := ((107010983943 : Rat) / 1099511627776)
def q11EdgeS002G004082P05AtanIndex : Nat := 0
theorem q11EdgeS002G004082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082P05AtanArgument = q11EdgeS002G004082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082P05AtanArgument = N3.frac (152708163642795286693) (14862462965000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14862462965000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14862462964999999999 rfl
  have hInt5 : (0 : Int) * 14862462965000000000 ≤ (152708163642795286693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152708163642795286693 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082P05AtanMagnitude = N3.frac (152708163642795286693) (14862462965000000000) := rfl
  have hInt8 : (14862462965000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14862462965000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (152708163642795286693 : Int) * 14862462965000000000 = (152708163642795286693 : Int) * 14862462965000000000 := rfl
  have hBridge11 : q11EdgeS002G004082P05AtanArgument = q11EdgeS002G004082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082P05AtanMagnitude = q11EdgeS002G004082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G004082P05AtanMagnitude = N3.frac (152708163642795286693) (14862462965000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14862462965000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14862462964999999999 rfl
  have hInt5 : (1 : Int) * 14862462965000000000 < (152708163642795286693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137845700677795286692 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14862462965000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (152708163642795286693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (152708163642795286693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14862462965000000000 * (152708163642795286693 : Int) = (14862462965000000000 : Int) * 1 * (152708163642795286693 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082P05AtanMagnitude) = N3.frac (14862462965000000000) (152708163642795286693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082P05AtanReduced = N3.frac (14862462965000000000) (152708163642795286693) := rfl
  have hInt14 : (152708163642795286693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (152708163642795286693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14862462965000000000 : Int) * 152708163642795286693 = (14862462965000000000 : Int) * 152708163642795286693 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082P05AtanMagnitude) = q11EdgeS002G004082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082P05AtanIndex_exact : atIdx q11EdgeS002G004082P05AtanReduced = q11EdgeS002G004082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G004082P05AtanReduced = N3.frac (14862462965000000000) (152708163642795286693) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (152708163642795286693 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152708163642795286692 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14862462965000000000 : Int) * 8 < (1 : Int) * 152708163642795286693 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33808459922795286692 rfl
  have hBridge13 : q11EdgeS002G004082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G004082P05AtanIndex]
theorem q11EdgeS002G004082P05AtanRatio_exact : (q11EdgeS002G004082P05AtanReduced - (q11EdgeS002G004082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082P05AtanReduced * ((q11EdgeS002G004082P05AtanIndex : Rat) / 4)) = q11EdgeS002G004082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G004082P05AtanReduced = N3.frac (14862462965000000000) (152708163642795286693) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G004082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G004082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G004082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (152708163642795286693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152708163642795286693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14862462965000000000 : Int) * 1 - (0 : Int) * 152708163642795286693) * (152708163642795286693 : Int) = (14862462965000000000 : Int) * 152708163642795286693 * 1 := rfl
  have hBridge16 : (q11EdgeS002G004082P05AtanReduced - ((q11EdgeS002G004082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (14862462965000000000) (152708163642795286693) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (152708163642795286693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14862462965000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 152708163642795286693 * 1 := rfl
  have hBridge22 : (q11EdgeS002G004082P05AtanReduced * ((q11EdgeS002G004082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082P05AtanReduced * ((q11EdgeS002G004082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (152708163642795286693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152708163642795286693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14862462965000000000 : Int) * 1 * (152708163642795286693 : Int) = (14862462965000000000 : Int) * 152708163642795286693 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P05AtanReduced - ((q11EdgeS002G004082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P05AtanReduced * ((q11EdgeS002G004082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14862462965000000000) (152708163642795286693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082P05AtanRatio = N3.frac (14862462965000000000) (152708163642795286693) := rfl
  have hInt35 : (152708163642795286693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (152708163642795286693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14862462965000000000 : Int) * 152708163642795286693 = (14862462965000000000 : Int) * 152708163642795286693 := rfl
  have hBridge38 : ((q11EdgeS002G004082P05AtanReduced - ((q11EdgeS002G004082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P05AtanReduced * ((q11EdgeS002G004082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082P05AtanDown_exact : rdn q11EdgeS002G004082P05AtanRatio = q11EdgeS002G004082P05AtanDown := by
  have hBridge1 : q11EdgeS002G004082P05AtanRatio = N3.frac (14862462965000000000) (152708163642795286693) := rfl
  have hInt2 : 0 < (152708163642795286693 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (107010983942 : Int) * 152708163642795286693 ≤ (14862462965000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16190667542090716194 rfl
  have hInt4 : (14862462965000000000 : Int) * 1099511627776 < ((107010983942 : Int)+1) * 152708163642795286693 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136517496100704570498 rfl
  have hBridge5 : (rdn q11EdgeS002G004082P05AtanRatio) = N3.frac (107010983942) 1099511627776 := root129_rdn_cert (107010983942 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P05AtanDown = N3.frac (53505491971) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107010983942 : Int) * 549755813888 = (53505491971 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082P05AtanRatio) = q11EdgeS002G004082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082P05AtanUp_exact : rup q11EdgeS002G004082P05AtanRatio = q11EdgeS002G004082P05AtanUp := by
  have hBridge1 : q11EdgeS002G004082P05AtanRatio = N3.frac (14862462965000000000) (152708163642795286693) := rfl
  have hInt2 : 0 < (152708163642795286693 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((107010983943 : Int)-1) * 152708163642795286693 < (14862462965000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16190667542090716193 rfl
  have hInt4 : (14862462965000000000 : Int) * 1099511627776 ≤ (107010983943 : Int) * 152708163642795286693 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136517496100704570499 rfl
  have hBridge5 : (rup q11EdgeS002G004082P05AtanRatio) = N3.frac (107010983943) 1099511627776 := root129_rup_cert (107010983943 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P05AtanUp = N3.frac (107010983943) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107010983943 : Int) * 1099511627776 = (107010983943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082P05AtanRatio) = q11EdgeS002G004082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082P05AtanH0 : Rat := ((8710355552174382194683357545990206173148353207385198112848979133903955797605895098168482441899902757589632137517673055757 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G004082P05AtanH1 : Rat := ((9582569845083816109852212602683120036732531490723592157882144663456670572425745266821273018214683 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G004082P05AtanH2 : Rat := ((19003143345308130627917622434040252602536079665088104645092207632330417917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G004082P05AtanH3 : Rat := ((8976934270100668936516867705347327679093877400559 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G004082P05AtanH4 : Rat := ((3298780464900701521258415 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G004082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P05AtanP1 : Rat := ((2862837671058745464841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G004082P05AtanP2 : Rat := ((8195839530833061700497892680261385167155281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G004082P05AtanP3 : Rat := ((23463358154821323451453718182734434209815656810417630467972975321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G004082P05AtanP4 : Rat := ((67171785615165900932433290818004263216573928400584051030518103872094954189257966188961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G004082P05AtanP5 : Rat := ((192301918291378887874186968637889358777334471356226152971287360146203051631059109234940414662463775187820201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G004082P05AtanP6 : Rat := ((550529175901420300320150615564867946035365124551976628056364541048513613122530487534730699141216015818850498385324090789275053041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G004082P05AtanH6_exact : hsum (-q11EdgeS002G004082P05AtanDown ^ 2) 6 0 = q11EdgeS002G004082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G004082P05AtanDown = N3.frac (53505491971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53505491971 : Int) * (53505491971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2862837671058745464841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P05AtanDown ^ 2) = (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) := pow_two q11EdgeS002G004082P05AtanDown
  have hBridge8 : (q11EdgeS002G004082P05AtanDown ^ 2) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P05AtanDown ^ 2)) = N3.frac (-2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082P05AtanH5_exact : hsum (-q11EdgeS002G004082P05AtanDown ^ 2) 5 1 = q11EdgeS002G004082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G004082P05AtanDown = N3.frac (53505491971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53505491971 : Int) * (53505491971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2862837671058745464841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P05AtanDown ^ 2) = (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) := pow_two q11EdgeS002G004082P05AtanDown
  have hBridge8 : (q11EdgeS002G004082P05AtanDown ^ 2) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P05AtanDown ^ 2)) = N3.frac (-2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2862837671058745464841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH6)) = q11EdgeS002G004082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P05AtanDown ^ 2) 5 0 q11EdgeS002G004082P05AtanH6 q11EdgeS002G004082P05AtanH5 q11EdgeS002G004082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9f09bc6870962a0d : q11EdgeS002G004082P05AtanH4 = N3.frac (3298780464900701521258415) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P05AtanH4_exact : hsum (-q11EdgeS002G004082P05AtanDown ^ 2) 4 2 = q11EdgeS002G004082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G004082P05AtanDown = N3.frac (53505491971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53505491971 : Int) * (53505491971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2862837671058745464841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P05AtanDown ^ 2) = (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) := pow_two q11EdgeS002G004082P05AtanDown
  have hBridge8 : (q11EdgeS002G004082P05AtanDown ^ 2) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P05AtanDown ^ 2)) = N3.frac (-2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P05AtanH4 = N3.frac (3298780464900701521258415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9f09bc6870962a0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2862837671058745464841 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2862837671058745464841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH5) = N3.frac (-2862837671058745464841) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2862837671058745464841 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3298780464900701521258415 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH5)) = N3.frac (3298780464900701521258415) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3298780464900701521258415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3298780464900701521258415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH5)) = q11EdgeS002G004082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P05AtanDown ^ 2) 4 1 q11EdgeS002G004082P05AtanH5 q11EdgeS002G004082P05AtanH4 q11EdgeS002G004082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_35476105ad5c9126 : q11EdgeS002G004082P05AtanH3 = N3.frac (8976934270100668936516867705347327679093877400559) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P05AtanH3_exact : hsum (-q11EdgeS002G004082P05AtanDown ^ 2) 3 3 = q11EdgeS002G004082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G004082P05AtanDown = N3.frac (53505491971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53505491971 : Int) * (53505491971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2862837671058745464841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P05AtanDown ^ 2) = (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) := pow_two q11EdgeS002G004082P05AtanDown
  have hBridge8 : (q11EdgeS002G004082P05AtanDown ^ 2) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P05AtanDown ^ 2)) = N3.frac (-2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P05AtanH3 = N3.frac (8976934270100668936516867705347327679093877400559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_35476105ad5c9126
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P05AtanH4 = N3.frac (3298780464900701521258415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9f09bc6870962a0d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2862837671058745464841 : Int) * (3298780464900701521258415 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9443872983470409981204599583524786432457887015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH4) = N3.frac (-9443872983470409981204599583524786432457887015) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9443872983470409981204599583524786432457887015 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8976934270100668936516867705347327679093877400559 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH4)) = N3.frac (8976934270100668936516867705347327679093877400559) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8976934270100668936516867705347327679093877400559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8976934270100668936516867705347327679093877400559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH4)) = q11EdgeS002G004082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P05AtanDown ^ 2) 3 2 q11EdgeS002G004082P05AtanH4 q11EdgeS002G004082P05AtanH3 q11EdgeS002G004082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1c035795b7713b48 : q11EdgeS002G004082P05AtanH2 = N3.frac (19003143345308130627917622434040252602536079665088104645092207632330417917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P05AtanH2_exact : hsum (-q11EdgeS002G004082P05AtanDown ^ 2) 2 4 = q11EdgeS002G004082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G004082P05AtanDown = N3.frac (53505491971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53505491971 : Int) * (53505491971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2862837671058745464841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P05AtanDown ^ 2) = (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) := pow_two q11EdgeS002G004082P05AtanDown
  have hBridge8 : (q11EdgeS002G004082P05AtanDown ^ 2) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P05AtanDown ^ 2)) = N3.frac (-2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P05AtanH2 = N3.frac (19003143345308130627917622434040252602536079665088104645092207632330417917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1c035795b7713b48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P05AtanH3 = N3.frac (8976934270100668936516867705347327679093877400559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_35476105ad5c9126
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2862837671058745464841 : Int) * (8976934270100668936516867705347327679093877400559 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-25699505599062438170304163238332390331678881153641377163661903208246119 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH3) = N3.frac (-25699505599062438170304163238332390331678881153641377163661903208246119) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-25699505599062438170304163238332390331678881153641377163661903208246119 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19003143345308130627917622434040252602536079665088104645092207632330417917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH3)) = N3.frac (19003143345308130627917622434040252602536079665088104645092207632330417917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19003143345308130627917622434040252602536079665088104645092207632330417917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19003143345308130627917622434040252602536079665088104645092207632330417917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH3)) = q11EdgeS002G004082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P05AtanDown ^ 2) 2 3 q11EdgeS002G004082P05AtanH3 q11EdgeS002G004082P05AtanH2 q11EdgeS002G004082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9b04d84f7f85759d : q11EdgeS002G004082P05AtanH1 = N3.frac (9582569845083816109852212602683120036732531490723592157882144663456670572425745266821273018214683) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P05AtanH1_exact : hsum (-q11EdgeS002G004082P05AtanDown ^ 2) 1 5 = q11EdgeS002G004082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G004082P05AtanDown = N3.frac (53505491971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53505491971 : Int) * (53505491971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2862837671058745464841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P05AtanDown ^ 2) = (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) := pow_two q11EdgeS002G004082P05AtanDown
  have hBridge8 : (q11EdgeS002G004082P05AtanDown ^ 2) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P05AtanDown ^ 2)) = N3.frac (-2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P05AtanH1 = N3.frac (9582569845083816109852212602683120036732531490723592157882144663456670572425745266821273018214683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9b04d84f7f85759d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P05AtanH2 = N3.frac (19003143345308130627917622434040252602536079665088104645092207632330417917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1c035795b7713b48
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2862837671058745464841 : Int) * (19003143345308130627917622434040252602536079665088104645092207632330417917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-54402914637477425953451735699038917822639303502712331527359465584984830998629089727637959956197 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH2) = N3.frac (-54402914637477425953451735699038917822639303502712331527359465584984830998629089727637959956197) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-54402914637477425953451735699038917822639303502712331527359465584984830998629089727637959956197 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9582569845083816109852212602683120036732531490723592157882144663456670572425745266821273018214683 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH2)) = N3.frac (9582569845083816109852212602683120036732531490723592157882144663456670572425745266821273018214683) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9582569845083816109852212602683120036732531490723592157882144663456670572425745266821273018214683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9582569845083816109852212602683120036732531490723592157882144663456670572425745266821273018214683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH2)) = q11EdgeS002G004082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P05AtanDown ^ 2) 1 4 q11EdgeS002G004082P05AtanH2 q11EdgeS002G004082P05AtanH1 q11EdgeS002G004082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_80d67e128e46a772 : q11EdgeS002G004082P05AtanH0 = N3.frac (8710355552174382194683357545990206173148353207385198112848979133903955797605895098168482441899902757589632137517673055757) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P05AtanH0_exact : hsum (-q11EdgeS002G004082P05AtanDown ^ 2) 0 6 = q11EdgeS002G004082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G004082P05AtanDown = N3.frac (53505491971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53505491971 : Int) * (53505491971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2862837671058745464841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P05AtanDown ^ 2) = (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) := pow_two q11EdgeS002G004082P05AtanDown
  have hBridge8 : (q11EdgeS002G004082P05AtanDown ^ 2) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P05AtanDown ^ 2)) = N3.frac (-2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P05AtanH0 = N3.frac (8710355552174382194683357545990206173148353207385198112848979133903955797605895098168482441899902757589632137517673055757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_80d67e128e46a772
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P05AtanH1 = N3.frac (9582569845083816109852212602683120036732531490723592157882144663456670572425745266821273018214683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9b04d84f7f85759d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2862837671058745464841 : Int) * (9582569845083816109852212602683120036732531490723592157882144663456670572425745266821273018214683 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-27433341938057515431642386617641624266129773233219340235234411421575462441326327018745242783376134915645685612766460403 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH1) = N3.frac (-27433341938057515431642386617641624266129773233219340235234411421575462441326327018745242783376134915645685612766460403) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-27433341938057515431642386617641624266129773233219340235234411421575462441326327018745242783376134915645685612766460403 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8710355552174382194683357545990206173148353207385198112848979133903955797605895098168482441899902757589632137517673055757 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH1)) = N3.frac (8710355552174382194683357545990206173148353207385198112848979133903955797605895098168482441899902757589632137517673055757) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8710355552174382194683357545990206173148353207385198112848979133903955797605895098168482441899902757589632137517673055757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8710355552174382194683357545990206173148353207385198112848979133903955797605895098168482441899902757589632137517673055757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P05AtanDown ^ 2)) * q11EdgeS002G004082P05AtanH1)) = q11EdgeS002G004082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P05AtanDown ^ 2) 0 5 q11EdgeS002G004082P05AtanH1 q11EdgeS002G004082P05AtanH0 q11EdgeS002G004082P05AtanH1_exact hBridge33
theorem q11EdgeS002G004082P05AtanP0_exact : (q11EdgeS002G004082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G004082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f4630f9be2c0b88f : q11EdgeS002G004082P05AtanP1 = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P05AtanP1_exact : (q11EdgeS002G004082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G004082P05AtanP1 = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f4630f9be2c0b88f
  have hBridge2 : q11EdgeS002G004082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P05AtanDown = N3.frac (53505491971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53505491971 : Int) * (53505491971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2862837671058745464841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P05AtanDown ^ 2) = (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) := pow_two q11EdgeS002G004082P05AtanDown
  have hBridge10 : (q11EdgeS002G004082P05AtanDown ^ 2) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2862837671058745464841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2862837671058745464841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P05AtanP0 * (q11EdgeS002G004082P05AtanDown ^ 2)) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2862837671058745464841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2862837671058745464841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P05AtanP0 * (q11EdgeS002G004082P05AtanDown ^ 2)) = q11EdgeS002G004082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P05AtanDown ^ 2) 0 q11EdgeS002G004082P05AtanP0 q11EdgeS002G004082P05AtanP1 q11EdgeS002G004082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_122463714445ff01 : q11EdgeS002G004082P05AtanP2 = N3.frac (8195839530833061700497892680261385167155281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P05AtanP2_exact : (q11EdgeS002G004082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G004082P05AtanP2 = N3.frac (8195839530833061700497892680261385167155281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_122463714445ff01
  have hBridge2 : q11EdgeS002G004082P05AtanP1 = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f4630f9be2c0b88f
  have hBridge3 : q11EdgeS002G004082P05AtanDown = N3.frac (53505491971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53505491971 : Int) * (53505491971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2862837671058745464841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P05AtanDown ^ 2) = (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) := pow_two q11EdgeS002G004082P05AtanDown
  have hBridge10 : (q11EdgeS002G004082P05AtanDown ^ 2) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2862837671058745464841 : Int) * (2862837671058745464841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8195839530833061700497892680261385167155281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P05AtanP1 * (q11EdgeS002G004082P05AtanDown ^ 2)) = N3.frac (8195839530833061700497892680261385167155281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8195839530833061700497892680261385167155281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8195839530833061700497892680261385167155281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P05AtanP1 * (q11EdgeS002G004082P05AtanDown ^ 2)) = q11EdgeS002G004082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P05AtanDown ^ 2) 1 q11EdgeS002G004082P05AtanP1 q11EdgeS002G004082P05AtanP2 q11EdgeS002G004082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3496d6d7d0261955 : q11EdgeS002G004082P05AtanP3 = N3.frac (23463358154821323451453718182734434209815656810417630467972975321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P05AtanP3_exact : (q11EdgeS002G004082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G004082P05AtanP3 = N3.frac (23463358154821323451453718182734434209815656810417630467972975321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3496d6d7d0261955
  have hBridge2 : q11EdgeS002G004082P05AtanP2 = N3.frac (8195839530833061700497892680261385167155281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_122463714445ff01
  have hBridge3 : q11EdgeS002G004082P05AtanDown = N3.frac (53505491971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53505491971 : Int) * (53505491971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2862837671058745464841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P05AtanDown ^ 2) = (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) := pow_two q11EdgeS002G004082P05AtanDown
  have hBridge10 : (q11EdgeS002G004082P05AtanDown ^ 2) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8195839530833061700497892680261385167155281 : Int) * (2862837671058745464841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (23463358154821323451453718182734434209815656810417630467972975321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P05AtanP2 * (q11EdgeS002G004082P05AtanDown ^ 2)) = N3.frac (23463358154821323451453718182734434209815656810417630467972975321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23463358154821323451453718182734434209815656810417630467972975321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (23463358154821323451453718182734434209815656810417630467972975321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P05AtanP2 * (q11EdgeS002G004082P05AtanDown ^ 2)) = q11EdgeS002G004082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P05AtanDown ^ 2) 2 q11EdgeS002G004082P05AtanP2 q11EdgeS002G004082P05AtanP3 q11EdgeS002G004082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5ef2fe4cd502705f : q11EdgeS002G004082P05AtanP4 = N3.frac (67171785615165900932433290818004263216573928400584051030518103872094954189257966188961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P05AtanP4_exact : (q11EdgeS002G004082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G004082P05AtanP4 = N3.frac (67171785615165900932433290818004263216573928400584051030518103872094954189257966188961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5ef2fe4cd502705f
  have hBridge2 : q11EdgeS002G004082P05AtanP3 = N3.frac (23463358154821323451453718182734434209815656810417630467972975321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3496d6d7d0261955
  have hBridge3 : q11EdgeS002G004082P05AtanDown = N3.frac (53505491971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53505491971 : Int) * (53505491971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2862837671058745464841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P05AtanDown ^ 2) = (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) := pow_two q11EdgeS002G004082P05AtanDown
  have hBridge10 : (q11EdgeS002G004082P05AtanDown ^ 2) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23463358154821323451453718182734434209815656810417630467972975321 : Int) * (2862837671058745464841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (67171785615165900932433290818004263216573928400584051030518103872094954189257966188961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P05AtanP3 * (q11EdgeS002G004082P05AtanDown ^ 2)) = N3.frac (67171785615165900932433290818004263216573928400584051030518103872094954189257966188961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67171785615165900932433290818004263216573928400584051030518103872094954189257966188961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (67171785615165900932433290818004263216573928400584051030518103872094954189257966188961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P05AtanP3 * (q11EdgeS002G004082P05AtanDown ^ 2)) = q11EdgeS002G004082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P05AtanDown ^ 2) 3 q11EdgeS002G004082P05AtanP3 q11EdgeS002G004082P05AtanP4 q11EdgeS002G004082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_467e86b9c78fba19 : q11EdgeS002G004082P05AtanP5 = N3.frac (192301918291378887874186968637889358777334471356226152971287360146203051631059109234940414662463775187820201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P05AtanP5_exact : (q11EdgeS002G004082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G004082P05AtanP5 = N3.frac (192301918291378887874186968637889358777334471356226152971287360146203051631059109234940414662463775187820201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_467e86b9c78fba19
  have hBridge2 : q11EdgeS002G004082P05AtanP4 = N3.frac (67171785615165900932433290818004263216573928400584051030518103872094954189257966188961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5ef2fe4cd502705f
  have hBridge3 : q11EdgeS002G004082P05AtanDown = N3.frac (53505491971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53505491971 : Int) * (53505491971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2862837671058745464841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P05AtanDown ^ 2) = (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) := pow_two q11EdgeS002G004082P05AtanDown
  have hBridge10 : (q11EdgeS002G004082P05AtanDown ^ 2) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67171785615165900932433290818004263216573928400584051030518103872094954189257966188961 : Int) * (2862837671058745464841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (192301918291378887874186968637889358777334471356226152971287360146203051631059109234940414662463775187820201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P05AtanP4 * (q11EdgeS002G004082P05AtanDown ^ 2)) = N3.frac (192301918291378887874186968637889358777334471356226152971287360146203051631059109234940414662463775187820201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192301918291378887874186968637889358777334471356226152971287360146203051631059109234940414662463775187820201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (192301918291378887874186968637889358777334471356226152971287360146203051631059109234940414662463775187820201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P05AtanP4 * (q11EdgeS002G004082P05AtanDown ^ 2)) = q11EdgeS002G004082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P05AtanDown ^ 2) 4 q11EdgeS002G004082P05AtanP4 q11EdgeS002G004082P05AtanP5 q11EdgeS002G004082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b9b62e13675faa98 : q11EdgeS002G004082P05AtanP6 = N3.frac (550529175901420300320150615564867946035365124551976628056364541048513613122530487534730699141216015818850498385324090789275053041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P05AtanP6_exact : (q11EdgeS002G004082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G004082P05AtanP6 = N3.frac (550529175901420300320150615564867946035365124551976628056364541048513613122530487534730699141216015818850498385324090789275053041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b9b62e13675faa98
  have hBridge2 : q11EdgeS002G004082P05AtanP5 = N3.frac (192301918291378887874186968637889358777334471356226152971287360146203051631059109234940414662463775187820201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_467e86b9c78fba19
  have hBridge3 : q11EdgeS002G004082P05AtanDown = N3.frac (53505491971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53505491971 : Int) * (53505491971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2862837671058745464841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P05AtanDown ^ 2) = (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanDown) := pow_two q11EdgeS002G004082P05AtanDown
  have hBridge10 : (q11EdgeS002G004082P05AtanDown ^ 2) = N3.frac (2862837671058745464841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192301918291378887874186968637889358777334471356226152971287360146203051631059109234940414662463775187820201 : Int) * (2862837671058745464841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (550529175901420300320150615564867946035365124551976628056364541048513613122530487534730699141216015818850498385324090789275053041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P05AtanP5 * (q11EdgeS002G004082P05AtanDown ^ 2)) = N3.frac (550529175901420300320150615564867946035365124551976628056364541048513613122530487534730699141216015818850498385324090789275053041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (550529175901420300320150615564867946035365124551976628056364541048513613122530487534730699141216015818850498385324090789275053041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (550529175901420300320150615564867946035365124551976628056364541048513613122530487534730699141216015818850498385324090789275053041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P05AtanP5 * (q11EdgeS002G004082P05AtanDown ^ 2)) = q11EdgeS002G004082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P05AtanDown ^ 2) 5 q11EdgeS002G004082P05AtanP5 q11EdgeS002G004082P05AtanP6 q11EdgeS002G004082P05AtanP5_exact hBridge19
def q11EdgeS002G004082P05AtanSeries : QI := ⟨((1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269 : Rat) / (45045 * 2 ^ 507)), ((1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G004082P05AtanShifted : QI := ⟨((1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269 : Rat) / (45045 * 2 ^ 507)), ((1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G004082P05AtanPositive : QI := ⟨((530537328794312063963549899254389211579544773423003442415972491054421801612344729438940144135963147170959772981713920109759148718983968057874424257854421219723905511038721 : Rat) / (859165191650390625 * 2 ^ 507)), ((530537328794643361985199695839253629956465895822149220223176189398596186927306964175156538102550046707048598863805959994469239781017929143844172483735587922170953649774847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G004082P05AtanValue : QI := ⟨((405108454031 : Rat) / 274877906944), ((810216908063 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_28e56a25dbe4501a : q11EdgeS002G004082P05AtanSeries.lo = N3.frac (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c54c873dec15cf45 : q11EdgeS002G004082P05AtanSeries.hi = N3.frac (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P05AtanSeries_exact : atser q11EdgeS002G004082P05AtanRatio = q11EdgeS002G004082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082P05AtanRatio q11EdgeS002G004082P05AtanDown q11EdgeS002G004082P05AtanUp q11EdgeS002G004082P05AtanH0 q11EdgeS002G004082P05AtanP6 q11EdgeS002G004082P05AtanSeries
    q11EdgeS002G004082P05AtanDown_exact q11EdgeS002G004082P05AtanUp_exact q11EdgeS002G004082P05AtanH0_exact q11EdgeS002G004082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P05AtanDown = N3.frac (53505491971) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G004082P05AtanUp = N3.frac (107010983943) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G004082P05AtanH0 = N3.frac (8710355552174382194683357545990206173148353207385198112848979133903955797605895098168482441899902757589632137517673055757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_80d67e128e46a772
  have hBridge7 : q11EdgeS002G004082P05AtanP6 = N3.frac (550529175901420300320150615564867946035365124551976628056364541048513613122530487534730699141216015818850498385324090789275053041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b9b62e13675faa98
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (53505491971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53505491971 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G004082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (53505491971 : Int) * (8710355552174382194683357545990206173148353207385198112848979133903955797605895098168482441899902757589632137517673055757 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (466051859061421678109515746064301239642023848329620815531285404984644640813941121197321994100329720981892821646795423555409198827047 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanH0) = N3.frac (466051859061421678109515746064301239642023848329620815531285404984644640813941121197321994100329720981892821646795423555409198827047) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53505491971 : Int) * (550529175901420300320150615564867946035365124551976628056364541048513613122530487534730699141216015818850498385324090789275053041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (29456334400994690566276227490616749516270489953769200444649466286520345048411755239992249006547550129572114331805306603958431403395824633811 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanP6) = N3.frac (29456334400994690566276227490616749516270489953769200444649466286520345048411755239992249006547550129572114331805306603958431403395824633811) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (29456334400994690566276227490616749516270489953769200444649466286520345048411755239992249006547550129572114331805306603958431403395824633811 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (29456334400994690566276227490616749516270489953769200444649466286520345048411755239992249006547550129572114331805306603958431403395824633811 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanP6) / (13 : Rat)) = N3.frac (29456334400994690566276227490616749516270489953769200444649466286520345048411755239992249006547550129572114331805306603958431403395824633811) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((466051859061421678109515746064301239642023848329620815531285404984644640813941121197321994100329720981892821646795423555409198827047 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (29456334400994690566276227490616749516270489953769200444649466286520345048411755239992249006547550129572114331805306603958431403395824633811 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanH0) - ((q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanP6) / (13 : Rat))) = N3.frac (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((466051859061421678109515746064301239642023848329620815531285404984644640813941121197321994100329720981892821646795423555409198827047 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (29456334400994690566276227490616749516270489953769200444649466286520345048411755239992249006547550129572114331805306603958431403395824633811 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1831121908521042306007528846813189899606861060158620201794304330175877919186448248176323823638484149201870948526585006005055409971566314329051533327573067499 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanH0) + ((q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanP6) / (13 : Rat))) = N3.frac (1831121908521042306007528846813189899606861060158620201794304330175877919186448248176323823638484149201870948526585006005055409971566314329051533327573067499) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((107010983943 : Int) * 549755813888 - (53505491971 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G004082P05AtanUp - q11EdgeS002G004082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1831121908521042306007528846813189899606861060158620201794304330175877919186448248176323823638484149201870948526585006005055409971566314329051533327573067499 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanH0) + ((q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P05AtanUp - q11EdgeS002G004082P05AtanDown)) = N3.frac (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G004082P05AtanSeries.lo = N3.frac (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28e56a25dbe4501a
  have hBridge52 : q11EdgeS002G004082P05AtanSeries.hi = N3.frac (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c54c873dec15cf45
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanH0) - ((q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanP6) / (13 : Rat))) = q11EdgeS002G004082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanH0) + ((q11EdgeS002G004082P05AtanDown * q11EdgeS002G004082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P05AtanUp - q11EdgeS002G004082P05AtanDown)) = q11EdgeS002G004082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9a3afef17afbcb03 : q11EdgeS002G004082P05AtanShifted.lo = N3.frac (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f5b314e5e62d508 : q11EdgeS002G004082P05AtanShifted.hi = N3.frac (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P05AtanShifted_exact : atanS q11EdgeS002G004082P05AtanReduced = q11EdgeS002G004082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082P05AtanReduced q11EdgeS002G004082P05AtanRatio q11EdgeS002G004082P05AtanIndex q11EdgeS002G004082P05AtanSeries q11EdgeS002G004082P05AtanShifted
    q11EdgeS002G004082P05AtanIndex_exact q11EdgeS002G004082P05AtanRatio_exact q11EdgeS002G004082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P05AtanSeries.lo = N3.frac (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28e56a25dbe4501a
  have hBridge5 : q11EdgeS002G004082P05AtanSeries.hi = N3.frac (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c54c873dec15cf45
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G004082P05AtanSeries.lo) = N3.frac (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G004082P05AtanSeries.hi) = N3.frac (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G004082P05AtanShifted.lo = N3.frac (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a3afef17afbcb03
  have hBridge17 : q11EdgeS002G004082P05AtanShifted.hi = N3.frac (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f5b314e5e62d508
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G004082P05AtanSeries.lo) = q11EdgeS002G004082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G004082P05AtanSeries.hi) = q11EdgeS002G004082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G004082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_28f343d867ebc470 : q11EdgeS002G004082P05AtanPositive.lo = N3.frac (530537328794312063963549899254389211579544773423003442415972491054421801612344729438940144135963147170959772981713920109759148718983968057874424257854421219723905511038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42b61ef52df69cb7 : q11EdgeS002G004082P05AtanPositive.hi = N3.frac (530537328794643361985199695839253629956465895822149220223176189398596186927306964175156538102550046707048598863805959994469239781017929143844172483735587922170953649774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P05AtanPositive_exact : atanP q11EdgeS002G004082P05AtanMagnitude = q11EdgeS002G004082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082P05AtanMagnitude q11EdgeS002G004082P05AtanReduced q11EdgeS002G004082P05AtanShifted q11EdgeS002G004082P05AtanPositive
    q11EdgeS002G004082P05AtanReduced_exact q11EdgeS002G004082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P05AtanMagnitude = N3.frac (152708163642795286693) (14862462965000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14862462965000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14862462964999999999 rfl
  have hInt7 : (1 : Int) * 14862462965000000000 < (152708163642795286693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137845700677795286692 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082P05AtanShifted.lo = N3.frac (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a3afef17afbcb03
  have hBridge24 : q11EdgeS002G004082P05AtanShifted.hi = N3.frac (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f5b314e5e62d508
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1831121908538207731233234885639188928808036984992903112357822839146880204983118764530710584180271159506130591573569186194552939430590417608406213602429249259 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (530537328794312063963549899254389211579544773423003442415972491054421801612344729438940144135963147170959772981713920109759148718983968057874424257854421219723905511038721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P05AtanShifted.hi) = N3.frac (530537328794312063963549899254389211579544773423003442415972491054421801612344729438940144135963147170959772981713920109759148718983968057874424257854421219723905511038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1831121908520838173610129953607565605350351086084472447298924709616796498385082662185138330174671002916255574004187071252735999196800882399426000262860757269 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (530537328794643361985199695839253629956465895822149220223176189398596186927306964175156538102550046707048598863805959994469239781017929143844172483735587922170953649774847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P05AtanShifted.lo) = N3.frac (530537328794643361985199695839253629956465895822149220223176189398596186927306964175156538102550046707048598863805959994469239781017929143844172483735587922170953649774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082P05AtanPositive.lo = N3.frac (530537328794312063963549899254389211579544773423003442415972491054421801612344729438940144135963147170959772981713920109759148718983968057874424257854421219723905511038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28f343d867ebc470
  have hBridge46 : q11EdgeS002G004082P05AtanPositive.hi = N3.frac (530537328794643361985199695839253629956465895822149220223176189398596186927306964175156538102550046707048598863805959994469239781017929143844172483735587922170953649774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42b61ef52df69cb7
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (530537328794312063963549899254389211579544773423003442415972491054421801612344729438940144135963147170959772981713920109759148718983968057874424257854421219723905511038721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (530537328794312063963549899254389211579544773423003442415972491054421801612344729438940144135963147170959772981713920109759148718983968057874424257854421219723905511038721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P05AtanShifted.hi) = q11EdgeS002G004082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (530537328794643361985199695839253629956465895822149220223176189398596186927306964175156538102550046707048598863805959994469239781017929143844172483735587922170953649774847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (530537328794643361985199695839253629956465895822149220223176189398596186927306964175156538102550046707048598863805959994469239781017929143844172483735587922170953649774847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P05AtanShifted.lo) = q11EdgeS002G004082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082P05AtanValue_exact : atanI q11EdgeS002G004082P05AtanArgument = q11EdgeS002G004082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082P05AtanArgument q11EdgeS002G004082P05AtanMagnitude q11EdgeS002G004082P05AtanPositive q11EdgeS002G004082P05AtanValue
    q11EdgeS002G004082P05AtanMagnitude_exact q11EdgeS002G004082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P05AtanArgument = N3.frac (152708163642795286693) (14862462965000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14862462965000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14862462964999999999 rfl
  have hInt7 : (0 : Int) * 14862462965000000000 ≤ (152708163642795286693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152708163642795286693 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P05AtanPositive.lo = N3.frac (530537328794312063963549899254389211579544773423003442415972491054421801612344729438940144135963147170959772981713920109759148718983968057874424257854421219723905511038721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28f343d867ebc470
  have hBridge10 : q11EdgeS002G004082P05AtanPositive.hi = N3.frac (530537328794643361985199695839253629956465895822149220223176189398596186927306964175156538102550046707048598863805959994469239781017929143844172483735587922170953649774847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42b61ef52df69cb7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1620433816124 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (530537328794312063963549899254389211579544773423003442415972491054421801612344729438940144135963147170959772981713920109759148718983968057874424257854421219723905511038721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 193311740250800633365521415685494786959586746187668172169677955542466654543683888217502467933918708966299214419140081007917166809837467633140231142861905742201263275114496 rfl
  have hInt13 : (530537328794312063963549899254389211579544773423003442415972491054421801612344729438940144135963147170959772981713920109759148718983968057874424257854421219723905511038721 : Int) * 1099511627776 < ((1620433816124 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 166673318178598073994693745187550144221073998353371509085875901088125012592665148219794654402068480386390460108511147992595995595214796844611681760613294257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G004082P05AtanPositive.lo) = N3.frac (1620433816124) 1099511627776 := root129_rdn_cert (1620433816124 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1620433816126 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (530537328794643361985199695839253629956465895822149220223176189398596186927306964175156538102550046707048598863805959994469239781017929143844172483735587922170953649774847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 197592708884538258048868628684481056020634550362782756124578383370232150191232161359072609479935721757267361781396449477553151432423750486878051188950847210190240871350271 rfl
  have hInt17 : (530537328794643361985199695839253629956465895822149220223176189398596186927306964175156538102550046707048598863805959994469239781017929143844172483735587922170953649774847 : Int) * 1099511627776 ≤ (1620433816126 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 162392349544860449311346532188563875160026194178256925130975473260359516945116875078224512856051467595422312746254779522960010972628513990873861714524352789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G004082P05AtanPositive.hi) = N3.frac (1620433816126) 1099511627776 := root129_rup_cert (1620433816126 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082P05AtanValue.lo = N3.frac (405108454031) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G004082P05AtanValue.hi = N3.frac (810216908063) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1620433816124 : Int) * 274877906944 = (405108454031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082P05AtanPositive.lo) = q11EdgeS002G004082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1620433816126 : Int) * 549755813888 = (810216908063 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082P05AtanPositive.hi) = q11EdgeS002G004082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082P05 : EV := ⟨⟨((-361732774097 : Rat) / 549755813888), ((-723465548191 : Rat) / 1099511627776)⟩, ⟨((932097776419 : Rat) / 2199023255552), ((932097776421 : Rat) / 2199023255552)⟩, ⟨((405108454031 : Rat) / 274877906944), ((810216908063 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G004082P05AtU_exact : edge q11EdgeS002G004082P05U q11EdgeS002G004082Y = q11EdgeS002G004082P05 := by
  refine q11Edge082_exact q11EdgeS002G004082P05U q11EdgeS002G004082Y q11EdgeS002G004082P05LogArgument q11EdgeS002G004082P05AtanArgument q11EdgeS002G004082P05LogValue q11EdgeS002G004082P05AtanValue q11EdgeS002G004082P05
    q11EdgeS002G004082P05LogArgument_exact q11EdgeS002G004082P05AtanArgument_exact q11EdgeS002G004082P05LogValue_exact q11EdgeS002G004082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P05U = N3.frac (152708163642795286693) (100421221573551222500) := rfl
  have hBridge5 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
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
  have hInt17 : 0 < (100421221573551222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100421221573551222499 rfl
  have hInt18 : (0 : Int) * 100421221573551222500 ≤ (152708163642795286693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152708163642795286693 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082P05LogValue.lo = N3.frac (932097776419) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G004082P05LogValue.hi = N3.frac (932097776421) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (932097776419 : Int) * (2199023255552 : Int) = (932097776419 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P05LogValue.lo) = N3.frac (932097776419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (932097776421 : Int) * (2199023255552 : Int) = (932097776421 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P05LogValue.hi) = N3.frac (932097776421) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082P05AtanValue.lo = N3.frac (405108454031) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G004082P05AtanValue.hi = N3.frac (810216908063) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((932097776419 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1266925479133 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1266925479133) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (152708163642795286693 : Int) * (-1266925479133 : Int) * (220828601591179345519779512320000 : Int) = (-193469863390668989256963124077169 : Int) * 100421221573551222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P05LogValue.lo) - (1 : Rat))) = N3.frac (-193469863390668989256963124077169) (220828601591179345519779512320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86261172496554431843663872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (405108454031 : Int) * (86261172496554431843663872 : Int) = (18815341858887945193484375 : Int) * 40168488629420489 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082P05AtanValue.lo) = N3.frac (18815341858887945193484375) (86261172496554431843663872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86261172496554431843663872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-193469863390668989256963124077169 : Int) * 86261172496554431843663872 + (18815341858887945193484375 : Int) * 220828601591179345519779512320000) * (220828601591179345519779512320000 : Int) = (-145302588231915849561643124077169 : Int) * 220828601591179345519779512320000 * 86261172496554431843663872 := rfl
  have hBridge57 : ((q11EdgeS002G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P05AtanValue.lo)) = N3.frac (-145302588231915849561643124077169) (220828601591179345519779512320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((932097776421 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1266925479131 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1266925479131) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (16986815507013795809213808640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (152708163642795286693 : Int) * (-1266925479131 : Int) * (16986815507013795809213808640000 : Int) = (-14882297183874120994590579500291 : Int) * 100421221573551222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P05LogValue.hi) - (1 : Rat))) = N3.frac (-14882297183874120994590579500291) (16986815507013795809213808640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (810216908063 : Int) * (172522344993108863687327744 : Int) = (37630683717822335583734375 : Int) * 40168488629420489 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082P05AtanValue.hi) = N3.frac (37630683717822335583734375) (172522344993108863687327744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (16986815507013795809213808640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-14882297183874120994590579500291 : Int) * 172522344993108863687327744 + (37630683717822335583734375 : Int) * 16986815507013795809213808640000) * (220828601591179345519779512320000 : Int) = (-145302588231550983382497533503783 : Int) * 16986815507013795809213808640000 * 172522344993108863687327744 := rfl
  have hBridge77 : ((q11EdgeS002G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P05AtanValue.hi)) = N3.frac (-145302588231550983382497533503783) (220828601591179345519779512320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220828601591179345519779512320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-723465548194 : Int) * 220828601591179345519779512320000 ≤ (-145302588231915849561643124077169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137328334861255343312751722233856 rfl
  have hInt80 : (-145302588231915849561643124077169 : Int) * 1099511627776 < ((-723465548194 : Int)+1) * 220828601591179345519779512320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83500266729924002207027790086143 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P05AtanValue.lo))) = N3.frac (-723465548194) 1099511627776 := root129_rdn_cert (-723465548194 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220828601591179345519779512320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-723465548191 : Int)-1) * 220828601591179345519779512320000 < (-145302588231550983382497533503783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96845738231674568509674741563391 rfl
  have hInt84 : (-145302588231550983382497533503783 : Int) * 1099511627776 ≤ (-723465548191 : Int) * 220828601591179345519779512320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123982863359504777010104770756608 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P05AtanValue.hi))) = N3.frac (-723465548191) 1099511627776 := root129_rup_cert (-723465548191 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082P05.g.lo = N3.frac (-361732774097) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-723465548194 : Int) * 549755813888 = (-361732774097 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P05AtanValue.lo))) = q11EdgeS002G004082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082P05.g.hi = N3.frac (-723465548191) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-723465548191 : Int) * 1099511627776 = (-723465548191 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P05AtanValue.hi))) = q11EdgeS002G004082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082P05.l.lo = N3.frac (932097776419) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (932097776419 : Int) * 2199023255552 = (932097776419 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P05LogValue.lo) = q11EdgeS002G004082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082P05.l.hi = N3.frac (932097776421) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (932097776421 : Int) * 2199023255552 = (932097776421 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P05LogValue.hi) = q11EdgeS002G004082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082P05.a.lo = N3.frac (405108454031) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (405108454031 : Int) * 274877906944 = (405108454031 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G004082P05AtanValue.lo = q11EdgeS002G004082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082P05.a.hi = N3.frac (810216908063) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (810216908063 : Int) * 549755813888 = (810216908063 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G004082P05AtanValue.hi = q11EdgeS002G004082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082P05_exact : edge (q11EdgeS002G004082X - pinnedEdge 5) q11EdgeS002G004082Y = q11EdgeS002G004082P05 := by
  rw [q11EdgeS002G004082P05U_exact]
  exact q11EdgeS002G004082P05AtU_exact

end Li2Lean.P0.Q11Data
end
