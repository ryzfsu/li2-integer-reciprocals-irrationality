/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G017.Coordinates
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
def q11EdgeS003G017082E2U : Rat := ((1855820189931984946609 : Rat) / 5081936475708313205000)
def q11EdgeS003G017082E2LogArgument : Rat := ((5592483938669015073093234518907780580598881 : Rat) / 25826078343134631049929012346377372025000000)
def q11EdgeS003G017082E2AtanArgument : Rat := ((1855820189931984946609 : Rat) / 1465747372950000000000)
theorem q11EdgeS003G017082E2U_exact : q11EdgeS003G017082X - 2 = q11EdgeS003G017082E2U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019693141348611356609 : Int) * 1 - (2 : Int) * 5081936475708313205000) * (5081936475708313205000 : Int) = (1855820189931984946609 : Int) * 5081936475708313205000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082X - (2 : Rat)) = N3.frac (1855820189931984946609) (5081936475708313205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082E2U = N3.frac (1855820189931984946609) (5081936475708313205000) := rfl
  have hInt9 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1855820189931984946609 : Int) * 5081936475708313205000 = (1855820189931984946609 : Int) * 5081936475708313205000 := rfl
  have hBridge12 : (q11EdgeS003G017082X - (2 : Rat)) = q11EdgeS003G017082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G017082E2LogArgument_exact : q11EdgeS003G017082E2U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082E2LogArgument := by
  have hBridge1 : q11EdgeS003G017082E2U = N3.frac (1855820189931984946609) (5081936475708313205000) := rfl
  have hInt2 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1855820189931984946609 : Int) * (1855820189931984946609 : Int) * (25826078343134631049929012346377372025000000 : Int) = (3444068577359188681390734518907780580598881 : Int) * 5081936475708313205000 * 5081936475708313205000 := rfl
  have hBridge6 : (q11EdgeS003G017082E2U * q11EdgeS003G017082E2U) = N3.frac (3444068577359188681390734518907780580598881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E2U ^ 2) = (q11EdgeS003G017082E2U * q11EdgeS003G017082E2U) := pow_two q11EdgeS003G017082E2U
  have hBridge8 : (q11EdgeS003G017082E2U ^ 2) = N3.frac (3444068577359188681390734518907780580598881) (25826078343134631049929012346377372025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt10 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (293149474590000000 : Int) * (293149474590000000 : Int) * (1033043133725385241997160493855094881 : Int) = (85936614452393055668100000000000000 : Int) * 1016387295141662641 * 1016387295141662641 := rfl
  have hBridge14 : (q11EdgeS003G017082Y * q11EdgeS003G017082Y) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G017082Y ^ 2) = (q11EdgeS003G017082Y * q11EdgeS003G017082Y) := pow_two q11EdgeS003G017082Y
  have hBridge16 : (q11EdgeS003G017082Y ^ 2) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := hBridge15.trans hBridge14
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3444068577359188681390734518907780580598881 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 25826078343134631049929012346377372025000000) * (25826078343134631049929012346377372025000000 : Int) = (5592483938669015073093234518907780580598881 : Int) * 25826078343134631049929012346377372025000000 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082E2U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (5592483938669015073093234518907780580598881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082E2LogArgument = N3.frac (5592483938669015073093234518907780580598881) (25826078343134631049929012346377372025000000) := rfl
  have hInt23 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5592483938669015073093234518907780580598881 : Int) * 25826078343134631049929012346377372025000000 = (5592483938669015073093234518907780580598881 : Int) * 25826078343134631049929012346377372025000000 := rfl
  have hBridge26 : ((q11EdgeS003G017082E2U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082E2AtanArgument_exact : q11EdgeS003G017082E2U / q11EdgeS003G017082Y = q11EdgeS003G017082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G017082E2U = N3.frac (1855820189931984946609) (5081936475708313205000) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1855820189931984946609 : Int) * 1016387295141662641 * (1465747372950000000000 : Int) = (1855820189931984946609 : Int) * 5081936475708313205000 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082E2U / q11EdgeS003G017082Y) = N3.frac (1855820189931984946609) (1465747372950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082E2AtanArgument = N3.frac (1855820189931984946609) (1465747372950000000000) := rfl
  have hInt10 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1855820189931984946609 : Int) * 1465747372950000000000 = (1855820189931984946609 : Int) * 1465747372950000000000 := rfl
  have hBridge13 : (q11EdgeS003G017082E2U / q11EdgeS003G017082Y) = q11EdgeS003G017082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082E2LogK : Int := -2
def q11EdgeS003G017082E2LogDown : Rat := ((952370861269 : Rat) / 1099511627776)
def q11EdgeS003G017082E2LogUp : Rat := ((476185430635 : Rat) / 549755813888)
def q11EdgeS003G017082E2LogY : Rat := ((-147140766507 : Rat) / 2051882489045)
theorem q11EdgeS003G017082E2LogK_exact : logRed q11EdgeS003G017082E2LogArgument = q11EdgeS003G017082E2LogK := by
  have hBridge1 : q11EdgeS003G017082E2LogArgument = N3.frac (5592483938669015073093234518907780580598881) (25826078343134631049929012346377372025000000) := rfl
  have hInt2 : (25826078343134631049929012346377372025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6420554175741948664560418283052365203143521 : Int) * 5592483938669015073093234518907780580598881 + (-1390332888645336000249761295297970757543119 : Int) * 25826078343134631049929012346377372025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082E2LogArgument.num = (5592483938669015073093234518907780580598881 : Int) ∧ q11EdgeS003G017082E2LogArgument.den = (25826078343134631049929012346377372025000000 : Nat) := N3.canonical hInt2 (6420554175741948664560418283052365203143521) (-1390332888645336000249761295297970757543119) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5592483938669015073093234518907780580598881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5592483938669015073093234518907780580598881 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5592483938669015073093234518907780580598881 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25826078343134631049929012346377372025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25826078343134631049929012346377372025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25826078343134631049929012346377372025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5592483938669015073093234518907780580598881 : Int) * 4 * (6456519585783657762482253086594343006250000 : Int) = (5592483938669015073093234518907780580598881 : Int) * 25826078343134631049929012346377372025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G017082E2LogArgument / pow2z (-2 : Int)) = N3.frac (5592483938669015073093234518907780580598881) (6456519585783657762482253086594343006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (6456519585783657762482253086594343006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6456519585783657762482253086594343006249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (5592483938669015073093234518907780580598881 : Int) * 3 ≤ (4 : Int) * 6456519585783657762482253086594343006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9048626527127585830649308789654030283203357 rfl
  have hBridge43 : (q11EdgeS003G017082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (6456519585783657762482253086594343006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6456519585783657762482253086594343006249999 rfl
  have hInt46 : (2 : Int) * 6456519585783657762482253086594343006250000 ≤ (5592483938669015073093234518907780580598881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3864412644439729694315197383534655729296643 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G017082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (142 : Int) - 144 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G017082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5592483938669015073093234518907780580598881 : Int) - (Nat.log2 25826078343134631049929012346377372025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G017082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G017082E2LogDown_exact : rdn (q11EdgeS003G017082E2LogArgument / pow2z q11EdgeS003G017082E2LogK) = q11EdgeS003G017082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G017082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G017082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G017082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G017082E2LogArgument = N3.frac (5592483938669015073093234518907780580598881) (25826078343134631049929012346377372025000000) := rfl
  have hInt11 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5592483938669015073093234518907780580598881 : Int) * 4 * (6456519585783657762482253086594343006250000 : Int) = (5592483938669015073093234518907780580598881 : Int) * 25826078343134631049929012346377372025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082E2LogArgument / pow2z q11EdgeS003G017082E2LogK) = N3.frac (5592483938669015073093234518907780580598881) (6456519585783657762482253086594343006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6456519585783657762482253086594343006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (952370861269 : Int) * 6456519585783657762482253086594343006250000 ≤ (5592483938669015073093234518907780580598881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4155242351061097889717988920198863302868656 rfl
  have hInt19 : (5592483938669015073093234518907780580598881 : Int) * 1099511627776 < ((952370861269 : Int)+1) * 6456519585783657762482253086594343006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2301277234722559872764264166395479703381343 rfl
  have hBridge20 : (rdn (q11EdgeS003G017082E2LogArgument / pow2z q11EdgeS003G017082E2LogK)) = N3.frac (952370861269) 1099511627776 := root129_rdn_cert (952370861269 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G017082E2LogDown = N3.frac (952370861269) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (952370861269 : Int) * 1099511627776 = (952370861269 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G017082E2LogArgument / pow2z q11EdgeS003G017082E2LogK)) = q11EdgeS003G017082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G017082E2LogUp_exact : rup (q11EdgeS003G017082E2LogArgument / pow2z q11EdgeS003G017082E2LogK) = q11EdgeS003G017082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G017082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G017082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G017082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G017082E2LogArgument = N3.frac (5592483938669015073093234518907780580598881) (25826078343134631049929012346377372025000000) := rfl
  have hInt18 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5592483938669015073093234518907780580598881 : Int) * 4 * (6456519585783657762482253086594343006250000 : Int) = (5592483938669015073093234518907780580598881 : Int) * 25826078343134631049929012346377372025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G017082E2LogArgument / pow2z q11EdgeS003G017082E2LogK) = N3.frac (5592483938669015073093234518907780580598881) (6456519585783657762482253086594343006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6456519585783657762482253086594343006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((952370861270 : Int)-1) * 6456519585783657762482253086594343006250000 < (5592483938669015073093234518907780580598881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4155242351061097889717988920198863302868655 rfl
  have hInt26 : (5592483938669015073093234518907780580598881 : Int) * 1099511627776 ≤ (952370861270 : Int) * 6456519585783657762482253086594343006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2301277234722559872764264166395479703381344 rfl
  have hBridge27 : (rup (q11EdgeS003G017082E2LogArgument / pow2z q11EdgeS003G017082E2LogK)) = N3.frac (952370861270) 1099511627776 := root129_rup_cert (952370861270 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G017082E2LogUp = N3.frac (476185430635) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (952370861270 : Int) * 549755813888 = (476185430635 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G017082E2LogArgument / pow2z q11EdgeS003G017082E2LogK)) = q11EdgeS003G017082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G017082E2LogY_exact : logCoordinate q11EdgeS003G017082E2LogDown = q11EdgeS003G017082E2LogY := by
  have hBridge1 : q11EdgeS003G017082E2LogDown = N3.frac (952370861269) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((952370861269 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-147140766507 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082E2LogDown - (1 : Rat)) = N3.frac (-147140766507) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((952370861269 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2051882489045 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082E2LogDown + (1 : Rat)) = N3.frac (2051882489045) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-147140766507 : Int) * 1099511627776 * (2051882489045 : Int) = (-147140766507 : Int) * 1099511627776 * (2051882489045 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082E2LogDown - (1 : Rat)) / (q11EdgeS003G017082E2LogDown + (1 : Rat))) = N3.frac (-147140766507) (2051882489045) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082E2LogDown = ((q11EdgeS003G017082E2LogDown - (1 : Rat)) / (q11EdgeS003G017082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082E2LogDown = N3.frac (-147140766507) (2051882489045) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082E2LogY = N3.frac (-147140766507) (2051882489045) := rfl
  have hInt23 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-147140766507 : Int) * 2051882489045 = (-147140766507 : Int) * 2051882489045 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082E2LogDown = q11EdgeS003G017082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082E2LogH0 : Rat := ((14576848211450560503060212007131752383192137755950296522985289528812850073608406470348578417209798044346125619804981666122724 : Rat) / 14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875)
def q11EdgeS003G017082E2LogH1 : Rat := ((3467012479047203736330150555653055985265221592984270426013569349640405987517020620580049093097470603 : Rat) / 10368927104940796418507955875580443617005667423941249291211432334104582320142483833807532307262890625)
def q11EdgeS003G017082E2LogH2 : Rat := ((164792051753779005654170543828709032232040700471205576767410303440119950624 : Rat) / 820932777691518244239921735062058726762515566755200688609754506367672671875)
def q11EdgeS003G017082E2LogH3 : Rat := ((195768784712617386869416013069597051974274026233607 : Rat) / 1364899472435374300470476440627732545916669384248125)
def q11EdgeS003G017082E2LogH4 : Rat := ((46507292883858957431961716 : Rat) / 416811953136100949956190475)
def q11EdgeS003G017082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082E2LogP1 : Rat := ((21650405168267492981049 : Rat) / 4210221748849504545012025)
def q11EdgeS003G017082E2LogP2 : Rat := ((468740043950143771062685543817374480673140401 : Rat) / 17725967174485380525590603125035487609307394600625)
def q11EdgeS003G017082E2LogP3 : Rat := ((10148411870112124507051839184676271243320462267675628930048009260649 : Rat) / 74630252517410749476356521369278066069319596977745517146341318760697515625)
def q11EdgeS003G017082E2LogP4 : Rat := ((219717228802382714110983940698089995419242327195122940015963006759531456921850959458440801 : Rat) / 314209912270933224803271390169104352030474770422462099733679767700138858186135873751743403250390625)
def q11EdgeS003G017082E2LogP5 : Rat := ((4756967026020517980822487791566667776685757934324812529555303161962293944524023791691301237764878740484981380249 : Rat) / 1322893406347177879884493648493100289445534641293908855819363148967046922340266744119399479789669005487151823386976572265625)
def q11EdgeS003G017082E2LogP6 : Rat := ((102990263485432668256578138879281204321158980018912008191669836784134004298758259671543435932185633817540962653373054840248063619901201 : Rat) / 5569674590812493509572594136950184509992816941410920663415181897186682635817704359835294173393274500973533184353139967382484900436897778047119140625)
theorem q11EdgeS003G017082E2LogH6_exact : hsum (q11EdgeS003G017082E2LogY ^ 2) 6 0 = q11EdgeS003G017082E2LogH6 := by
  have hBridge1 : q11EdgeS003G017082E2LogY = N3.frac (-147140766507) (2051882489045) := rfl
  have hInt2 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147140766507 : Int) * (-147140766507 : Int) * (4210221748849504545012025 : Int) = (21650405168267492981049 : Int) * 2051882489045 * 2051882489045 := rfl
  have hBridge6 : (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) = N3.frac (21650405168267492981049) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E2LogY ^ 2) = (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) := pow_two q11EdgeS003G017082E2LogY
  have hBridge8 : (q11EdgeS003G017082E2LogY ^ 2) = N3.frac (21650405168267492981049) (4210221748849504545012025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082E2LogH5_exact : hsum (q11EdgeS003G017082E2LogY ^ 2) 5 1 = q11EdgeS003G017082E2LogH5 := by
  have hBridge1 : q11EdgeS003G017082E2LogY = N3.frac (-147140766507) (2051882489045) := rfl
  have hInt2 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147140766507 : Int) * (-147140766507 : Int) * (4210221748849504545012025 : Int) = (21650405168267492981049 : Int) * 2051882489045 * 2051882489045 := rfl
  have hBridge6 : (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) = N3.frac (21650405168267492981049) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E2LogY ^ 2) = (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) := pow_two q11EdgeS003G017082E2LogY
  have hBridge8 : (q11EdgeS003G017082E2LogY ^ 2) = N3.frac (21650405168267492981049) (4210221748849504545012025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21650405168267492981049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4210221748849504545012025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH6)) = q11EdgeS003G017082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082E2LogY ^ 2) 5 0 q11EdgeS003G017082E2LogH6 q11EdgeS003G017082E2LogH5 q11EdgeS003G017082E2LogH6_exact hBridge32
theorem q11EdgeS003G017082E2LogH4_exact : hsum (q11EdgeS003G017082E2LogY ^ 2) 4 2 = q11EdgeS003G017082E2LogH4 := by
  have hBridge1 : q11EdgeS003G017082E2LogY = N3.frac (-147140766507) (2051882489045) := rfl
  have hInt2 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147140766507 : Int) * (-147140766507 : Int) * (4210221748849504545012025 : Int) = (21650405168267492981049 : Int) * 2051882489045 * 2051882489045 := rfl
  have hBridge6 : (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) = N3.frac (21650405168267492981049) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E2LogY ^ 2) = (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) := pow_two q11EdgeS003G017082E2LogY
  have hBridge8 : (q11EdgeS003G017082E2LogY ^ 2) = N3.frac (21650405168267492981049) (4210221748849504545012025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E2LogH4 = N3.frac (46507292883858957431961716) (416811953136100949956190475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46312439237344549995132275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21650405168267492981049 : Int) * (1 : Int) * (46312439237344549995132275 : Int) = (21650405168267492981049 : Int) * 4210221748849504545012025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH5) = N3.frac (21650405168267492981049) (46312439237344549995132275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46312439237344549995132275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (416811953136100949956190475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46312439237344549995132275 + (21650405168267492981049 : Int) * 9) * (416811953136100949956190475 : Int) = (46507292883858957431961716 : Int) * 9 * 46312439237344549995132275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH5)) = N3.frac (46507292883858957431961716) (416811953136100949956190475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (416811953136100949956190475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (416811953136100949956190475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46507292883858957431961716 : Int) * 416811953136100949956190475 = (46507292883858957431961716 : Int) * 416811953136100949956190475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH5)) = q11EdgeS003G017082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082E2LogY ^ 2) 4 1 q11EdgeS003G017082E2LogH5 q11EdgeS003G017082E2LogH4 q11EdgeS003G017082E2LogH5_exact hBridge32
theorem q11EdgeS003G017082E2LogH3_exact : hsum (q11EdgeS003G017082E2LogY ^ 2) 3 3 = q11EdgeS003G017082E2LogH3 := by
  have hBridge1 : q11EdgeS003G017082E2LogY = N3.frac (-147140766507) (2051882489045) := rfl
  have hInt2 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147140766507 : Int) * (-147140766507 : Int) * (4210221748849504545012025 : Int) = (21650405168267492981049 : Int) * 2051882489045 * 2051882489045 := rfl
  have hBridge6 : (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) = N3.frac (21650405168267492981049) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E2LogY ^ 2) = (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) := pow_two q11EdgeS003G017082E2LogY
  have hBridge8 : (q11EdgeS003G017082E2LogY ^ 2) = N3.frac (21650405168267492981049) (4210221748849504545012025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E2LogH3 = N3.frac (195768784712617386869416013069597051974274026233607) (1364899472435374300470476440627732545916669384248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082E2LogH4 = N3.frac (46507292883858957431961716) (416811953136100949956190475) := rfl
  have hInt19 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (416811953136100949956190475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194985638919339185781496634375390363702381340606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21650405168267492981049 : Int) * (46507292883858957431961716 : Int) * (194985638919339185781496634375390363702381340606875 : Int) = (111877970468314441131339813458098324556097946676 : Int) * 4210221748849504545012025 * 416811953136100949956190475 := rfl
  have hBridge23 : ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH4) = N3.frac (111877970468314441131339813458098324556097946676) (194985638919339185781496634375390363702381340606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194985638919339185781496634375390363702381340606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1364899472435374300470476440627732545916669384248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 194985638919339185781496634375390363702381340606875 + (111877970468314441131339813458098324556097946676 : Int) * 7) * (1364899472435374300470476440627732545916669384248125 : Int) = (195768784712617386869416013069597051974274026233607 : Int) * 7 * 194985638919339185781496634375390363702381340606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH4)) = N3.frac (195768784712617386869416013069597051974274026233607) (1364899472435374300470476440627732545916669384248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1364899472435374300470476440627732545916669384248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1364899472435374300470476440627732545916669384248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (195768784712617386869416013069597051974274026233607 : Int) * 1364899472435374300470476440627732545916669384248125 = (195768784712617386869416013069597051974274026233607 : Int) * 1364899472435374300470476440627732545916669384248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH4)) = q11EdgeS003G017082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082E2LogY ^ 2) 3 2 q11EdgeS003G017082E2LogH4 q11EdgeS003G017082E2LogH3 q11EdgeS003G017082E2LogH4_exact hBridge32
theorem q11EdgeS003G017082E2LogH2_exact : hsum (q11EdgeS003G017082E2LogY ^ 2) 2 4 = q11EdgeS003G017082E2LogH2 := by
  have hBridge1 : q11EdgeS003G017082E2LogY = N3.frac (-147140766507) (2051882489045) := rfl
  have hInt2 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147140766507 : Int) * (-147140766507 : Int) * (4210221748849504545012025 : Int) = (21650405168267492981049 : Int) * 2051882489045 * 2051882489045 := rfl
  have hBridge6 : (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) = N3.frac (21650405168267492981049) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E2LogY ^ 2) = (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) := pow_two q11EdgeS003G017082E2LogY
  have hBridge8 : (q11EdgeS003G017082E2LogY ^ 2) = N3.frac (21650405168267492981049) (4210221748849504545012025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E2LogH2 = N3.frac (164792051753779005654170543828709032232040700471205576767410303440119950624) (820932777691518244239921735062058726762515566755200688609754506367672671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082E2LogH3 = N3.frac (195768784712617386869416013069597051974274026233607) (1364899472435374300470476440627732545916669384248125) := rfl
  have hInt19 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1364899472435374300470476440627732545916669384248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (820932777691518244239921735062058726762515566755200688609754506367672671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21650405168267492981049 : Int) * (195768784712617386869416013069597051974274026233607 : Int) * (820932777691518244239921735062058726762515566755200688609754506367672671875 : Int) = (605496215475356806186196816297286879537587120165439045459402166585416249 : Int) * 4210221748849504545012025 * 1364899472435374300470476440627732545916669384248125 := rfl
  have hBridge23 : ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH3) = N3.frac (605496215475356806186196816297286879537587120165439045459402166585416249) (820932777691518244239921735062058726762515566755200688609754506367672671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (820932777691518244239921735062058726762515566755200688609754506367672671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (820932777691518244239921735062058726762515566755200688609754506367672671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 820932777691518244239921735062058726762515566755200688609754506367672671875 + (605496215475356806186196816297286879537587120165439045459402166585416249 : Int) * 5) * (820932777691518244239921735062058726762515566755200688609754506367672671875 : Int) = (164792051753779005654170543828709032232040700471205576767410303440119950624 : Int) * 5 * 820932777691518244239921735062058726762515566755200688609754506367672671875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH3)) = N3.frac (164792051753779005654170543828709032232040700471205576767410303440119950624) (820932777691518244239921735062058726762515566755200688609754506367672671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (820932777691518244239921735062058726762515566755200688609754506367672671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (820932777691518244239921735062058726762515566755200688609754506367672671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164792051753779005654170543828709032232040700471205576767410303440119950624 : Int) * 820932777691518244239921735062058726762515566755200688609754506367672671875 = (164792051753779005654170543828709032232040700471205576767410303440119950624 : Int) * 820932777691518244239921735062058726762515566755200688609754506367672671875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH3)) = q11EdgeS003G017082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082E2LogY ^ 2) 2 3 q11EdgeS003G017082E2LogH3 q11EdgeS003G017082E2LogH2 q11EdgeS003G017082E2LogH3_exact hBridge32
theorem q11EdgeS003G017082E2LogH1_exact : hsum (q11EdgeS003G017082E2LogY ^ 2) 1 5 = q11EdgeS003G017082E2LogH1 := by
  have hBridge1 : q11EdgeS003G017082E2LogY = N3.frac (-147140766507) (2051882489045) := rfl
  have hInt2 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147140766507 : Int) * (-147140766507 : Int) * (4210221748849504545012025 : Int) = (21650405168267492981049 : Int) * 2051882489045 * 2051882489045 := rfl
  have hBridge6 : (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) = N3.frac (21650405168267492981049) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E2LogY ^ 2) = (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) := pow_two q11EdgeS003G017082E2LogY
  have hBridge8 : (q11EdgeS003G017082E2LogY ^ 2) = N3.frac (21650405168267492981049) (4210221748849504545012025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E2LogH1 = N3.frac (3467012479047203736330150555653055985265221592984270426013569349640405987517020620580049093097470603) (10368927104940796418507955875580443617005667423941249291211432334104582320142483833807532307262890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082E2LogH2 = N3.frac (164792051753779005654170543828709032232040700471205576767410303440119950624) (820932777691518244239921735062058726762515566755200688609754506367672671875) := rfl
  have hInt19 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (820932777691518244239921735062058726762515566755200688609754506367672671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3456309034980265472835985291860147872335222474647083097070477444701527440047494611269177435754296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21650405168267492981049 : Int) * (164792051753779005654170543828709032232040700471205576767410303440119950624 : Int) * (3456309034980265472835985291860147872335222474647083097070477444701527440047494611269177435754296875 : Int) = (3567814688979421164721754597636037643333039445729109647697301646292849156508669770290552447724576 : Int) * 4210221748849504545012025 * 820932777691518244239921735062058726762515566755200688609754506367672671875 := rfl
  have hBridge23 : ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH2) = N3.frac (3567814688979421164721754597636037643333039445729109647697301646292849156508669770290552447724576) (3456309034980265472835985291860147872335222474647083097070477444701527440047494611269177435754296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3456309034980265472835985291860147872335222474647083097070477444701527440047494611269177435754296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10368927104940796418507955875580443617005667423941249291211432334104582320142483833807532307262890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3456309034980265472835985291860147872335222474647083097070477444701527440047494611269177435754296875 + (3567814688979421164721754597636037643333039445729109647697301646292849156508669770290552447724576 : Int) * 3) * (10368927104940796418507955875580443617005667423941249291211432334104582320142483833807532307262890625 : Int) = (3467012479047203736330150555653055985265221592984270426013569349640405987517020620580049093097470603 : Int) * 3 * 3456309034980265472835985291860147872335222474647083097070477444701527440047494611269177435754296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH2)) = N3.frac (3467012479047203736330150555653055985265221592984270426013569349640405987517020620580049093097470603) (10368927104940796418507955875580443617005667423941249291211432334104582320142483833807532307262890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10368927104940796418507955875580443617005667423941249291211432334104582320142483833807532307262890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10368927104940796418507955875580443617005667423941249291211432334104582320142483833807532307262890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3467012479047203736330150555653055985265221592984270426013569349640405987517020620580049093097470603 : Int) * 10368927104940796418507955875580443617005667423941249291211432334104582320142483833807532307262890625 = (3467012479047203736330150555653055985265221592984270426013569349640405987517020620580049093097470603 : Int) * 10368927104940796418507955875580443617005667423941249291211432334104582320142483833807532307262890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH2)) = q11EdgeS003G017082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082E2LogY ^ 2) 1 4 q11EdgeS003G017082E2LogH2 q11EdgeS003G017082E2LogH1 q11EdgeS003G017082E2LogH2_exact hBridge32
theorem q11EdgeS003G017082E2LogH0_exact : hsum (q11EdgeS003G017082E2LogY ^ 2) 0 6 = q11EdgeS003G017082E2LogH0 := by
  have hBridge1 : q11EdgeS003G017082E2LogY = N3.frac (-147140766507) (2051882489045) := rfl
  have hInt2 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-147140766507 : Int) * (-147140766507 : Int) * (4210221748849504545012025 : Int) = (21650405168267492981049 : Int) * 2051882489045 * 2051882489045 := rfl
  have hBridge6 : (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) = N3.frac (21650405168267492981049) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E2LogY ^ 2) = (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) := pow_two q11EdgeS003G017082E2LogY
  have hBridge8 : (q11EdgeS003G017082E2LogY ^ 2) = N3.frac (21650405168267492981049) (4210221748849504545012025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E2LogH0 = N3.frac (14576848211450560503060212007131752383192137755950296522985289528812850073608406470348578417209798044346125619804981666122724) (14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082E2LogH1 = N3.frac (3467012479047203736330150555653055985265221592984270426013569349640405987517020620580049093097470603) (10368927104940796418507955875580443617005667423941249291211432334104582320142483833807532307262890625) := rfl
  have hInt19 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10368927104940796418507955875580443617005667423941249291211432334104582320142483833807532307262890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21650405168267492981049 : Int) * (3467012479047203736330150555653055985265221592984270426013569349640405987517020620580049093097470603 : Int) * (14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875 : Int) = (25020741631603824330781873707649199291256701717299108972294890175333927865472285035184139523438983987455562548239371200849 : Int) * 4210221748849504545012025 * 10368927104940796418507955875580443617005667423941249291211432334104582320142483833807532307262890625 := rfl
  have hBridge23 : ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH1) = N3.frac (25020741631603824330781873707649199291256701717299108972294890175333927865472285035184139523438983987455562548239371200849) (14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875 + (25020741631603824330781873707649199291256701717299108972294890175333927865472285035184139523438983987455562548239371200849 : Int) * 1) * (14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875 : Int) = (14576848211450560503060212007131752383192137755950296522985289528812850073608406470348578417209798044346125619804981666122724 : Int) * 1 * 14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH1)) = N3.frac (14576848211450560503060212007131752383192137755950296522985289528812850073608406470348578417209798044346125619804981666122724) (14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14576848211450560503060212007131752383192137755950296522985289528812850073608406470348578417209798044346125619804981666122724 : Int) * 14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875 = (14576848211450560503060212007131752383192137755950296522985289528812850073608406470348578417209798044346125619804981666122724 : Int) * 14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082E2LogY ^ 2) * q11EdgeS003G017082E2LogH1)) = q11EdgeS003G017082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082E2LogY ^ 2) 0 5 q11EdgeS003G017082E2LogH1 q11EdgeS003G017082E2LogH0 q11EdgeS003G017082E2LogH1_exact hBridge32
theorem q11EdgeS003G017082E2LogP0_exact : (q11EdgeS003G017082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082E2LogP0 := by
  have hBridge1 : q11EdgeS003G017082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082E2LogP1_exact : (q11EdgeS003G017082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082E2LogP1 := by
  have hBridge1 : q11EdgeS003G017082E2LogP1 = N3.frac (21650405168267492981049) (4210221748849504545012025) := rfl
  have hBridge2 : q11EdgeS003G017082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082E2LogY = N3.frac (-147140766507) (2051882489045) := rfl
  have hInt4 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147140766507 : Int) * (-147140766507 : Int) * (4210221748849504545012025 : Int) = (21650405168267492981049 : Int) * 2051882489045 * 2051882489045 := rfl
  have hBridge8 : (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) = N3.frac (21650405168267492981049) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E2LogY ^ 2) = (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) := pow_two q11EdgeS003G017082E2LogY
  have hBridge10 : (q11EdgeS003G017082E2LogY ^ 2) = N3.frac (21650405168267492981049) (4210221748849504545012025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21650405168267492981049 : Int) * (4210221748849504545012025 : Int) = (21650405168267492981049 : Int) * 1 * 4210221748849504545012025 := rfl
  have hBridge15 : (q11EdgeS003G017082E2LogP0 * (q11EdgeS003G017082E2LogY ^ 2)) = N3.frac (21650405168267492981049) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21650405168267492981049 : Int) * 4210221748849504545012025 = (21650405168267492981049 : Int) * 4210221748849504545012025 := rfl
  have hBridge19 : (q11EdgeS003G017082E2LogP0 * (q11EdgeS003G017082E2LogY ^ 2)) = q11EdgeS003G017082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E2LogY ^ 2) 0 q11EdgeS003G017082E2LogP0 q11EdgeS003G017082E2LogP1 q11EdgeS003G017082E2LogP0_exact hBridge19
theorem q11EdgeS003G017082E2LogP2_exact : (q11EdgeS003G017082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082E2LogP2 := by
  have hBridge1 : q11EdgeS003G017082E2LogP2 = N3.frac (468740043950143771062685543817374480673140401) (17725967174485380525590603125035487609307394600625) := rfl
  have hBridge2 : q11EdgeS003G017082E2LogP1 = N3.frac (21650405168267492981049) (4210221748849504545012025) := rfl
  have hBridge3 : q11EdgeS003G017082E2LogY = N3.frac (-147140766507) (2051882489045) := rfl
  have hInt4 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147140766507 : Int) * (-147140766507 : Int) * (4210221748849504545012025 : Int) = (21650405168267492981049 : Int) * 2051882489045 * 2051882489045 := rfl
  have hBridge8 : (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) = N3.frac (21650405168267492981049) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E2LogY ^ 2) = (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) := pow_two q11EdgeS003G017082E2LogY
  have hBridge10 : (q11EdgeS003G017082E2LogY ^ 2) = N3.frac (21650405168267492981049) (4210221748849504545012025) := hBridge9.trans hBridge8
  have hInt11 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17725967174485380525590603125035487609307394600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21650405168267492981049 : Int) * (21650405168267492981049 : Int) * (17725967174485380525590603125035487609307394600625 : Int) = (468740043950143771062685543817374480673140401 : Int) * 4210221748849504545012025 * 4210221748849504545012025 := rfl
  have hBridge15 : (q11EdgeS003G017082E2LogP1 * (q11EdgeS003G017082E2LogY ^ 2)) = N3.frac (468740043950143771062685543817374480673140401) (17725967174485380525590603125035487609307394600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17725967174485380525590603125035487609307394600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17725967174485380525590603125035487609307394600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (468740043950143771062685543817374480673140401 : Int) * 17725967174485380525590603125035487609307394600625 = (468740043950143771062685543817374480673140401 : Int) * 17725967174485380525590603125035487609307394600625 := rfl
  have hBridge19 : (q11EdgeS003G017082E2LogP1 * (q11EdgeS003G017082E2LogY ^ 2)) = q11EdgeS003G017082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E2LogY ^ 2) 1 q11EdgeS003G017082E2LogP1 q11EdgeS003G017082E2LogP2 q11EdgeS003G017082E2LogP1_exact hBridge19
theorem q11EdgeS003G017082E2LogP3_exact : (q11EdgeS003G017082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082E2LogP3 := by
  have hBridge1 : q11EdgeS003G017082E2LogP3 = N3.frac (10148411870112124507051839184676271243320462267675628930048009260649) (74630252517410749476356521369278066069319596977745517146341318760697515625) := rfl
  have hBridge2 : q11EdgeS003G017082E2LogP2 = N3.frac (468740043950143771062685543817374480673140401) (17725967174485380525590603125035487609307394600625) := rfl
  have hBridge3 : q11EdgeS003G017082E2LogY = N3.frac (-147140766507) (2051882489045) := rfl
  have hInt4 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147140766507 : Int) * (-147140766507 : Int) * (4210221748849504545012025 : Int) = (21650405168267492981049 : Int) * 2051882489045 * 2051882489045 := rfl
  have hBridge8 : (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) = N3.frac (21650405168267492981049) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E2LogY ^ 2) = (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) := pow_two q11EdgeS003G017082E2LogY
  have hBridge10 : (q11EdgeS003G017082E2LogY ^ 2) = N3.frac (21650405168267492981049) (4210221748849504545012025) := hBridge9.trans hBridge8
  have hInt11 : (17725967174485380525590603125035487609307394600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74630252517410749476356521369278066069319596977745517146341318760697515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (468740043950143771062685543817374480673140401 : Int) * (21650405168267492981049 : Int) * (74630252517410749476356521369278066069319596977745517146341318760697515625 : Int) = (10148411870112124507051839184676271243320462267675628930048009260649 : Int) * 17725967174485380525590603125035487609307394600625 * 4210221748849504545012025 := rfl
  have hBridge15 : (q11EdgeS003G017082E2LogP2 * (q11EdgeS003G017082E2LogY ^ 2)) = N3.frac (10148411870112124507051839184676271243320462267675628930048009260649) (74630252517410749476356521369278066069319596977745517146341318760697515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74630252517410749476356521369278066069319596977745517146341318760697515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74630252517410749476356521369278066069319596977745517146341318760697515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10148411870112124507051839184676271243320462267675628930048009260649 : Int) * 74630252517410749476356521369278066069319596977745517146341318760697515625 = (10148411870112124507051839184676271243320462267675628930048009260649 : Int) * 74630252517410749476356521369278066069319596977745517146341318760697515625 := rfl
  have hBridge19 : (q11EdgeS003G017082E2LogP2 * (q11EdgeS003G017082E2LogY ^ 2)) = q11EdgeS003G017082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E2LogY ^ 2) 2 q11EdgeS003G017082E2LogP2 q11EdgeS003G017082E2LogP3 q11EdgeS003G017082E2LogP2_exact hBridge19
theorem q11EdgeS003G017082E2LogP4_exact : (q11EdgeS003G017082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082E2LogP4 := by
  have hBridge1 : q11EdgeS003G017082E2LogP4 = N3.frac (219717228802382714110983940698089995419242327195122940015963006759531456921850959458440801) (314209912270933224803271390169104352030474770422462099733679767700138858186135873751743403250390625) := rfl
  have hBridge2 : q11EdgeS003G017082E2LogP3 = N3.frac (10148411870112124507051839184676271243320462267675628930048009260649) (74630252517410749476356521369278066069319596977745517146341318760697515625) := rfl
  have hBridge3 : q11EdgeS003G017082E2LogY = N3.frac (-147140766507) (2051882489045) := rfl
  have hInt4 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147140766507 : Int) * (-147140766507 : Int) * (4210221748849504545012025 : Int) = (21650405168267492981049 : Int) * 2051882489045 * 2051882489045 := rfl
  have hBridge8 : (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) = N3.frac (21650405168267492981049) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E2LogY ^ 2) = (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) := pow_two q11EdgeS003G017082E2LogY
  have hBridge10 : (q11EdgeS003G017082E2LogY ^ 2) = N3.frac (21650405168267492981049) (4210221748849504545012025) := hBridge9.trans hBridge8
  have hInt11 : (74630252517410749476356521369278066069319596977745517146341318760697515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (314209912270933224803271390169104352030474770422462099733679767700138858186135873751743403250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10148411870112124507051839184676271243320462267675628930048009260649 : Int) * (21650405168267492981049 : Int) * (314209912270933224803271390169104352030474770422462099733679767700138858186135873751743403250390625 : Int) = (219717228802382714110983940698089995419242327195122940015963006759531456921850959458440801 : Int) * 74630252517410749476356521369278066069319596977745517146341318760697515625 * 4210221748849504545012025 := rfl
  have hBridge15 : (q11EdgeS003G017082E2LogP3 * (q11EdgeS003G017082E2LogY ^ 2)) = N3.frac (219717228802382714110983940698089995419242327195122940015963006759531456921850959458440801) (314209912270933224803271390169104352030474770422462099733679767700138858186135873751743403250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (314209912270933224803271390169104352030474770422462099733679767700138858186135873751743403250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (314209912270933224803271390169104352030474770422462099733679767700138858186135873751743403250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (219717228802382714110983940698089995419242327195122940015963006759531456921850959458440801 : Int) * 314209912270933224803271390169104352030474770422462099733679767700138858186135873751743403250390625 = (219717228802382714110983940698089995419242327195122940015963006759531456921850959458440801 : Int) * 314209912270933224803271390169104352030474770422462099733679767700138858186135873751743403250390625 := rfl
  have hBridge19 : (q11EdgeS003G017082E2LogP3 * (q11EdgeS003G017082E2LogY ^ 2)) = q11EdgeS003G017082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E2LogY ^ 2) 3 q11EdgeS003G017082E2LogP3 q11EdgeS003G017082E2LogP4 q11EdgeS003G017082E2LogP3_exact hBridge19
theorem q11EdgeS003G017082E2LogP5_exact : (q11EdgeS003G017082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082E2LogP5 := by
  have hBridge1 : q11EdgeS003G017082E2LogP5 = N3.frac (4756967026020517980822487791566667776685757934324812529555303161962293944524023791691301237764878740484981380249) (1322893406347177879884493648493100289445534641293908855819363148967046922340266744119399479789669005487151823386976572265625) := rfl
  have hBridge2 : q11EdgeS003G017082E2LogP4 = N3.frac (219717228802382714110983940698089995419242327195122940015963006759531456921850959458440801) (314209912270933224803271390169104352030474770422462099733679767700138858186135873751743403250390625) := rfl
  have hBridge3 : q11EdgeS003G017082E2LogY = N3.frac (-147140766507) (2051882489045) := rfl
  have hInt4 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147140766507 : Int) * (-147140766507 : Int) * (4210221748849504545012025 : Int) = (21650405168267492981049 : Int) * 2051882489045 * 2051882489045 := rfl
  have hBridge8 : (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) = N3.frac (21650405168267492981049) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E2LogY ^ 2) = (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) := pow_two q11EdgeS003G017082E2LogY
  have hBridge10 : (q11EdgeS003G017082E2LogY ^ 2) = N3.frac (21650405168267492981049) (4210221748849504545012025) := hBridge9.trans hBridge8
  have hInt11 : (314209912270933224803271390169104352030474770422462099733679767700138858186135873751743403250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1322893406347177879884493648493100289445534641293908855819363148967046922340266744119399479789669005487151823386976572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (219717228802382714110983940698089995419242327195122940015963006759531456921850959458440801 : Int) * (21650405168267492981049 : Int) * (1322893406347177879884493648493100289445534641293908855819363148967046922340266744119399479789669005487151823386976572265625 : Int) = (4756967026020517980822487791566667776685757934324812529555303161962293944524023791691301237764878740484981380249 : Int) * 314209912270933224803271390169104352030474770422462099733679767700138858186135873751743403250390625 * 4210221748849504545012025 := rfl
  have hBridge15 : (q11EdgeS003G017082E2LogP4 * (q11EdgeS003G017082E2LogY ^ 2)) = N3.frac (4756967026020517980822487791566667776685757934324812529555303161962293944524023791691301237764878740484981380249) (1322893406347177879884493648493100289445534641293908855819363148967046922340266744119399479789669005487151823386976572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1322893406347177879884493648493100289445534641293908855819363148967046922340266744119399479789669005487151823386976572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1322893406347177879884493648493100289445534641293908855819363148967046922340266744119399479789669005487151823386976572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4756967026020517980822487791566667776685757934324812529555303161962293944524023791691301237764878740484981380249 : Int) * 1322893406347177879884493648493100289445534641293908855819363148967046922340266744119399479789669005487151823386976572265625 = (4756967026020517980822487791566667776685757934324812529555303161962293944524023791691301237764878740484981380249 : Int) * 1322893406347177879884493648493100289445534641293908855819363148967046922340266744119399479789669005487151823386976572265625 := rfl
  have hBridge19 : (q11EdgeS003G017082E2LogP4 * (q11EdgeS003G017082E2LogY ^ 2)) = q11EdgeS003G017082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E2LogY ^ 2) 4 q11EdgeS003G017082E2LogP4 q11EdgeS003G017082E2LogP5 q11EdgeS003G017082E2LogP4_exact hBridge19
theorem q11EdgeS003G017082E2LogP6_exact : (q11EdgeS003G017082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082E2LogP6 := by
  have hBridge1 : q11EdgeS003G017082E2LogP6 = N3.frac (102990263485432668256578138879281204321158980018912008191669836784134004298758259671543435932185633817540962653373054840248063619901201) (5569674590812493509572594136950184509992816941410920663415181897186682635817704359835294173393274500973533184353139967382484900436897778047119140625) := rfl
  have hBridge2 : q11EdgeS003G017082E2LogP5 = N3.frac (4756967026020517980822487791566667776685757934324812529555303161962293944524023791691301237764878740484981380249) (1322893406347177879884493648493100289445534641293908855819363148967046922340266744119399479789669005487151823386976572265625) := rfl
  have hBridge3 : q11EdgeS003G017082E2LogY = N3.frac (-147140766507) (2051882489045) := rfl
  have hInt4 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-147140766507 : Int) * (-147140766507 : Int) * (4210221748849504545012025 : Int) = (21650405168267492981049 : Int) * 2051882489045 * 2051882489045 := rfl
  have hBridge8 : (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) = N3.frac (21650405168267492981049) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E2LogY ^ 2) = (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) := pow_two q11EdgeS003G017082E2LogY
  have hBridge10 : (q11EdgeS003G017082E2LogY ^ 2) = N3.frac (21650405168267492981049) (4210221748849504545012025) := hBridge9.trans hBridge8
  have hInt11 : (1322893406347177879884493648493100289445534641293908855819363148967046922340266744119399479789669005487151823386976572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5569674590812493509572594136950184509992816941410920663415181897186682635817704359835294173393274500973533184353139967382484900436897778047119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4756967026020517980822487791566667776685757934324812529555303161962293944524023791691301237764878740484981380249 : Int) * (21650405168267492981049 : Int) * (5569674590812493509572594136950184509992816941410920663415181897186682635817704359835294173393274500973533184353139967382484900436897778047119140625 : Int) = (102990263485432668256578138879281204321158980018912008191669836784134004298758259671543435932185633817540962653373054840248063619901201 : Int) * 1322893406347177879884493648493100289445534641293908855819363148967046922340266744119399479789669005487151823386976572265625 * 4210221748849504545012025 := rfl
  have hBridge15 : (q11EdgeS003G017082E2LogP5 * (q11EdgeS003G017082E2LogY ^ 2)) = N3.frac (102990263485432668256578138879281204321158980018912008191669836784134004298758259671543435932185633817540962653373054840248063619901201) (5569674590812493509572594136950184509992816941410920663415181897186682635817704359835294173393274500973533184353139967382484900436897778047119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5569674590812493509572594136950184509992816941410920663415181897186682635817704359835294173393274500973533184353139967382484900436897778047119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5569674590812493509572594136950184509992816941410920663415181897186682635817704359835294173393274500973533184353139967382484900436897778047119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102990263485432668256578138879281204321158980018912008191669836784134004298758259671543435932185633817540962653373054840248063619901201 : Int) * 5569674590812493509572594136950184509992816941410920663415181897186682635817704359835294173393274500973533184353139967382484900436897778047119140625 = (102990263485432668256578138879281204321158980018912008191669836784134004298758259671543435932185633817540962653373054840248063619901201 : Int) * 5569674590812493509572594136950184509992816941410920663415181897186682635817704359835294173393274500973533184353139967382484900436897778047119140625 := rfl
  have hBridge19 : (q11EdgeS003G017082E2LogP5 * (q11EdgeS003G017082E2LogY ^ 2)) = q11EdgeS003G017082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E2LogY ^ 2) 5 q11EdgeS003G017082E2LogP5 q11EdgeS003G017082E2LogP6 q11EdgeS003G017082E2LogP5_exact hBridge19
def q11EdgeS003G017082E2LogPositive : QI := ⟨((-105138134979 : Rat) / 68719476736), ((-841105079831 : Rat) / 549755813888)⟩
theorem q11EdgeS003G017082E2LogPositive_exact : logPos q11EdgeS003G017082E2LogArgument q11EdgeS003G017082E2LogK = q11EdgeS003G017082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082E2LogArgument q11EdgeS003G017082E2LogK q11EdgeS003G017082E2LogDown q11EdgeS003G017082E2LogUp q11EdgeS003G017082E2LogY q11EdgeS003G017082E2LogH0 q11EdgeS003G017082E2LogP6 q11EdgeS003G017082E2LogPositive
    q11EdgeS003G017082E2LogDown_exact q11EdgeS003G017082E2LogUp_exact q11EdgeS003G017082E2LogY_exact q11EdgeS003G017082E2LogH0_exact q11EdgeS003G017082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082E2LogDown = N3.frac (952370861269) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G017082E2LogUp = N3.frac (476185430635) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G017082E2LogY = N3.frac (-147140766507) (2051882489045) := rfl
  have hBridge7 : q11EdgeS003G017082E2LogH0 = N3.frac (14576848211450560503060212007131752383192137755950296522985289528812850073608406470348578417209798044346125619804981666122724) (14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875) := rfl
  have hBridge8 : q11EdgeS003G017082E2LogP6 = N3.frac (102990263485432668256578138879281204321158980018912008191669836784134004298758259671543435932185633817540962653373054840248063619901201) (5569674590812493509572594136950184509992816941410920663415181897186682635817704359835294173393274500973533184353139967382484900436897778047119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (952370861269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 952370861268 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2051882489045 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2051882489044 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-147140766507 : Int) * 1 < (0 : Int) * 2051882489045 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147140766506 rfl
  have hBridge16 : q11EdgeS003G017082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G017082E2LogY) = N3.frac (147140766507) (2051882489045) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-147140766507) (2051882489045))
  have hInt18 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29858639968925525445476369510264675289579449190128086367236031801101786956643386776882466733876546332612335307529877044712422338818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-147140766507 : Int) * (14576848211450560503060212007131752383192137755950296522985289528812850073608406470348578417209798044346125619804981666122724 : Int) * (29858639968925525445476369510264675289579449190128086367236031801101786956643386776882466733876546332612335307529877044712422338818359375 : Int) = (-2144848619089027486755059113903290996201015132866461530585992445154843621582012299405908195786046524475758501313815462210379564090805068 : Int) * 2051882489045 * 14551827469818956678729430133424103183900881054232997414012994638637516145742934185313394277686359060358670057256742294921875 := rfl
  have hBridge22 : (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogH0) = N3.frac (-2144848619089027486755059113903290996201015132866461530585992445154843621582012299405908195786046524475758501313815462210379564090805068) (29858639968925525445476369510264675289579449190128086367236031801101786956643386776882466733876546332612335307529877044712422338818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29858639968925525445476369510264675289579449190128086367236031801101786956643386776882466733876546332612335307529877044712422338818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29858639968925525445476369510264675289579449190128086367236031801101786956643386776882466733876546332612335307529877044712422338818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2144848619089027486755059113903290996201015132866461530585992445154843621582012299405908195786046524475758501313815462210379564090805068 : Int) * (29858639968925525445476369510264675289579449190128086367236031801101786956643386776882466733876546332612335307529877044712422338818359375 : Int) = (-4289697238178054973510118227806581992402030265732923061171984890309687243164024598811816391572093048951517002627630924420759128181610136 : Int) * 1 * 29858639968925525445476369510264675289579449190128086367236031801101786956643386776882466733876546332612335307529877044712422338818359375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogH0)) = N3.frac (-4289697238178054973510118227806581992402030265732923061171984890309687243164024598811816391572093048951517002627630924420759128181610136) (29858639968925525445476369510264675289579449190128086367236031801101786956643386776882466733876546332612335307529877044712422338818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5569674590812493509572594136950184509992816941410920663415181897186682635817704359835294173393274500973533184353139967382484900436897778047119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11428317762567031071304721991842918197536064900813283824993366101440835649808112490736791734741977896720503545978425684534043231045590820777552781557286376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147140766507 : Int) * (102990263485432668256578138879281204321158980018912008191669836784134004298758259671543435932185633817540962653373054840248063619901201 : Int) * (11428317762567031071304721991842918197536064900813283824993366101440835649808112490736791734741977896720503545978425684534043231045590820777552781557286376953125 : Int) = (15154066312004456235811154699636934345013412918589010241508962756689061288722523356368247218806240231726597826687971838214246515054763814749874907 : Int) * 2051882489045 * 5569674590812493509572594136950184509992816941410920663415181897186682635817704359835294173393274500973533184353139967382484900436897778047119140625 := rfl
  have hBridge32 : ((-q11EdgeS003G017082E2LogY) * q11EdgeS003G017082E2LogP6) = N3.frac (15154066312004456235811154699636934345013412918589010241508962756689061288722523356368247218806240231726597826687971838214246515054763814749874907) (11428317762567031071304721991842918197536064900813283824993366101440835649808112490736791734741977896720503545978425684534043231045590820777552781557286376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2051882489045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-147140766507 : Int) * (-147140766507 : Int) * (4210221748849504545012025 : Int) = (21650405168267492981049 : Int) * 2051882489045 * 2051882489045 := rfl
  have hBridge37 : (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) = N3.frac (21650405168267492981049) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G017082E2LogY ^ 2) = (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogY) := pow_two q11EdgeS003G017082E2LogY
  have hBridge39 : (q11EdgeS003G017082E2LogY ^ 2) = N3.frac (21650405168267492981049) (4210221748849504545012025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4210221748849504545012025 - (21650405168267492981049 : Int) * 1) * (4210221748849504545012025 : Int) = (4188571343681237052030976 : Int) * 1 * 4210221748849504545012025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G017082E2LogY ^ 2)) = N3.frac (4188571343681237052030976) (4210221748849504545012025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11428317762567031071304721991842918197536064900813283824993366101440835649808112490736791734741977896720503545978425684534043231045590820777552781557286376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4210221748849504545012025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (11369549430466970750202248009825300821833379505041397265915497726951117451669091667587432419692208018696964749322321251702922583894184073964815174860800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4188571343681237052030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15154066312004456235811154699636934345013412918589010241508962756689061288722523356368247218806240231726597826687971838214246515054763814749874907 : Int) * 4210221748849504545012025 * (11369549430466970750202248009825300821833379505041397265915497726951117451669091667587432419692208018696964749322321251702922583894184073964815174860800000000000 : Int) = (15154066312004456235811154699636934345013412918589010241508962756689061288722523356368247218806240231726597826687971838214246515054763814749874907 : Int) * 11428317762567031071304721991842918197536064900813283824993366101440835649808112490736791734741977896720503545978425684534043231045590820777552781557286376953125 * (4188571343681237052030976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G017082E2LogY) * q11EdgeS003G017082E2LogP6) / ((1 : Rat) - (q11EdgeS003G017082E2LogY ^ 2))) = N3.frac (15154066312004456235811154699636934345013412918589010241508962756689061288722523356368247218806240231726597826687971838214246515054763814749874907) (11369549430466970750202248009825300821833379505041397265915497726951117451669091667587432419692208018696964749322321251702922583894184073964815174860800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11369549430466970750202248009825300821833379505041397265915497726951117451669091667587432419692208018696964749322321251702922583894184073964815174860800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5684774715233485375101124004912650410916689752520698632957748863475558725834545833793716209846104009348482374661160625851461291947092036982407587430400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15154066312004456235811154699636934345013412918589010241508962756689061288722523356368247218806240231726597826687971838214246515054763814749874907 : Int) * (5684774715233485375101124004912650410916689752520698632957748863475558725834545833793716209846104009348482374661160625851461291947092036982407587430400000000000 : Int) = (15154066312004456235811154699636934345013412918589010241508962756689061288722523356368247218806240231726597826687971838214246515054763814749874907 : Int) * 1 * 11369549430466970750202248009825300821833379505041397265915497726951117451669091667587432419692208018696964749322321251702922583894184073964815174860800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G017082E2LogY) * q11EdgeS003G017082E2LogP6) / ((1 : Rat) - (q11EdgeS003G017082E2LogY ^ 2)))) = N3.frac (15154066312004456235811154699636934345013412918589010241508962756689061288722523356368247218806240231726597826687971838214246515054763814749874907) (5684774715233485375101124004912650410916689752520698632957748863475558725834545833793716209846104009348482374661160625851461291947092036982407587430400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G017082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G017082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G017082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G017082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((476185430635 : Int) * 1099511627776 - (952370861269 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G017082E2LogUp - q11EdgeS003G017082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (952370861269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (952370861269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (952370861269 : Int) = (1 : Int) * 1099511627776 * (952370861269 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G017082E2LogUp - q11EdgeS003G017082E2LogDown) / q11EdgeS003G017082E2LogDown) = N3.frac (1) (952370861269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (29858639968925525445476369510264675289579449190128086367236031801101786956643386776882466733876546332612335307529877044712422338818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5684774715233485375101124004912650410916689752520698632957748863475558725834545833793716209846104009348482374661160625851461291947092036982407587430400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12506504373513667825222472810807830904016717455545536992507047499646229196836000834346175661661428820566661224254553376873214842283602481361296692346880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4289697238178054973510118227806581992402030265732923061171984890309687243164024598811816391572093048951517002627630924420759128181610136 : Int) * 5684774715233485375101124004912650410916689752520698632957748863475558725834545833793716209846104009348482374661160625851461291947092036982407587430400000000000 - (15154066312004456235811154699636934345013412918589010241508962756689061288722523356368247218806240231726597826687971838214246515054763814749874907 : Int) * 29858639968925525445476369510264675289579449190128086367236031801101786956643386776882466733876546332612335307529877044712422338818359375) * (12506504373513667825222472810807830904016717455545536992507047499646229196836000834346175661661428820566661224254553376873214842283602481361296692346880000000000 : Int) = (-1796770292490148068362380711046755739010024948354796890157233927925242925559613135101589802522466909213927918955120886324382342935742288027065149722043712482069 : Int) * 29858639968925525445476369510264675289579449190128086367236031801101786956643386776882466733876546332612335307529877044712422338818359375 * 5684774715233485375101124004912650410916689752520698632957748863475558725834545833793716209846104009348482374661160625851461291947092036982407587430400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082E2LogY) * q11EdgeS003G017082E2LogP6) / ((1 : Rat) - (q11EdgeS003G017082E2LogY ^ 2))))) = N3.frac (-1796770292490148068362380711046755739010024948354796890157233927925242925559613135101589802522466909213927918955120886324382342935742288027065149722043712482069) (12506504373513667825222472810807830904016717455545536992507047499646229196836000834346175661661428820566661224254553376873214842283602481361296692346880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G017082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12506504373513667825222472810807830904016717455545536992507047499646229196836000834346175661661428820566661224254553376873214842283602481361296692346880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (610669158862972061778441055215226118360191282009059423462258178693663535001757853239559358479561954129231505090554364105137443470879027410219565056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1796770292490148068362380711046755739010024948354796890157233927925242925559613135101589802522466909213927918955120886324382342935742288027065149722043712482069 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 12506504373513667825222472810807830904016717455545536992507047499646229196836000834346175661661428820566661224254553376873214842283602481361296692346880000000000) * (610669158862972061778441055215226118360191282009059423462258178693663535001757853239559358479561954129231505090554364105137443470879027410219565056000000000000000000000 : Int) = (-934300135879560355454644651485133600124602920061779910909246624973318367962439113429177130734000239155025471677063832012864827533160548284082011663882144949737126385441 : Int) * 12506504373513667825222472810807830904016717455545536992507047499646229196836000834346175661661428820566661224254553376873214842283602481361296692346880000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082E2LogY) * q11EdgeS003G017082E2LogP6) / ((1 : Rat) - (q11EdgeS003G017082E2LogY ^ 2))))) + ((q11EdgeS003G017082E2LogK : Rat) * L2.hi)) = N3.frac (-934300135879560355454644651485133600124602920061779910909246624973318367962439113429177130734000239155025471677063832012864827533160548284082011663882144949737126385441) (610669158862972061778441055215226118360191282009059423462258178693663535001757853239559358479561954129231505090554364105137443470879027410219565056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (29858639968925525445476369510264675289579449190128086367236031801101786956643386776882466733876546332612335307529877044712422338818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5684774715233485375101124004912650410916689752520698632957748863475558725834545833793716209846104009348482374661160625851461291947092036982407587430400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (62532521867568339126112364054039154520083587277727684962535237498231145984180004171730878308307144102833306121272766884366074211418012406806483461734400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4289697238178054973510118227806581992402030265732923061171984890309687243164024598811816391572093048951517002627630924420759128181610136 : Int) * 5684774715233485375101124004912650410916689752520698632957748863475558725834545833793716209846104009348482374661160625851461291947092036982407587430400000000000 + (15154066312004456235811154699636934345013412918589010241508962756689061288722523356368247218806240231726597826687971838214246515054763814749874907 : Int) * 29858639968925525445476369510264675289579449190128086367236031801101786956643386776882466733876546332612335307529877044712422338818359375) * (62532521867568339126112364054039154520083587277727684962535237498231145984180004171730878308307144102833306121272766884366074211418012406806483461734400000000000 : Int) = (-8983851462450406952353039457196590849646732729218394155701960681400901430617418516159597117098494444630825857490506446469724579298270726711994543806294065162391 : Int) * 29858639968925525445476369510264675289579449190128086367236031801101786956643386776882466733876546332612335307529877044712422338818359375 * 5684774715233485375101124004912650410916689752520698632957748863475558725834545833793716209846104009348482374661160625851461291947092036982407587430400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082E2LogY) * q11EdgeS003G017082E2LogP6) / ((1 : Rat) - (q11EdgeS003G017082E2LogY ^ 2))))) = N3.frac (-8983851462450406952353039457196590849646732729218394155701960681400901430617418516159597117098494444630825857490506446469724579298270726711994543806294065162391) (62532521867568339126112364054039154520083587277727684962535237498231145984180004171730878308307144102833306121272766884366074211418012406806483461734400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (62532521867568339126112364054039154520083587277727684962535237498231145984180004171730878308307144102833306121272766884366074211418012406806483461734400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (952370861269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (62532521867568339126112364054039154520083587277727684962535237498231145984180004171730878308307144102833306121272766884366074211418012406806483461734400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8983851462450406952353039457196590849646732729218394155701960681400901430617418516159597117098494444630825857490506446469724579298270726711994543806294065162391 : Int) * 952370861269 + (1 : Int) * 62532521867568339126112364054039154520083587277727684962535237498231145984180004171730878308307144102833306121272766884366074211418012406806483461734400000000000) * (62532521867568339126112364054039154520083587277727684962535237498231145984180004171730878308307144102833306121272766884366074211418012406806483461734400000000000 : Int) = (-8983851462384747108682217780116047188494784791081918987002930247097750222938161862465674446434103254380428314168907102653006793979900943072870225188694065162391 : Int) * 62532521867568339126112364054039154520083587277727684962535237498231145984180004171730878308307144102833306121272766884366074211418012406806483461734400000000000 * 952370861269 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082E2LogY) * q11EdgeS003G017082E2LogP6) / ((1 : Rat) - (q11EdgeS003G017082E2LogY ^ 2))))) + ((q11EdgeS003G017082E2LogUp - q11EdgeS003G017082E2LogDown) / q11EdgeS003G017082E2LogDown)) = N3.frac (-8983851462384747108682217780116047188494784791081918987002930247097750222938161862465674446434103254380428314168907102653006793979900943072870225188694065162391) (62532521867568339126112364054039154520083587277727684962535237498231145984180004171730878308307144102833306121272766884366074211418012406806483461734400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G017082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (62532521867568339126112364054039154520083587277727684962535237498231145984180004171730878308307144102833306121272766884366074211418012406806483461734400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (610669158862972061778441055215226118360191282009059423462258178693663535001757853239559358479561954129231505090554364105137443470879027410219565056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8983851462384747108682217780116047188494784791081918987002930247097750222938161862465674446434103254380428314168907102653006793979900943072870225188694065162391 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 62532521867568339126112364054039154520083587277727684962535237498231145984180004171730878308307144102833306121272766884366074211418012406806483461734400000000000) * (610669158862972061778441055215226118360191282009059423462258178693663535001757853239559358479561954129231505090554364105137443470879027410219565056000000000000000000000 : Int) = (-934300135878915890286141225519773559257341546245372256877768045216639463911804598897548841103662433490643899047929929501394402406780118295496194556027061726479636474079 : Int) * 62532521867568339126112364054039154520083587277727684962535237498231145984180004171730878308307144102833306121272766884366074211418012406806483461734400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082E2LogY) * q11EdgeS003G017082E2LogP6) / ((1 : Rat) - (q11EdgeS003G017082E2LogY ^ 2))))) + ((q11EdgeS003G017082E2LogUp - q11EdgeS003G017082E2LogDown) / q11EdgeS003G017082E2LogDown)) + ((q11EdgeS003G017082E2LogK : Rat) * L2.lo)) = N3.frac (-934300135878915890286141225519773559257341546245372256877768045216639463911804598897548841103662433490643899047929929501394402406780118295496194556027061726479636474079) (610669158862972061778441055215226118360191282009059423462258178693663535001757853239559358479561954129231505090554364105137443470879027410219565056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (610669158862972061778441055215226118360191282009059423462258178693663535001757853239559358479561954129231505090554364105137443470879027410219565056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1682210159664 : Int) * 610669158862972061778441055215226118360191282009059423462258178693663535001757853239559358479561954129231505090554364105137443470879027410219565056000000000000000000000 ≤ (-934300135879560355454644651485133600124602920061779910909246624973318367962439113429177130734000239155025471677063832012864827533160548284082011663882144949737126385441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487424828709097992546707912727105307270267109227101624010086833740572784980179763335566515199027093609847078854024169769325972398830643714719720076154464643126902390784 rfl
  have hInt115 : (-934300135879560355454644651485133600124602920061779910909246624973318367962439113429177130734000239155025471677063832012864827533160548284082011663882144949737126385441 : Int) * 1099511627776 < ((-1682210159664 : Int)+1) * 610669158862972061778441055215226118360191282009059423462258178693663535001757853239559358479561954129231505090554364105137443470879027410219565056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123244330153874069231733142488120811089924172781957799452171344953090750021578089903992843280534860519384426236530194335811471072048383695499844979845535356873097609215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082E2LogY) * q11EdgeS003G017082E2LogP6) / ((1 : Rat) - (q11EdgeS003G017082E2LogY ^ 2))))) + ((q11EdgeS003G017082E2LogK : Rat) * L2.hi))) = N3.frac (-1682210159664) 1099511627776 := root129_rdn_cert (-1682210159664 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (610669158862972061778441055215226118360191282009059423462258178693663535001757853239559358479561954129231505090554364105137443470879027410219565056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1682210159662 : Int)-1) * 610669158862972061778441055215226118360191282009059423462258178693663535001757853239559358479561954129231505090554364105137443470879027410219565056000000000000000000000 < (-934300135878915890286141225519773559257341546245372256877768045216639463911804598897548841103662433490643899047929929501394402406780118295496194556027061726479636474079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585352616312261939773989581380315061038480888154504172890492455519784248296568877319509175515601205318400685217611447653465624708748484829271265739946018268657479581695 rfl
  have hInt119 : (-934300135878915890286141225519773559257341546245372256877768045216639463911804598897548841103662433490643899047929929501394402406780118295496194556027061726479636474079 : Int) * 1099511627776 ≤ (-1682210159662 : Int) * 610669158862972061778441055215226118360191282009059423462258178693663535001757853239559358479561954129231505090554364105137443470879027410219565056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25316542550710122004451473834911057321710393854555250571765723173879286705188975920050182963960748810830819872942916451671818762130542580948299316053981731342520418304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082E2LogY) * q11EdgeS003G017082E2LogP6) / ((1 : Rat) - (q11EdgeS003G017082E2LogY ^ 2))))) + ((q11EdgeS003G017082E2LogUp - q11EdgeS003G017082E2LogDown) / q11EdgeS003G017082E2LogDown)) + ((q11EdgeS003G017082E2LogK : Rat) * L2.lo))) = N3.frac (-1682210159662) 1099511627776 := root129_rup_cert (-1682210159662 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G017082E2LogPositive.lo = N3.frac (-105138134979) (68719476736) := rfl
  have hBridge122 : q11EdgeS003G017082E2LogPositive.hi = N3.frac (-841105079831) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1682210159664 : Int) * 68719476736 = (-105138134979 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082E2LogY) * q11EdgeS003G017082E2LogP6) / ((1 : Rat) - (q11EdgeS003G017082E2LogY ^ 2))))) + ((q11EdgeS003G017082E2LogK : Rat) * L2.hi))) = q11EdgeS003G017082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1682210159662 : Int) * 549755813888 = (-841105079831 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G017082E2LogY * q11EdgeS003G017082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082E2LogY) * q11EdgeS003G017082E2LogP6) / ((1 : Rat) - (q11EdgeS003G017082E2LogY ^ 2))))) + ((q11EdgeS003G017082E2LogUp - q11EdgeS003G017082E2LogDown) / q11EdgeS003G017082E2LogDown)) + ((q11EdgeS003G017082E2LogK : Rat) * L2.lo))) = q11EdgeS003G017082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G017082E2LogValue : QI := ⟨((-105138134979 : Rat) / 68719476736), ((-841105079831 : Rat) / 549755813888)⟩
theorem q11EdgeS003G017082E2LogValue_exact : logI q11EdgeS003G017082E2LogArgument = q11EdgeS003G017082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082E2LogArgument q11EdgeS003G017082E2LogK q11EdgeS003G017082E2LogPositive q11EdgeS003G017082E2LogValue q11EdgeS003G017082E2LogK_exact q11EdgeS003G017082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082E2LogArgument = N3.frac (5592483938669015073093234518907780580598881) (25826078343134631049929012346377372025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt7 : (0 : Int) * 25826078343134631049929012346377372025000000 < (5592483938669015073093234518907780580598881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5592483938669015073093234518907780580598880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082E2LogPositive.lo = N3.frac (-105138134979) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G017082E2LogPositive.hi = N3.frac (-841105079831) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G017082E2LogValue.lo = N3.frac (-105138134979) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G017082E2LogValue.hi = N3.frac (-841105079831) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-105138134979 : Int) * 68719476736 = (-105138134979 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G017082E2LogPositive.lo = q11EdgeS003G017082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-841105079831 : Int) * 549755813888 = (-841105079831 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G017082E2LogPositive.hi = q11EdgeS003G017082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082E2AtanMagnitude : Rat := ((1855820189931984946609 : Rat) / 1465747372950000000000)
def q11EdgeS003G017082E2AtanReduced : Rat := ((1465747372950000000000 : Rat) / 1855820189931984946609)
def q11EdgeS003G017082E2AtanRatio : Rat := ((295528922004045160173 : Rat) / 11820522878577939786436)
def q11EdgeS003G017082E2AtanDown : Rat := ((6872316255 : Rat) / 274877906944)
def q11EdgeS003G017082E2AtanUp : Rat := ((27489265021 : Rat) / 1099511627776)
def q11EdgeS003G017082E2AtanIndex : Nat := 3
theorem q11EdgeS003G017082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082E2AtanArgument = q11EdgeS003G017082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082E2AtanArgument = N3.frac (1855820189931984946609) (1465747372950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt5 : (0 : Int) * 1465747372950000000000 ≤ (1855820189931984946609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1855820189931984946609 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082E2AtanMagnitude = N3.frac (1855820189931984946609) (1465747372950000000000) := rfl
  have hInt8 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1855820189931984946609 : Int) * 1465747372950000000000 = (1855820189931984946609 : Int) * 1465747372950000000000 := rfl
  have hBridge11 : q11EdgeS003G017082E2AtanArgument = q11EdgeS003G017082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082E2AtanMagnitude = q11EdgeS003G017082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G017082E2AtanMagnitude = N3.frac (1855820189931984946609) (1465747372950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt5 : (1 : Int) * 1465747372950000000000 < (1855820189931984946609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390072816981984946608 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1855820189931984946609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1855820189931984946609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1465747372950000000000 * (1855820189931984946609 : Int) = (1465747372950000000000 : Int) * 1 * (1855820189931984946609 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082E2AtanMagnitude) = N3.frac (1465747372950000000000) (1855820189931984946609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082E2AtanReduced = N3.frac (1465747372950000000000) (1855820189931984946609) := rfl
  have hInt14 : (1855820189931984946609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1855820189931984946609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1465747372950000000000 : Int) * 1855820189931984946609 = (1465747372950000000000 : Int) * 1855820189931984946609 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082E2AtanMagnitude) = q11EdgeS003G017082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082E2AtanIndex_exact : atIdx q11EdgeS003G017082E2AtanReduced = q11EdgeS003G017082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G017082E2AtanReduced = N3.frac (1465747372950000000000) (1855820189931984946609) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1855820189931984946609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1855820189931984946608 rfl
  have hInt12 : (1 : Int) * 1855820189931984946609 ≤ (1465747372950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9870158793668015053391 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G017082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1855820189931984946609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1855820189931984946608 rfl
  have hInt24 : (3 : Int) * 1855820189931984946609 ≤ (1465747372950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6158518413804045160173 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G017082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1855820189931984946609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1855820189931984946608 rfl
  have hInt36 : (5 : Int) * 1855820189931984946609 ≤ (1465747372950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2446878033940075266955 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G017082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G017082E2AtanIndex]
theorem q11EdgeS003G017082E2AtanRatio_exact : (q11EdgeS003G017082E2AtanReduced - (q11EdgeS003G017082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082E2AtanReduced * ((q11EdgeS003G017082E2AtanIndex : Rat) / 4)) = q11EdgeS003G017082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G017082E2AtanReduced = N3.frac (1465747372950000000000) (1855820189931984946609) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G017082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G017082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G017082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1855820189931984946609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7423280759727939786436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1465747372950000000000 : Int) * 4 - (3 : Int) * 1855820189931984946609) * (7423280759727939786436 : Int) = (295528922004045160173 : Int) * 1855820189931984946609 * 4 := rfl
  have hBridge16 : (q11EdgeS003G017082E2AtanReduced - ((q11EdgeS003G017082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (295528922004045160173) (7423280759727939786436) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1855820189931984946609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1855820189931984946609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1465747372950000000000 : Int) * (3 : Int) * (1855820189931984946609 : Int) = (1099310529712500000000 : Int) * 1855820189931984946609 * 4 := rfl
  have hBridge22 : (q11EdgeS003G017082E2AtanReduced * ((q11EdgeS003G017082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1099310529712500000000) (1855820189931984946609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1855820189931984946609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1855820189931984946609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1855820189931984946609 + (1099310529712500000000 : Int) * 1) * (1855820189931984946609 : Int) = (2955130719644484946609 : Int) * 1 * 1855820189931984946609 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082E2AtanReduced * ((q11EdgeS003G017082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2955130719644484946609) (1855820189931984946609) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7423280759727939786436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1855820189931984946609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11820522878577939786436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2955130719644484946609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (295528922004045160173 : Int) * 1855820189931984946609 * (11820522878577939786436 : Int) = (295528922004045160173 : Int) * 7423280759727939786436 * (2955130719644484946609 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082E2AtanReduced - ((q11EdgeS003G017082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082E2AtanReduced * ((q11EdgeS003G017082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (295528922004045160173) (11820522878577939786436) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082E2AtanRatio = N3.frac (295528922004045160173) (11820522878577939786436) := rfl
  have hInt35 : (11820522878577939786436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11820522878577939786436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (295528922004045160173 : Int) * 11820522878577939786436 = (295528922004045160173 : Int) * 11820522878577939786436 := rfl
  have hBridge38 : ((q11EdgeS003G017082E2AtanReduced - ((q11EdgeS003G017082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082E2AtanReduced * ((q11EdgeS003G017082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082E2AtanDown_exact : rdn q11EdgeS003G017082E2AtanRatio = q11EdgeS003G017082E2AtanDown := by
  have hBridge1 : q11EdgeS003G017082E2AtanRatio = N3.frac (295528922004045160173) (11820522878577939786436) := rfl
  have hInt2 : 0 < (11820522878577939786436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27489265020 : Int) * 11820522878577939786436 ≤ (295528922004045160173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3351970603488470496528 rfl
  have hInt4 : (295528922004045160173 : Int) * 1099511627776 < ((27489265020 : Int)+1) * 11820522878577939786436 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8468552275089469289907 rfl
  have hBridge5 : (rdn q11EdgeS003G017082E2AtanRatio) = N3.frac (27489265020) 1099511627776 := root129_rdn_cert (27489265020 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082E2AtanDown = N3.frac (6872316255) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27489265020 : Int) * 274877906944 = (6872316255 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082E2AtanRatio) = q11EdgeS003G017082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082E2AtanUp_exact : rup q11EdgeS003G017082E2AtanRatio = q11EdgeS003G017082E2AtanUp := by
  have hBridge1 : q11EdgeS003G017082E2AtanRatio = N3.frac (295528922004045160173) (11820522878577939786436) := rfl
  have hInt2 : 0 < (11820522878577939786436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27489265021 : Int)-1) * 11820522878577939786436 < (295528922004045160173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3351970603488470496527 rfl
  have hInt4 : (295528922004045160173 : Int) * 1099511627776 ≤ (27489265021 : Int) * 11820522878577939786436 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8468552275089469289908 rfl
  have hBridge5 : (rup q11EdgeS003G017082E2AtanRatio) = N3.frac (27489265021) 1099511627776 := root129_rup_cert (27489265021 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082E2AtanUp = N3.frac (27489265021) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27489265021 : Int) * 1099511627776 = (27489265021 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082E2AtanRatio) = q11EdgeS003G017082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082E2AtanH0 : Rat := ((27083237253933218818079352539652386320481465246716568337108070304657940262174643647050104753457974018533826855512511 : Rat) / (11 * 2 ^ 380))
def q11EdgeS003G017082E2AtanH1 : Rat := ((358383933041538209688411879738729074173615067252145113415714388722988149322905157825199959811 : Rat) / (33 * 2 ^ 304))
def q11EdgeS003G017082E2AtanH2 : Rat := ((4742833134072137105077611420952750511485639834368389623513008295832891 : Rat) / (55 * 2 ^ 228))
def q11EdgeS003G017082E2AtanH3 : Rat := ((62768383575832089968468472647640469070580490631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G017082E2AtanH4 : Rat := ((830711442408678922585271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G017082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082E2AtanP1 : Rat := ((47228730708737225025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G017082E2AtanP2 : Rat := ((2230553004358418585618390636137486250625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G017082E2AtanP3 : Rat := ((105346187174408521187315173257229134072006945897054171890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G017082E2AtanP4 : Rat := ((4975366705252367321809528744680569445626283608674460647199400764110920312890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G017082E2AtanP5 : Rat := ((234980254299581230264905252481034114701611948387486627817786012534657180907865121513256298837890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G017082E2AtanP6 : Rat := ((11097819152185514405203064802533084611986576171144549518347500817648569502731513736696509576903748087624983886962890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G017082E2AtanH6_exact : hsum (-q11EdgeS003G017082E2AtanDown ^ 2) 6 0 = q11EdgeS003G017082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G017082E2AtanDown = N3.frac (6872316255) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6872316255 : Int) * (6872316255 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47228730708737225025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E2AtanDown ^ 2) = (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) := pow_two q11EdgeS003G017082E2AtanDown
  have hBridge8 : (q11EdgeS003G017082E2AtanDown ^ 2) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082E2AtanDown ^ 2)) = N3.frac (-47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082E2AtanH5_exact : hsum (-q11EdgeS003G017082E2AtanDown ^ 2) 5 1 = q11EdgeS003G017082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G017082E2AtanDown = N3.frac (6872316255) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6872316255 : Int) * (6872316255 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47228730708737225025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E2AtanDown ^ 2) = (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) := pow_two q11EdgeS003G017082E2AtanDown
  have hBridge8 : (q11EdgeS003G017082E2AtanDown ^ 2) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082E2AtanDown ^ 2)) = N3.frac (-47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-47228730708737225025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH6)) = q11EdgeS003G017082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082E2AtanDown ^ 2) 5 0 q11EdgeS003G017082E2AtanH6 q11EdgeS003G017082E2AtanH5 q11EdgeS003G017082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f61b4769c649ca29 : q11EdgeS003G017082E2AtanH4 = N3.frac (830711442408678922585271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E2AtanH4_exact : hsum (-q11EdgeS003G017082E2AtanDown ^ 2) 4 2 = q11EdgeS003G017082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G017082E2AtanDown = N3.frac (6872316255) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6872316255 : Int) * (6872316255 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47228730708737225025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E2AtanDown ^ 2) = (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) := pow_two q11EdgeS003G017082E2AtanDown
  have hBridge8 : (q11EdgeS003G017082E2AtanDown ^ 2) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082E2AtanDown ^ 2)) = N3.frac (-47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082E2AtanH4 = N3.frac (830711442408678922585271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f61b4769c649ca29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-47228730708737225025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-47228730708737225025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH5) = N3.frac (-47228730708737225025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-47228730708737225025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830711442408678922585271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH5)) = N3.frac (830711442408678922585271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830711442408678922585271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830711442408678922585271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH5)) = q11EdgeS003G017082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082E2AtanDown ^ 2) 4 1 q11EdgeS003G017082E2AtanH5 q11EdgeS003G017082E2AtanH4 q11EdgeS003G017082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9990c7b32ff05e22 : q11EdgeS003G017082E2AtanH3 = N3.frac (62768383575832089968468472647640469070580490631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E2AtanH3_exact : hsum (-q11EdgeS003G017082E2AtanDown ^ 2) 3 3 = q11EdgeS003G017082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G017082E2AtanDown = N3.frac (6872316255) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6872316255 : Int) * (6872316255 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47228730708737225025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E2AtanDown ^ 2) = (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) := pow_two q11EdgeS003G017082E2AtanDown
  have hBridge8 : (q11EdgeS003G017082E2AtanDown ^ 2) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082E2AtanDown ^ 2)) = N3.frac (-47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082E2AtanH3 = N3.frac (62768383575832089968468472647640469070580490631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9990c7b32ff05e22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082E2AtanH4 = N3.frac (830711442408678922585271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f61b4769c649ca29
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-47228730708737225025 : Int) * (830711442408678922585271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-4359271890020685442301429733902418608622975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH4) = N3.frac (-4359271890020685442301429733902418608622975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-4359271890020685442301429733902418608622975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62768383575832089968468472647640469070580490631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH4)) = N3.frac (62768383575832089968468472647640469070580490631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62768383575832089968468472647640469070580490631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62768383575832089968468472647640469070580490631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH4)) = q11EdgeS003G017082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082E2AtanDown ^ 2) 3 2 q11EdgeS003G017082E2AtanH4 q11EdgeS003G017082E2AtanH3 q11EdgeS003G017082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c25fe951e9bbc836 : q11EdgeS003G017082E2AtanH2 = N3.frac (4742833134072137105077611420952750511485639834368389623513008295832891) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E2AtanH2_exact : hsum (-q11EdgeS003G017082E2AtanDown ^ 2) 2 4 = q11EdgeS003G017082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G017082E2AtanDown = N3.frac (6872316255) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6872316255 : Int) * (6872316255 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47228730708737225025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E2AtanDown ^ 2) = (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) := pow_two q11EdgeS003G017082E2AtanDown
  have hBridge8 : (q11EdgeS003G017082E2AtanDown ^ 2) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082E2AtanDown ^ 2)) = N3.frac (-47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082E2AtanH2 = N3.frac (4742833134072137105077611420952750511485639834368389623513008295832891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c25fe951e9bbc836
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082E2AtanH3 = N3.frac (62768383575832089968468472647640469070580490631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9990c7b32ff05e22
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-47228730708737225025 : Int) * (62768383575832089968468472647640469070580490631 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-423495869275099756756646872540897414899516799750226632245421605825 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH3) = N3.frac (-423495869275099756756646872540897414899516799750226632245421605825) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-423495869275099756756646872540897414899516799750226632245421605825 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4742833134072137105077611420952750511485639834368389623513008295832891 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH3)) = N3.frac (4742833134072137105077611420952750511485639834368389623513008295832891) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4742833134072137105077611420952750511485639834368389623513008295832891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4742833134072137105077611420952750511485639834368389623513008295832891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH3)) = q11EdgeS003G017082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082E2AtanDown ^ 2) 2 3 q11EdgeS003G017082E2AtanH3 q11EdgeS003G017082E2AtanH2 q11EdgeS003G017082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7bc58cc80f02f823 : q11EdgeS003G017082E2AtanH1 = N3.frac (358383933041538209688411879738729074173615067252145113415714388722988149322905157825199959811) (((33 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E2AtanH1_exact : hsum (-q11EdgeS003G017082E2AtanDown ^ 2) 1 5 = q11EdgeS003G017082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G017082E2AtanDown = N3.frac (6872316255) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6872316255 : Int) * (6872316255 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47228730708737225025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E2AtanDown ^ 2) = (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) := pow_two q11EdgeS003G017082E2AtanDown
  have hBridge8 : (q11EdgeS003G017082E2AtanDown ^ 2) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082E2AtanDown ^ 2)) = N3.frac (-47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082E2AtanH1 = N3.frac (358383933041538209688411879738729074173615067252145113415714388722988149322905157825199959811) (((33 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7bc58cc80f02f823
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082E2AtanH2 = N3.frac (4742833134072137105077611420952750511485639834368389623513008295832891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c25fe951e9bbc836
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-47228730708737225025 : Int) * (4742833134072137105077611420952750511485639834368389623513008295832891 : Int) * (((11 * 2 ^ 304 : Nat) : Int) : Int) = (-44799597777113831611520473773827390481123344353222232082110121127653145147367487692659455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH2) = N3.frac (-44799597777113831611520473773827390481123344353222232082110121127653145147367487692659455) (((11 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 304 : Nat) : Int) + (-44799597777113831611520473773827390481123344353222232082110121127653145147367487692659455 : Int) * 3) * (((33 * 2 ^ 304 : Nat) : Int) : Int) = (358383933041538209688411879738729074173615067252145113415714388722988149322905157825199959811 : Int) * 3 * ((11 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH2)) = N3.frac (358383933041538209688411879738729074173615067252145113415714388722988149322905157825199959811) (((33 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (358383933041538209688411879738729074173615067252145113415714388722988149322905157825199959811 : Int) * ((33 * 2 ^ 304 : Nat) : Int) = (358383933041538209688411879738729074173615067252145113415714388722988149322905157825199959811 : Int) * ((33 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH2)) = q11EdgeS003G017082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082E2AtanDown ^ 2) 1 4 q11EdgeS003G017082E2AtanH2 q11EdgeS003G017082E2AtanH1 q11EdgeS003G017082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e569246003582d56 : q11EdgeS003G017082E2AtanH0 = N3.frac (27083237253933218818079352539652386320481465246716568337108070304657940262174643647050104753457974018533826855512511) (((11 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E2AtanH0_exact : hsum (-q11EdgeS003G017082E2AtanDown ^ 2) 0 6 = q11EdgeS003G017082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G017082E2AtanDown = N3.frac (6872316255) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6872316255 : Int) * (6872316255 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47228730708737225025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E2AtanDown ^ 2) = (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) := pow_two q11EdgeS003G017082E2AtanDown
  have hBridge8 : (q11EdgeS003G017082E2AtanDown ^ 2) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082E2AtanDown ^ 2)) = N3.frac (-47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082E2AtanH0 = N3.frac (27083237253933218818079352539652386320481465246716568337108070304657940262174643647050104753457974018533826855512511) (((11 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e569246003582d56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082E2AtanH1 = N3.frac (358383933041538209688411879738729074173615067252145113415714388722988149322905157825199959811) (((33 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7bc58cc80f02f823
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-47228730708737225025 : Int) * (358383933041538209688411879738729074173615067252145113415714388722988149322905157825199959811 : Int) * (((11 * 2 ^ 380 : Nat) : Int) : Int) = (-5642006087985640362487529196348170510855501728426247106381410760993455729688648297203296775405484520729887823425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((33 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH1) = N3.frac (-5642006087985640362487529196348170510855501728426247106381410760993455729688648297203296775405484520729887823425) (((11 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 380 : Nat) : Int) + (-5642006087985640362487529196348170510855501728426247106381410760993455729688648297203296775405484520729887823425 : Int) * 1) * (((11 * 2 ^ 380 : Nat) : Int) : Int) = (27083237253933218818079352539652386320481465246716568337108070304657940262174643647050104753457974018533826855512511 : Int) * 1 * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH1)) = N3.frac (27083237253933218818079352539652386320481465246716568337108070304657940262174643647050104753457974018533826855512511) (((11 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (27083237253933218818079352539652386320481465246716568337108070304657940262174643647050104753457974018533826855512511 : Int) * ((11 * 2 ^ 380 : Nat) : Int) = (27083237253933218818079352539652386320481465246716568337108070304657940262174643647050104753457974018533826855512511 : Int) * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082E2AtanDown ^ 2)) * q11EdgeS003G017082E2AtanH1)) = q11EdgeS003G017082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082E2AtanDown ^ 2) 0 5 q11EdgeS003G017082E2AtanH1 q11EdgeS003G017082E2AtanH0 q11EdgeS003G017082E2AtanH1_exact hBridge33
theorem q11EdgeS003G017082E2AtanP0_exact : (q11EdgeS003G017082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G017082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_474887ecd91fd75f : q11EdgeS003G017082E2AtanP1 = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E2AtanP1_exact : (q11EdgeS003G017082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G017082E2AtanP1 = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_474887ecd91fd75f
  have hBridge2 : q11EdgeS003G017082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082E2AtanDown = N3.frac (6872316255) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6872316255 : Int) * (6872316255 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47228730708737225025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E2AtanDown ^ 2) = (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) := pow_two q11EdgeS003G017082E2AtanDown
  have hBridge10 : (q11EdgeS003G017082E2AtanDown ^ 2) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (47228730708737225025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47228730708737225025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082E2AtanP0 * (q11EdgeS003G017082E2AtanDown ^ 2)) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47228730708737225025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (47228730708737225025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082E2AtanP0 * (q11EdgeS003G017082E2AtanDown ^ 2)) = q11EdgeS003G017082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E2AtanDown ^ 2) 0 q11EdgeS003G017082E2AtanP0 q11EdgeS003G017082E2AtanP1 q11EdgeS003G017082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6f0d7d9e797b756b : q11EdgeS003G017082E2AtanP2 = N3.frac (2230553004358418585618390636137486250625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E2AtanP2_exact : (q11EdgeS003G017082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G017082E2AtanP2 = N3.frac (2230553004358418585618390636137486250625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6f0d7d9e797b756b
  have hBridge2 : q11EdgeS003G017082E2AtanP1 = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_474887ecd91fd75f
  have hBridge3 : q11EdgeS003G017082E2AtanDown = N3.frac (6872316255) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6872316255 : Int) * (6872316255 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47228730708737225025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E2AtanDown ^ 2) = (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) := pow_two q11EdgeS003G017082E2AtanDown
  have hBridge10 : (q11EdgeS003G017082E2AtanDown ^ 2) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47228730708737225025 : Int) * (47228730708737225025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2230553004358418585618390636137486250625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082E2AtanP1 * (q11EdgeS003G017082E2AtanDown ^ 2)) = N3.frac (2230553004358418585618390636137486250625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2230553004358418585618390636137486250625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2230553004358418585618390636137486250625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082E2AtanP1 * (q11EdgeS003G017082E2AtanDown ^ 2)) = q11EdgeS003G017082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E2AtanDown ^ 2) 1 q11EdgeS003G017082E2AtanP1 q11EdgeS003G017082E2AtanP2 q11EdgeS003G017082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d43980f0f4f52399 : q11EdgeS003G017082E2AtanP3 = N3.frac (105346187174408521187315173257229134072006945897054171890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E2AtanP3_exact : (q11EdgeS003G017082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G017082E2AtanP3 = N3.frac (105346187174408521187315173257229134072006945897054171890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d43980f0f4f52399
  have hBridge2 : q11EdgeS003G017082E2AtanP2 = N3.frac (2230553004358418585618390636137486250625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6f0d7d9e797b756b
  have hBridge3 : q11EdgeS003G017082E2AtanDown = N3.frac (6872316255) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6872316255 : Int) * (6872316255 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47228730708737225025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E2AtanDown ^ 2) = (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) := pow_two q11EdgeS003G017082E2AtanDown
  have hBridge10 : (q11EdgeS003G017082E2AtanDown ^ 2) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2230553004358418585618390636137486250625 : Int) * (47228730708737225025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (105346187174408521187315173257229134072006945897054171890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082E2AtanP2 * (q11EdgeS003G017082E2AtanDown ^ 2)) = N3.frac (105346187174408521187315173257229134072006945897054171890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105346187174408521187315173257229134072006945897054171890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (105346187174408521187315173257229134072006945897054171890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082E2AtanP2 * (q11EdgeS003G017082E2AtanDown ^ 2)) = q11EdgeS003G017082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E2AtanDown ^ 2) 2 q11EdgeS003G017082E2AtanP2 q11EdgeS003G017082E2AtanP3 q11EdgeS003G017082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_48290bfd87e66560 : q11EdgeS003G017082E2AtanP4 = N3.frac (4975366705252367321809528744680569445626283608674460647199400764110920312890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E2AtanP4_exact : (q11EdgeS003G017082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G017082E2AtanP4 = N3.frac (4975366705252367321809528744680569445626283608674460647199400764110920312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_48290bfd87e66560
  have hBridge2 : q11EdgeS003G017082E2AtanP3 = N3.frac (105346187174408521187315173257229134072006945897054171890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d43980f0f4f52399
  have hBridge3 : q11EdgeS003G017082E2AtanDown = N3.frac (6872316255) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6872316255 : Int) * (6872316255 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47228730708737225025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E2AtanDown ^ 2) = (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) := pow_two q11EdgeS003G017082E2AtanDown
  have hBridge10 : (q11EdgeS003G017082E2AtanDown ^ 2) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105346187174408521187315173257229134072006945897054171890625 : Int) * (47228730708737225025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4975366705252367321809528744680569445626283608674460647199400764110920312890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082E2AtanP3 * (q11EdgeS003G017082E2AtanDown ^ 2)) = N3.frac (4975366705252367321809528744680569445626283608674460647199400764110920312890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4975366705252367321809528744680569445626283608674460647199400764110920312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4975366705252367321809528744680569445626283608674460647199400764110920312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082E2AtanP3 * (q11EdgeS003G017082E2AtanDown ^ 2)) = q11EdgeS003G017082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E2AtanDown ^ 2) 3 q11EdgeS003G017082E2AtanP3 q11EdgeS003G017082E2AtanP4 q11EdgeS003G017082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1505f36534005636 : q11EdgeS003G017082E2AtanP5 = N3.frac (234980254299581230264905252481034114701611948387486627817786012534657180907865121513256298837890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E2AtanP5_exact : (q11EdgeS003G017082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G017082E2AtanP5 = N3.frac (234980254299581230264905252481034114701611948387486627817786012534657180907865121513256298837890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1505f36534005636
  have hBridge2 : q11EdgeS003G017082E2AtanP4 = N3.frac (4975366705252367321809528744680569445626283608674460647199400764110920312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_48290bfd87e66560
  have hBridge3 : q11EdgeS003G017082E2AtanDown = N3.frac (6872316255) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6872316255 : Int) * (6872316255 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47228730708737225025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E2AtanDown ^ 2) = (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) := pow_two q11EdgeS003G017082E2AtanDown
  have hBridge10 : (q11EdgeS003G017082E2AtanDown ^ 2) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4975366705252367321809528744680569445626283608674460647199400764110920312890625 : Int) * (47228730708737225025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (234980254299581230264905252481034114701611948387486627817786012534657180907865121513256298837890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082E2AtanP4 * (q11EdgeS003G017082E2AtanDown ^ 2)) = N3.frac (234980254299581230264905252481034114701611948387486627817786012534657180907865121513256298837890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234980254299581230264905252481034114701611948387486627817786012534657180907865121513256298837890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (234980254299581230264905252481034114701611948387486627817786012534657180907865121513256298837890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082E2AtanP4 * (q11EdgeS003G017082E2AtanDown ^ 2)) = q11EdgeS003G017082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E2AtanDown ^ 2) 4 q11EdgeS003G017082E2AtanP4 q11EdgeS003G017082E2AtanP5 q11EdgeS003G017082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_62adb2fa5cbaf8cc : q11EdgeS003G017082E2AtanP6 = N3.frac (11097819152185514405203064802533084611986576171144549518347500817648569502731513736696509576903748087624983886962890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E2AtanP6_exact : (q11EdgeS003G017082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G017082E2AtanP6 = N3.frac (11097819152185514405203064802533084611986576171144549518347500817648569502731513736696509576903748087624983886962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_62adb2fa5cbaf8cc
  have hBridge2 : q11EdgeS003G017082E2AtanP5 = N3.frac (234980254299581230264905252481034114701611948387486627817786012534657180907865121513256298837890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1505f36534005636
  have hBridge3 : q11EdgeS003G017082E2AtanDown = N3.frac (6872316255) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6872316255 : Int) * (6872316255 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47228730708737225025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E2AtanDown ^ 2) = (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanDown) := pow_two q11EdgeS003G017082E2AtanDown
  have hBridge10 : (q11EdgeS003G017082E2AtanDown ^ 2) = N3.frac (47228730708737225025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234980254299581230264905252481034114701611948387486627817786012534657180907865121513256298837890625 : Int) * (47228730708737225025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (11097819152185514405203064802533084611986576171144549518347500817648569502731513736696509576903748087624983886962890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082E2AtanP5 * (q11EdgeS003G017082E2AtanDown ^ 2)) = N3.frac (11097819152185514405203064802533084611986576171144549518347500817648569502731513736696509576903748087624983886962890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11097819152185514405203064802533084611986576171144549518347500817648569502731513736696509576903748087624983886962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (11097819152185514405203064802533084611986576171144549518347500817648569502731513736696509576903748087624983886962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082E2AtanP5 * (q11EdgeS003G017082E2AtanDown ^ 2)) = q11EdgeS003G017082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E2AtanDown ^ 2) 5 q11EdgeS003G017082E2AtanP5 q11EdgeS003G017082E2AtanP6 q11EdgeS003G017082E2AtanP5_exact hBridge19
def q11EdgeS003G017082E2AtanSeries : QI := ⟨((182821275238864119328388653042224798028080339593292486785621972682531770323617890998335272371452800387998490533146829753404526245268169403473499659115 : Rat) / (143 * 2 ^ 494)), ((182821275245516147334819937209533735765164458025698875134825713306008520317930124676519635377298719956706869366035541963311301810146617505706022397077 : Rat) / (143 * 2 ^ 494))⟩
def q11EdgeS003G017082E2AtanShifted : QI := ⟨((2331436582428425890409032766529331658746054490839554070931832467523375686718250990062090440835198776544879095823327004989208362333394689011262766877168275436037437287 : Rat) / (68187713623046875 * 2 ^ 494)), ((2331436582431597824543394637441324151292085889212802912792097150386184020536359530992253901546290587857209191803699149836620847455944683067913759530803640290422589593 : Rat) / (68187713623046875 * 2 ^ 494))⟩
def q11EdgeS003G017082E2AtanPositive : QI := ⟨((3146838849677406370697589398389655739221294671854178091998505622254765456313271571463876291722178660520565446511781015798742890158373831418974284874419941269529917287 : Rat) / (68187713623046875 * 2 ^ 494)), ((3146838849680578304849389161594428969622309211003224698769787865055116402419382434473197102380584006351536314864734385328805971028984807783205318954701330530118174873 : Rat) / (68187713623046875 * 2 ^ 494))⟩
def q11EdgeS003G017082E2AtanValue : QI := ⟨((496044167475 : Rat) / 549755813888), ((124011041869 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_e5d37027125a799e : q11EdgeS003G017082E2AtanSeries.lo = N3.frac (182821275238864119328388653042224798028080339593292486785621972682531770323617890998335272371452800387998490533146829753404526245268169403473499659115) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_338f1266ae411a09 : q11EdgeS003G017082E2AtanSeries.hi = N3.frac (182821275245516147334819937209533735765164458025698875134825713306008520317930124676519635377298719956706869366035541963311301810146617505706022397077) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E2AtanSeries_exact : atser q11EdgeS003G017082E2AtanRatio = q11EdgeS003G017082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082E2AtanRatio q11EdgeS003G017082E2AtanDown q11EdgeS003G017082E2AtanUp q11EdgeS003G017082E2AtanH0 q11EdgeS003G017082E2AtanP6 q11EdgeS003G017082E2AtanSeries
    q11EdgeS003G017082E2AtanDown_exact q11EdgeS003G017082E2AtanUp_exact q11EdgeS003G017082E2AtanH0_exact q11EdgeS003G017082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082E2AtanDown = N3.frac (6872316255) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G017082E2AtanUp = N3.frac (27489265021) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082E2AtanH0 = N3.frac (27083237253933218818079352539652386320481465246716568337108070304657940262174643647050104753457974018533826855512511) (((11 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e569246003582d56
  have hBridge7 : q11EdgeS003G017082E2AtanP6 = N3.frac (11097819152185514405203064802533084611986576171144549518347500817648569502731513736696509576903748087624983886962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_62adb2fa5cbaf8cc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (6872316255 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6872316255 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G017082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (6872316255 : Int) * (27083237253933218818079352539652386320481465246716568337108070304657940262174643647050104753457974018533826855512511 : Int) * (((11 * 2 ^ 418 : Nat) : Int) : Int) = (186124571618226822367958622338128626559784413041227857960926111246383565078561765184454917696642002306937689566494165701166305 : Int) * 274877906944 * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanH0) = N3.frac (186124571618226822367958622338128626559784413041227857960926111246383565078561765184454917696642002306937689566494165701166305) (((11 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6872316255 : Int) * (11097819152185514405203064802533084611986576171144549518347500817648569502731513736696509576903748087624983886962890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (76267722954614829422413678818266482554245715262752349609591950607752055071119048753455212767118800553010341110488155823974609375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanP6) = N3.frac (76267722954614829422413678818266482554245715262752349609591950607752055071119048753455212767118800553010341110488155823974609375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (76267722954614829422413678818266482554245715262752349609591950607752055071119048753455212767118800553010341110488155823974609375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (76267722954614829422413678818266482554245715262752349609591950607752055071119048753455212767118800553010341110488155823974609375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanP6) / (13 : Rat)) = N3.frac (76267722954614829422413678818266482554245715262752349609591950607752055071119048753455212767118800553010341110488155823974609375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((186124571618226822367958622338128626559784413041227857960926111246383565078561765184454917696642002306937689566494165701166305 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (76267722954614829422413678818266482554245715262752349609591950607752055071119048753455212767118800553010341110488155823974609375 : Int) * ((11 * 2 ^ 418 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (182821275238864119328388653042224798028080339593292486785621972682531770323617890998335272371452800387998490533146829753404526245268169403473499659115 : Int) * ((11 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanH0) - ((q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanP6) / (13 : Rat))) = N3.frac (182821275238864119328388653042224798028080339593292486785621972682531770323617890998335272371452800387998490533146829753404526245268169403473499659115) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((186124571618226822367958622338128626559784413041227857960926111246383565078561765184454917696642002306937689566494165701166305 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (76267722954614829422413678818266482554245715262752349609591950607752055071119048753455212767118800553010341110488155823974609375 : Int) * ((11 * 2 ^ 418 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (182821275238864119330066542947226324275373440527294349401815378418312322015028913911705817583017419460574505214023443365570753749698908831600941065365 : Int) * ((11 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanH0) + ((q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanP6) / (13 : Rat))) = N3.frac (182821275238864119330066542947226324275373440527294349401815378418312322015028913911705817583017419460574505214023443365570753749698908831600941065365) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27489265021 : Int) * 274877906944 - (6872316255 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G017082E2AtanUp - q11EdgeS003G017082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((182821275238864119330066542947226324275373440527294349401815378418312322015028913911705817583017419460574505214023443365570753749698908831600941065365 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 494 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (182821275245516147334819937209533735765164458025698875134825713306008520317930124676519635377298719956706869366035541963311301810146617505706022397077 : Int) * ((143 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanH0) + ((q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G017082E2AtanUp - q11EdgeS003G017082E2AtanDown)) = N3.frac (182821275245516147334819937209533735765164458025698875134825713306008520317930124676519635377298719956706869366035541963311301810146617505706022397077) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G017082E2AtanSeries.lo = N3.frac (182821275238864119328388653042224798028080339593292486785621972682531770323617890998335272371452800387998490533146829753404526245268169403473499659115) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5d37027125a799e
  have hBridge52 : q11EdgeS003G017082E2AtanSeries.hi = N3.frac (182821275245516147334819937209533735765164458025698875134825713306008520317930124676519635377298719956706869366035541963311301810146617505706022397077) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_338f1266ae411a09
  have hInt53 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (182821275238864119328388653042224798028080339593292486785621972682531770323617890998335272371452800387998490533146829753404526245268169403473499659115 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (182821275238864119328388653042224798028080339593292486785621972682531770323617890998335272371452800387998490533146829753404526245268169403473499659115 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanH0) - ((q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanP6) / (13 : Rat))) = q11EdgeS003G017082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (182821275245516147334819937209533735765164458025698875134825713306008520317930124676519635377298719956706869366035541963311301810146617505706022397077 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (182821275245516147334819937209533735765164458025698875134825713306008520317930124676519635377298719956706869366035541963311301810146617505706022397077 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanH0) + ((q11EdgeS003G017082E2AtanDown * q11EdgeS003G017082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G017082E2AtanUp - q11EdgeS003G017082E2AtanDown)) = q11EdgeS003G017082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fbc7553da705c478 : q11EdgeS003G017082E2AtanShifted.lo = N3.frac (2331436582428425890409032766529331658746054490839554070931832467523375686718250990062090440835198776544879095823327004989208362333394689011262766877168275436037437287) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f1d9c0aacd4d87e : q11EdgeS003G017082E2AtanShifted.hi = N3.frac (2331436582431597824543394637441324151292085889212802912792097150386184020536359530992253901546290587857209191803699149836620847455944683067913759530803640290422589593) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E2AtanShifted_exact : atanS q11EdgeS003G017082E2AtanReduced = q11EdgeS003G017082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082E2AtanReduced q11EdgeS003G017082E2AtanRatio q11EdgeS003G017082E2AtanIndex q11EdgeS003G017082E2AtanSeries q11EdgeS003G017082E2AtanShifted
    q11EdgeS003G017082E2AtanIndex_exact q11EdgeS003G017082E2AtanRatio_exact q11EdgeS003G017082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G017082E2AtanSeries.lo = N3.frac (182821275238864119328388653042224798028080339593292486785621972682531770323617890998335272371452800387998490533146829753404526245268169403473499659115) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5d37027125a799e
  have hBridge9 : q11EdgeS003G017082E2AtanSeries.hi = N3.frac (182821275245516147334819937209533735765164458025698875134825713306008520317930124676519635377298719956706869366035541963311301810146617505706022397077) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_338f1266ae411a09
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt12 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((643501108793284386802 : Int) * ((143 * 2 ^ 494 : Nat) : Int) + (182821275238864119328388653042224798028080339593292486785621972682531770323617890998335272371452800387998490533146829753404526245268169403473499659115 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (2331436582428425890409032766529331658746054490839554070931832467523375686718250990062090440835198776544879095823327004989208362333394689011262766877168275436037437287 : Int) * 1000000000000000000000 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G017082E2AtanSeries.lo) = N3.frac (2331436582428425890409032766529331658746054490839554070931832467523375686718250990062090440835198776544879095823327004989208362333394689011262766877168275436037437287) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt17 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((643501108793284386803 : Int) * ((143 * 2 ^ 494 : Nat) : Int) + (182821275245516147334819937209533735765164458025698875134825713306008520317930124676519635377298719956706869366035541963311301810146617505706022397077 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (2331436582431597824543394637441324151292085889212802912792097150386184020536359530992253901546290587857209191803699149836620847455944683067913759530803640290422589593 : Int) * 1000000000000000000000 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G017082E2AtanSeries.hi) = N3.frac (2331436582431597824543394637441324151292085889212802912792097150386184020536359530992253901546290587857209191803699149836620847455944683067913759530803640290422589593) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G017082E2AtanShifted.lo = N3.frac (2331436582428425890409032766529331658746054490839554070931832467523375686718250990062090440835198776544879095823327004989208362333394689011262766877168275436037437287) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fbc7553da705c478
  have hBridge21 : q11EdgeS003G017082E2AtanShifted.hi = N3.frac (2331436582431597824543394637441324151292085889212802912792097150386184020536359530992253901546290587857209191803699149836620847455944683067913759530803640290422589593) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f1d9c0aacd4d87e
  have hInt22 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (2331436582428425890409032766529331658746054490839554070931832467523375686718250990062090440835198776544879095823327004989208362333394689011262766877168275436037437287 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (2331436582428425890409032766529331658746054490839554070931832467523375686718250990062090440835198776544879095823327004989208362333394689011262766877168275436037437287 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G017082E2AtanSeries.lo) = q11EdgeS003G017082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (2331436582431597824543394637441324151292085889212802912792097150386184020536359530992253901546290587857209191803699149836620847455944683067913759530803640290422589593 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (2331436582431597824543394637441324151292085889212802912792097150386184020536359530992253901546290587857209191803699149836620847455944683067913759530803640290422589593 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G017082E2AtanSeries.hi) = q11EdgeS003G017082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G017082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_33d6d3e01dd8de00 : q11EdgeS003G017082E2AtanPositive.lo = N3.frac (3146838849677406370697589398389655739221294671854178091998505622254765456313271571463876291722178660520565446511781015798742890158373831418974284874419941269529917287) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d4e40e3118bf7d5 : q11EdgeS003G017082E2AtanPositive.hi = N3.frac (3146838849680578304849389161594428969622309211003224698769787865055116402419382434473197102380584006351536314864734385328805971028984807783205318954701330530118174873) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E2AtanPositive_exact : atanP q11EdgeS003G017082E2AtanMagnitude = q11EdgeS003G017082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082E2AtanMagnitude q11EdgeS003G017082E2AtanReduced q11EdgeS003G017082E2AtanShifted q11EdgeS003G017082E2AtanPositive
    q11EdgeS003G017082E2AtanReduced_exact q11EdgeS003G017082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082E2AtanMagnitude = N3.frac (1855820189931984946609) (1465747372950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt7 : (1 : Int) * 1465747372950000000000 < (1855820189931984946609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390072816981984946608 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082E2AtanShifted.lo = N3.frac (2331436582428425890409032766529331658746054490839554070931832467523375686718250990062090440835198776544879095823327004989208362333394689011262766877168275436037437287) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fbc7553da705c478
  have hBridge24 : q11EdgeS003G017082E2AtanShifted.hi = N3.frac (2331436582431597824543394637441324151292085889212802912792097150386184020536359530992253901546290587857209191803699149836620847455944683067913759530803640290422589593) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f1d9c0aacd4d87e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) - (2331436582431597824543394637441324151292085889212802912792097150386184020536359530992253901546290587857209191803699149836620847455944683067913759530803640290422589593 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (3146838849677406370697589398389655739221294671854178091998505622254765456313271571463876291722178660520565446511781015798742890158373831418974284874419941269529917287 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082E2AtanShifted.hi) = N3.frac (3146838849677406370697589398389655739221294671854178091998505622254765456313271571463876291722178660520565446511781015798742890158373831418974284874419941269529917287) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) - (2331436582428425890409032766529331658746054490839554070931832467523375686718250990062090440835198776544879095823327004989208362333394689011262766877168275436037437287 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (3146838849680578304849389161594428969622309211003224698769787865055116402419382434473197102380584006351536314864734385328805971028984807783205318954701330530118174873 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082E2AtanShifted.lo) = N3.frac (3146838849680578304849389161594428969622309211003224698769787865055116402419382434473197102380584006351536314864734385328805971028984807783205318954701330530118174873) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082E2AtanPositive.lo = N3.frac (3146838849677406370697589398389655739221294671854178091998505622254765456313271571463876291722178660520565446511781015798742890158373831418974284874419941269529917287) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33d6d3e01dd8de00
  have hBridge46 : q11EdgeS003G017082E2AtanPositive.hi = N3.frac (3146838849680578304849389161594428969622309211003224698769787865055116402419382434473197102380584006351536314864734385328805971028984807783205318954701330530118174873) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4d4e40e3118bf7d5
  have hInt47 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (3146838849677406370697589398389655739221294671854178091998505622254765456313271571463876291722178660520565446511781015798742890158373831418974284874419941269529917287 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (3146838849677406370697589398389655739221294671854178091998505622254765456313271571463876291722178660520565446511781015798742890158373831418974284874419941269529917287 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082E2AtanShifted.hi) = q11EdgeS003G017082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (3146838849680578304849389161594428969622309211003224698769787865055116402419382434473197102380584006351536314864734385328805971028984807783205318954701330530118174873 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (3146838849680578304849389161594428969622309211003224698769787865055116402419382434473197102380584006351536314864734385328805971028984807783205318954701330530118174873 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082E2AtanShifted.lo) = q11EdgeS003G017082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082E2AtanValue_exact : atanI q11EdgeS003G017082E2AtanArgument = q11EdgeS003G017082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082E2AtanArgument q11EdgeS003G017082E2AtanMagnitude q11EdgeS003G017082E2AtanPositive q11EdgeS003G017082E2AtanValue
    q11EdgeS003G017082E2AtanMagnitude_exact q11EdgeS003G017082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082E2AtanArgument = N3.frac (1855820189931984946609) (1465747372950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt7 : (0 : Int) * 1465747372950000000000 ≤ (1855820189931984946609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1855820189931984946609 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082E2AtanPositive.lo = N3.frac (3146838849677406370697589398389655739221294671854178091998505622254765456313271571463876291722178660520565446511781015798742890158373831418974284874419941269529917287) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33d6d3e01dd8de00
  have hBridge10 : q11EdgeS003G017082E2AtanPositive.hi = N3.frac (3146838849680578304849389161594428969622309211003224698769787865055116402419382434473197102380584006351536314864734385328805971028984807783205318954701330530118174873) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4d4e40e3118bf7d5
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (992088334950 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) ≤ (3146838849677406370697589398389655739221294671854178091998505622254765456313271571463876291722178660520565446511781015798742890158373831418974284874419941269529917287 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1104426339007249546159765250877081602847882144348083035857456587149704092657412634933647581523883954234680124032155409884998583177994063608298169055159306560011763712 rfl
  have hInt13 : (3146838849677406370697589398389655739221294671854178091998505622254765456313271571463876291722178660520565446511781015798742890158373831418974284874419941269529917287 : Int) * 1099511627776 < ((992088334950 : Int)+1) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2383152119548898024836862904282471379355629843160439421743007828681765896805294268794506892992360982295439025580041051631009702151210817632322886944840693439988236287 rfl
  have hBridge14 : (rdn q11EdgeS003G017082E2AtanPositive.lo) = N3.frac (992088334950) 1099511627776 := root129_rdn_cert (992088334950 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((992088334952 : Int)-1) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) < (3146838849680578304849389161594428969622309211003224698769787865055116402419382434473197102380584006351536314864734385328805971028984807783205318954701330530118174873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1104426362894745496454702066886913802255082646421483090394917508509837911289176118420645198038633834896524403443657164375992159737115726513598483083239448254452072447 rfl
  have hInt17 : (3146838849680578304849389161594428969622309211003224698769787865055116402419382434473197102380584006351536314864734385328805971028984807783205318954701330530118174873 : Int) * 1099511627776 ≤ (992088334952 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2383152095661402074541926088272639179948429341087039367205546907321632078173530785307509276477611101633594746168539297140016125592089154727022572916760551745547927552 rfl
  have hBridge18 : (rup q11EdgeS003G017082E2AtanPositive.hi) = N3.frac (992088334952) 1099511627776 := root129_rup_cert (992088334952 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082E2AtanValue.lo = N3.frac (496044167475) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G017082E2AtanValue.hi = N3.frac (124011041869) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992088334950 : Int) * 549755813888 = (496044167475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082E2AtanPositive.lo) = q11EdgeS003G017082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (992088334952 : Int) * 137438953472 = (124011041869 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082E2AtanPositive.hi) = q11EdgeS003G017082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082E2 : EV := ⟨⟨((-422532789711 : Rat) / 1099511627776), ((-422532789709 : Rat) / 1099511627776)⟩, ⟨((-105138134979 : Rat) / 137438953472), ((-841105079831 : Rat) / 1099511627776)⟩, ⟨((496044167475 : Rat) / 549755813888), ((124011041869 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G017082E2AtU_exact : edge q11EdgeS003G017082E2U q11EdgeS003G017082Y = q11EdgeS003G017082E2 := by
  refine q11Edge082_exact q11EdgeS003G017082E2U q11EdgeS003G017082Y q11EdgeS003G017082E2LogArgument q11EdgeS003G017082E2AtanArgument q11EdgeS003G017082E2LogValue q11EdgeS003G017082E2AtanValue q11EdgeS003G017082E2
    q11EdgeS003G017082E2LogArgument_exact q11EdgeS003G017082E2AtanArgument_exact q11EdgeS003G017082E2LogValue_exact q11EdgeS003G017082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082E2U = N3.frac (1855820189931984946609) (5081936475708313205000) := rfl
  have hBridge5 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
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
  have hInt17 : 0 < (5081936475708313205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5081936475708313204999 rfl
  have hInt18 : (0 : Int) * 5081936475708313205000 ≤ (1855820189931984946609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1855820189931984946609 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082E2LogValue.lo = N3.frac (-105138134979) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G017082E2LogValue.hi = N3.frac (-841105079831) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-105138134979 : Int) * (137438953472 : Int) = (-105138134979 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E2LogValue.lo) = N3.frac (-105138134979) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-841105079831 : Int) * (1099511627776 : Int) = (-841105079831 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E2LogValue.hi) = N3.frac (-841105079831) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082E2AtanValue.lo = N3.frac (496044167475) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G017082E2AtanValue.hi = N3.frac (124011041869) (137438953472) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-105138134979 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-242577088451 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E2LogValue.lo) - (1 : Rat)) = N3.frac (-242577088451) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (698456030832534516825598197760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1855820189931984946609 : Int) * (-242577088451 : Int) * (698456030832534516825598197760000 : Int) = (-450179458362282732067571905512659 : Int) * 5081936475708313205000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E2LogValue.lo) - (1 : Rat))) = N3.frac (-450179458362282732067571905512659) (698456030832534516825598197760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (496044167475 : Int) * (4365350192703340730159988736 : Int) = (1136055367724454820001953125 : Int) * 1016387295141662641 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082E2AtanValue.lo) = N3.frac (1136055367724454820001953125) (4365350192703340730159988736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (698456030832534516825598197760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (698456030832534516825598197760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-450179458362282732067571905512659 : Int) * 4365350192703340730159988736 + (1136055367724454820001953125 : Int) * 698456030832534516825598197760000) * (698456030832534516825598197760000 : Int) = (-268410599526369960867259405512659 : Int) * 698456030832534516825598197760000 * 4365350192703340730159988736 := rfl
  have hBridge57 : ((q11EdgeS003G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082E2AtanValue.lo)) = N3.frac (-268410599526369960867259405512659) (698456030832534516825598197760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-841105079831 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1940616707607 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1940616707607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1855820189931984946609 : Int) * (-1940616707607 : Int) * (5587648246660276134604785582080000 : Int) = (-3601435666896406036350643259154663 : Int) * 5081936475708313205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E2LogValue.hi) - (1 : Rat))) = N3.frac (-3601435666896406036350643259154663) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1091337548175835182539997184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (124011041869 : Int) * (1091337548175835182539997184 : Int) = (284013841931686262568046875 : Int) * 1016387295141662641 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082E2AtanValue.hi) = N3.frac (284013841931686262568046875) (1091337548175835182539997184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1091337548175835182539997184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3601435666896406036350643259154663 : Int) * 1091337548175835182539997184 + (284013841931686262568046875 : Int) * 5587648246660276134604785582080000) * (5587648246660276134604785582080000 : Int) = (-2147284796206172372002243259154663 : Int) * 5587648246660276134604785582080000 * 1091337548175835182539997184 := rfl
  have hBridge77 : ((q11EdgeS003G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082E2AtanValue.hi)) = N3.frac (-2147284796206172372002243259154663) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (698456030832534516825598197760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-422532789711 : Int) * 698456030832534516825598197760000 ≤ (-268410599526369960867259405512659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 571948945469664936636906383343616 rfl
  have hInt80 : (-268410599526369960867259405512659 : Int) * 1099511627776 < ((-422532789711 : Int)+1) * 698456030832534516825598197760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126507085362869580188691814416383 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082E2AtanValue.lo))) = N3.frac (-422532789711) 1099511627776 := root129_rdn_cert (-422532789711 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5587648246660276134604785582080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-422532789709 : Int)-1) * 5587648246660276134604785582080000 < (-2147284796206172372002243259154663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4251651754870026115981655526080511 rfl
  have hInt84 : (-2147284796206172372002243259154663 : Int) * 1099511627776 ≤ (-422532789709 : Int) * 5587648246660276134604785582080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1335996491790250018623130055999488 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082E2AtanValue.hi))) = N3.frac (-422532789709) 1099511627776 := root129_rup_cert (-422532789709 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082E2.g.lo = N3.frac (-422532789711) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-422532789711 : Int) * 1099511627776 = (-422532789711 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082E2AtanValue.lo))) = q11EdgeS003G017082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082E2.g.hi = N3.frac (-422532789709) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-422532789709 : Int) * 1099511627776 = (-422532789709 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082E2AtanValue.hi))) = q11EdgeS003G017082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082E2.l.lo = N3.frac (-105138134979) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-105138134979 : Int) * 137438953472 = (-105138134979 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E2LogValue.lo) = q11EdgeS003G017082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082E2.l.hi = N3.frac (-841105079831) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-841105079831 : Int) * 1099511627776 = (-841105079831 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E2LogValue.hi) = q11EdgeS003G017082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082E2.a.lo = N3.frac (496044167475) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (496044167475 : Int) * 549755813888 = (496044167475 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G017082E2AtanValue.lo = q11EdgeS003G017082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082E2.a.hi = N3.frac (124011041869) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (124011041869 : Int) * 137438953472 = (124011041869 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G017082E2AtanValue.hi = q11EdgeS003G017082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082E2_exact : edge (q11EdgeS003G017082X - 2) q11EdgeS003G017082Y = q11EdgeS003G017082E2 := by
  rw [q11EdgeS003G017082E2U_exact]
  exact q11EdgeS003G017082E2AtU_exact

end Li2Lean.P0.Q11Data
end
