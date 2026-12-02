/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G027.Coordinates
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
def q11EdgeS004G027082P05U : Rat := ((3273175605277227036613 : Rat) / 3041674204762751622500)
def q11EdgeS004G027082P05LogArgument : Rat := ((17815162785972806030533706681559225642511769 : Rat) / 9251781967919117485016582017626382506250000)
def q11EdgeS004G027082P05AtanArgument : Rat := ((3273175605277227036613 : Rat) / 2664861017575000000000)
theorem q11EdgeS004G027082P05U_exact : q11EdgeS004G027082X - pinnedEdge 5 = q11EdgeS004G027082P05U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11869281068889269412601 : Int) * 32 - (28 : Int) * 6083348409525503245000) * (3041674204762751622500 : Int) = (3273175605277227036613 : Int) * 6083348409525503245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G027082X - pinnedEdge 5) = N3.frac (3273175605277227036613) (3041674204762751622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G027082P05U = N3.frac (3273175605277227036613) (3041674204762751622500) := rfl
  have hInt9 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3273175605277227036613 : Int) * 3041674204762751622500 = (3273175605277227036613 : Int) * 3041674204762751622500 := rfl
  have hBridge12 : (q11EdgeS004G027082X - pinnedEdge 5) = q11EdgeS004G027082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G027082P05LogArgument_exact : q11EdgeS004G027082P05U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082P05LogArgument := by
  have hBridge1 : q11EdgeS004G027082P05U = N3.frac (3273175605277227036613) (3041674204762751622500) := rfl
  have hInt2 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3273175605277227036613 : Int) * (3273175605277227036613 : Int) * (9251781967919117485016582017626382506250000 : Int) = (10713678542981941571653081681559225642511769 : Int) * 3041674204762751622500 * 3041674204762751622500 := rfl
  have hBridge6 : (q11EdgeS004G027082P05U * q11EdgeS004G027082P05U) = N3.frac (10713678542981941571653081681559225642511769) (9251781967919117485016582017626382506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P05U ^ 2) = (q11EdgeS004G027082P05U * q11EdgeS004G027082P05U) := pow_two q11EdgeS004G027082P05U
  have hBridge8 : (q11EdgeS004G027082P05U ^ 2) = N3.frac (10713678542981941571653081681559225642511769) (9251781967919117485016582017626382506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt10 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1065944407030000000 : Int) * (1065944407030000000 : Int) * (1480285114867058797602653122820221201 : Int) = (1136237478878538313420900000000000000 : Int) * 1216669681905100649 * 1216669681905100649 := rfl
  have hBridge14 : (q11EdgeS004G027082Y * q11EdgeS004G027082Y) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G027082Y ^ 2) = (q11EdgeS004G027082Y * q11EdgeS004G027082Y) := pow_two q11EdgeS004G027082Y
  have hBridge16 : (q11EdgeS004G027082Y ^ 2) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := hBridge15.trans hBridge14
  have hInt17 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((10713678542981941571653081681559225642511769 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 9251781967919117485016582017626382506250000) * (9251781967919117485016582017626382506250000 : Int) = (17815162785972806030533706681559225642511769 : Int) * 9251781967919117485016582017626382506250000 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082P05U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (17815162785972806030533706681559225642511769) (9251781967919117485016582017626382506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082P05LogArgument = N3.frac (17815162785972806030533706681559225642511769) (9251781967919117485016582017626382506250000) := rfl
  have hInt23 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17815162785972806030533706681559225642511769 : Int) * 9251781967919117485016582017626382506250000 = (17815162785972806030533706681559225642511769 : Int) * 9251781967919117485016582017626382506250000 := rfl
  have hBridge26 : ((q11EdgeS004G027082P05U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082P05AtanArgument_exact : q11EdgeS004G027082P05U / q11EdgeS004G027082Y = q11EdgeS004G027082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G027082P05U = N3.frac (3273175605277227036613) (3041674204762751622500) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3273175605277227036613 : Int) * 1216669681905100649 * (2664861017575000000000 : Int) = (3273175605277227036613 : Int) * 3041674204762751622500 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082P05U / q11EdgeS004G027082Y) = N3.frac (3273175605277227036613) (2664861017575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082P05AtanArgument = N3.frac (3273175605277227036613) (2664861017575000000000) := rfl
  have hInt10 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3273175605277227036613 : Int) * 2664861017575000000000 = (3273175605277227036613 : Int) * 2664861017575000000000 := rfl
  have hBridge13 : (q11EdgeS004G027082P05U / q11EdgeS004G027082Y) = q11EdgeS004G027082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082P05LogK : Int := 1
def q11EdgeS004G027082P05LogDown : Rat := ((264651430149 : Rat) / 274877906944)
def q11EdgeS004G027082P05LogUp : Rat := ((1058605720597 : Rat) / 1099511627776)
def q11EdgeS004G027082P05LogY : Rat := ((-10226476795 : Rat) / 539529337093)
theorem q11EdgeS004G027082P05LogK_exact : logRed q11EdgeS004G027082P05LogArgument = q11EdgeS004G027082P05LogK := by
  have hBridge1 : q11EdgeS004G027082P05LogArgument = N3.frac (17815162785972806030533706681559225642511769) (9251781967919117485016582017626382506250000) := rfl
  have hInt2 : (9251781967919117485016582017626382506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1837993329338156915283676702968809713362329 : Int) * 17815162785972806030533706681559225642511769 + (-3539226332314455411230911381610952624428871 : Int) * 9251781967919117485016582017626382506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082P05LogArgument.num = (17815162785972806030533706681559225642511769 : Int) ∧ q11EdgeS004G027082P05LogArgument.den = (9251781967919117485016582017626382506250000 : Nat) := N3.canonical hInt2 (1837993329338156915283676702968809713362329) (-3539226332314455411230911381610952624428871) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 17815162785972806030533706681559225642511769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (17815162785972806030533706681559225642511769 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 17815162785972806030533706681559225642511769 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 9251781967919117485016582017626382506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (9251781967919117485016582017626382506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 9251781967919117485016582017626382506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18503563935838234970033164035252765012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17815162785972806030533706681559225642511769 : Int) * 1 * (18503563935838234970033164035252765012500000 : Int) = (17815162785972806030533706681559225642511769 : Int) * 9251781967919117485016582017626382506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082P05LogArgument / pow2z (1 : Int)) = N3.frac (17815162785972806030533706681559225642511769) (18503563935838234970033164035252765012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (18503563935838234970033164035252765012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18503563935838234970033164035252765012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (17815162785972806030533706681559225642511769 : Int) * 3 ≤ (4 : Int) * 18503563935838234970033164035252765012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20568767385434521788531536096333383122464693 rfl
  have hBridge42 : (q11EdgeS004G027082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (18503563935838234970033164035252765012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18503563935838234970033164035252765012499999 rfl
  have hInt45 : (2 : Int) * 18503563935838234970033164035252765012500000 ≤ (17815162785972806030533706681559225642511769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16438360486241948151534791974172146902535307 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G027082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G027082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 17815162785972806030533706681559225642511769 : Int) - (Nat.log2 9251781967919117485016582017626382506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G027082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G027082P05LogDown_exact : rdn (q11EdgeS004G027082P05LogArgument / pow2z q11EdgeS004G027082P05LogK) = q11EdgeS004G027082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G027082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P05LogArgument = N3.frac (17815162785972806030533706681559225642511769) (9251781967919117485016582017626382506250000) := rfl
  have hInt10 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18503563935838234970033164035252765012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17815162785972806030533706681559225642511769 : Int) * 1 * (18503563935838234970033164035252765012500000 : Int) = (17815162785972806030533706681559225642511769 : Int) * 9251781967919117485016582017626382506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P05LogArgument / pow2z q11EdgeS004G027082P05LogK) = N3.frac (17815162785972806030533706681559225642511769) (18503563935838234970033164035252765012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (18503563935838234970033164035252765012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1058605720596 : Int) * 18503563935838234970033164035252765012500000 ≤ (17815162785972806030533706681559225642511769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7186418561700911919487014889175150977295744 rfl
  have hInt18 : (17815162785972806030533706681559225642511769 : Int) * 1099511627776 < ((1058605720596 : Int)+1) * 18503563935838234970033164035252765012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11317145374137323050546149146077614035204255 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082P05LogArgument / pow2z q11EdgeS004G027082P05LogK)) = N3.frac (1058605720596) 1099511627776 := root129_rdn_cert (1058605720596 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P05LogDown = N3.frac (264651430149) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1058605720596 : Int) * 274877906944 = (264651430149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082P05LogArgument / pow2z q11EdgeS004G027082P05LogK)) = q11EdgeS004G027082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P05LogUp_exact : rup (q11EdgeS004G027082P05LogArgument / pow2z q11EdgeS004G027082P05LogK) = q11EdgeS004G027082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G027082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P05LogArgument = N3.frac (17815162785972806030533706681559225642511769) (9251781967919117485016582017626382506250000) := rfl
  have hInt10 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18503563935838234970033164035252765012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17815162785972806030533706681559225642511769 : Int) * 1 * (18503563935838234970033164035252765012500000 : Int) = (17815162785972806030533706681559225642511769 : Int) * 9251781967919117485016582017626382506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P05LogArgument / pow2z q11EdgeS004G027082P05LogK) = N3.frac (17815162785972806030533706681559225642511769) (18503563935838234970033164035252765012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (18503563935838234970033164035252765012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1058605720597 : Int)-1) * 18503563935838234970033164035252765012500000 < (17815162785972806030533706681559225642511769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7186418561700911919487014889175150977295743 rfl
  have hInt18 : (17815162785972806030533706681559225642511769 : Int) * 1099511627776 ≤ (1058605720597 : Int) * 18503563935838234970033164035252765012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11317145374137323050546149146077614035204256 rfl
  have hBridge19 : (rup (q11EdgeS004G027082P05LogArgument / pow2z q11EdgeS004G027082P05LogK)) = N3.frac (1058605720597) 1099511627776 := root129_rup_cert (1058605720597 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P05LogUp = N3.frac (1058605720597) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1058605720597 : Int) * 1099511627776 = (1058605720597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082P05LogArgument / pow2z q11EdgeS004G027082P05LogK)) = q11EdgeS004G027082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P05LogY_exact : logCoordinate q11EdgeS004G027082P05LogDown = q11EdgeS004G027082P05LogY := by
  have hBridge1 : q11EdgeS004G027082P05LogDown = N3.frac (264651430149) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((264651430149 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-10226476795 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082P05LogDown - (1 : Rat)) = N3.frac (-10226476795) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((264651430149 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (539529337093 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082P05LogDown + (1 : Rat)) = N3.frac (539529337093) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-10226476795 : Int) * 274877906944 * (539529337093 : Int) = (-10226476795 : Int) * 274877906944 * (539529337093 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082P05LogDown - (1 : Rat)) / (q11EdgeS004G027082P05LogDown + (1 : Rat))) = N3.frac (-10226476795) (539529337093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082P05LogDown = ((q11EdgeS004G027082P05LogDown - (1 : Rat)) / (q11EdgeS004G027082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082P05LogDown = N3.frac (-10226476795) (539529337093) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082P05LogY = N3.frac (-10226476795) (539529337093) := rfl
  have hInt23 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-10226476795 : Int) * 539529337093 = (-10226476795 : Int) * 539529337093 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082P05LogDown = q11EdgeS004G027082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082P05LogH0 : Rat := ((1448558030867798965907630309851289964790009510661934110985731178045286163225406263366038260418256735656945037790288018332 : Rat) / 1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557)
def q11EdgeS004G027082P05LogH1 : Rat := ((1658922616422573429416773023678079944023957989396663767647039682443318875875970254096183468335591 : Rat) / 4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893)
def q11EdgeS004G027082P05LogH2 : Rat := ((17097597477073848429326706681153672600643957013492383377613202757097448032 : Rat) / 85466048785317631305151111232244347517645576683141851925807821497798040785)
def q11EdgeS004G027082P05LogH3 : Rat := ((8391060023892201769139528632169156348218217673599 : Rat) / 58721006765096240479624683904381790436714106552293)
def q11EdgeS004G027082P05LogH4 : Rat := ((3202952188872880343845364 : Rat) / 28818098652817190543374251)
def q11EdgeS004G027082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P05LogP1 : Rat := ((104580827638673472025 : Rat) / 291091905584012025690649)
def q11EdgeS004G027082P05LogP2 : Rat := ((10937149509589929182575533218468457600625 : Rat) / 84734497496531371543469962343985267585446041201)
def q11EdgeS004G027082P05LogP3 : Rat := ((1143816147720826476131509358962788901742770885612669560015625 : Rat) / 24665526344969013363679974381600100293692807123561862027650164934429449)
def q11EdgeS004G027082P05LogP4 : Rat := ((119621239395123228420449545432025198363227161142087439222487982646083332000390625 : Rat) / 7179935065989681271455484714492477543840706649795551486880280986946723659985038491922989522401)
def q11EdgeS004G027082P05LogP5 : Rat := ((12510088219105879287537580321070935222069854967033406990601179387056609506928404301717144125009765625 : Rat) / 2090020980328405453866756530077996102323070035460107433995669566244963594311750961249231681786645368344311662681728249)
def q11EdgeS004G027082P05LogP6 : Rat := ((1308315379786911534688251809218683667513182548815630118588070524325895099241940890678523721142346779925989523750244140625 : Rat) / 608388189874360455636011908688195143628242824472141490165666361954622713119122776218422051660305217640967369121638873049227895717667158443601)
theorem q11EdgeS004G027082P05LogH6_exact : hsum (q11EdgeS004G027082P05LogY ^ 2) 6 0 = q11EdgeS004G027082P05LogH6 := by
  have hBridge1 : q11EdgeS004G027082P05LogY = N3.frac (-10226476795) (539529337093) := rfl
  have hInt2 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10226476795 : Int) * (-10226476795 : Int) * (291091905584012025690649 : Int) = (104580827638673472025 : Int) * 539529337093 * 539529337093 := rfl
  have hBridge6 : (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) = N3.frac (104580827638673472025) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P05LogY ^ 2) = (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) := pow_two q11EdgeS004G027082P05LogY
  have hBridge8 : (q11EdgeS004G027082P05LogY ^ 2) = N3.frac (104580827638673472025) (291091905584012025690649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082P05LogH5_exact : hsum (q11EdgeS004G027082P05LogY ^ 2) 5 1 = q11EdgeS004G027082P05LogH5 := by
  have hBridge1 : q11EdgeS004G027082P05LogY = N3.frac (-10226476795) (539529337093) := rfl
  have hInt2 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10226476795 : Int) * (-10226476795 : Int) * (291091905584012025690649 : Int) = (104580827638673472025 : Int) * 539529337093 * 539529337093 := rfl
  have hBridge6 : (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) = N3.frac (104580827638673472025) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P05LogY ^ 2) = (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) := pow_two q11EdgeS004G027082P05LogY
  have hBridge8 : (q11EdgeS004G027082P05LogY ^ 2) = N3.frac (104580827638673472025) (291091905584012025690649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104580827638673472025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 291091905584012025690649 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH6)) = q11EdgeS004G027082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P05LogY ^ 2) 5 0 q11EdgeS004G027082P05LogH6 q11EdgeS004G027082P05LogH5 q11EdgeS004G027082P05LogH6_exact hBridge32
theorem q11EdgeS004G027082P05LogH4_exact : hsum (q11EdgeS004G027082P05LogY ^ 2) 4 2 = q11EdgeS004G027082P05LogH4 := by
  have hBridge1 : q11EdgeS004G027082P05LogY = N3.frac (-10226476795) (539529337093) := rfl
  have hInt2 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10226476795 : Int) * (-10226476795 : Int) * (291091905584012025690649 : Int) = (104580827638673472025 : Int) * 539529337093 * 539529337093 := rfl
  have hBridge6 : (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) = N3.frac (104580827638673472025) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P05LogY ^ 2) = (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) := pow_two q11EdgeS004G027082P05LogY
  have hBridge8 : (q11EdgeS004G027082P05LogY ^ 2) = N3.frac (104580827638673472025) (291091905584012025690649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P05LogH4 = N3.frac (3202952188872880343845364) (28818098652817190543374251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3202010961424132282597139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104580827638673472025 : Int) * (1 : Int) * (3202010961424132282597139 : Int) = (104580827638673472025 : Int) * 291091905584012025690649 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH5) = N3.frac (104580827638673472025) (3202010961424132282597139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3202010961424132282597139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28818098652817190543374251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3202010961424132282597139 + (104580827638673472025 : Int) * 9) * (28818098652817190543374251 : Int) = (3202952188872880343845364 : Int) * 9 * 3202010961424132282597139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH5)) = N3.frac (3202952188872880343845364) (28818098652817190543374251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28818098652817190543374251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28818098652817190543374251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3202952188872880343845364 : Int) * 28818098652817190543374251 = (3202952188872880343845364 : Int) * 28818098652817190543374251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH5)) = q11EdgeS004G027082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P05LogY ^ 2) 4 1 q11EdgeS004G027082P05LogH5 q11EdgeS004G027082P05LogH4 q11EdgeS004G027082P05LogH5_exact hBridge32
theorem q11EdgeS004G027082P05LogH3_exact : hsum (q11EdgeS004G027082P05LogY ^ 2) 3 3 = q11EdgeS004G027082P05LogH3 := by
  have hBridge1 : q11EdgeS004G027082P05LogY = N3.frac (-10226476795) (539529337093) := rfl
  have hInt2 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10226476795 : Int) * (-10226476795 : Int) * (291091905584012025690649 : Int) = (104580827638673472025 : Int) * 539529337093 * 539529337093 := rfl
  have hBridge6 : (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) = N3.frac (104580827638673472025) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P05LogY ^ 2) = (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) := pow_two q11EdgeS004G027082P05LogY
  have hBridge8 : (q11EdgeS004G027082P05LogY ^ 2) = N3.frac (104580827638673472025) (291091905584012025690649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P05LogH3 = N3.frac (8391060023892201769139528632169156348218217673599) (58721006765096240479624683904381790436714106552293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P05LogH4 = N3.frac (3202952188872880343845364) (28818098652817190543374251) := rfl
  have hInt19 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28818098652817190543374251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8388715252156605782803526272054541490959158078899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104580827638673472025 : Int) * (3202952188872880343845364 : Int) * (8388715252156605782803526272054541490959158078899 : Int) = (334967390799426619428908587802122465579942100 : Int) * 291091905584012025690649 * 28818098652817190543374251 := rfl
  have hBridge23 : ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH4) = N3.frac (334967390799426619428908587802122465579942100) (8388715252156605782803526272054541490959158078899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8388715252156605782803526272054541490959158078899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58721006765096240479624683904381790436714106552293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8388715252156605782803526272054541490959158078899 + (334967390799426619428908587802122465579942100 : Int) * 7) * (58721006765096240479624683904381790436714106552293 : Int) = (8391060023892201769139528632169156348218217673599 : Int) * 7 * 8388715252156605782803526272054541490959158078899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH4)) = N3.frac (8391060023892201769139528632169156348218217673599) (58721006765096240479624683904381790436714106552293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58721006765096240479624683904381790436714106552293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58721006765096240479624683904381790436714106552293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8391060023892201769139528632169156348218217673599 : Int) * 58721006765096240479624683904381790436714106552293 = (8391060023892201769139528632169156348218217673599 : Int) * 58721006765096240479624683904381790436714106552293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH4)) = q11EdgeS004G027082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P05LogY ^ 2) 3 2 q11EdgeS004G027082P05LogH4 q11EdgeS004G027082P05LogH3 q11EdgeS004G027082P05LogH4_exact hBridge32
theorem q11EdgeS004G027082P05LogH2_exact : hsum (q11EdgeS004G027082P05LogY ^ 2) 2 4 = q11EdgeS004G027082P05LogH2 := by
  have hBridge1 : q11EdgeS004G027082P05LogY = N3.frac (-10226476795) (539529337093) := rfl
  have hInt2 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10226476795 : Int) * (-10226476795 : Int) * (291091905584012025690649 : Int) = (104580827638673472025 : Int) * 539529337093 * 539529337093 := rfl
  have hBridge6 : (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) = N3.frac (104580827638673472025) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P05LogY ^ 2) = (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) := pow_two q11EdgeS004G027082P05LogY
  have hBridge8 : (q11EdgeS004G027082P05LogY ^ 2) = N3.frac (104580827638673472025) (291091905584012025690649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P05LogH2 = N3.frac (17097597477073848429326706681153672600643957013492383377613202757097448032) (85466048785317631305151111232244347517645576683141851925807821497798040785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P05LogH3 = N3.frac (8391060023892201769139528632169156348218217673599) (58721006765096240479624683904381790436714106552293) := rfl
  have hInt19 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58721006765096240479624683904381790436714106552293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17093209757063526261030222246448869503529115336628370385161564299559608157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104580827638673472025 : Int) * (8391060023892201769139528632169156348218217673599 : Int) * (17093209757063526261030222246448869503529115336628370385161564299559608157 : Int) = (877544002064433659296886940960619422968335372802598490327691507567975 : Int) * 291091905584012025690649 * 58721006765096240479624683904381790436714106552293 := rfl
  have hBridge23 : ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH3) = N3.frac (877544002064433659296886940960619422968335372802598490327691507567975) (17093209757063526261030222246448869503529115336628370385161564299559608157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17093209757063526261030222246448869503529115336628370385161564299559608157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85466048785317631305151111232244347517645576683141851925807821497798040785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17093209757063526261030222246448869503529115336628370385161564299559608157 + (877544002064433659296886940960619422968335372802598490327691507567975 : Int) * 5) * (85466048785317631305151111232244347517645576683141851925807821497798040785 : Int) = (17097597477073848429326706681153672600643957013492383377613202757097448032 : Int) * 5 * 17093209757063526261030222246448869503529115336628370385161564299559608157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH3)) = N3.frac (17097597477073848429326706681153672600643957013492383377613202757097448032) (85466048785317631305151111232244347517645576683141851925807821497798040785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85466048785317631305151111232244347517645576683141851925807821497798040785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85466048785317631305151111232244347517645576683141851925807821497798040785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17097597477073848429326706681153672600643957013492383377613202757097448032 : Int) * 85466048785317631305151111232244347517645576683141851925807821497798040785 = (17097597477073848429326706681153672600643957013492383377613202757097448032 : Int) * 85466048785317631305151111232244347517645576683141851925807821497798040785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH3)) = q11EdgeS004G027082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P05LogY ^ 2) 2 3 q11EdgeS004G027082P05LogH3 q11EdgeS004G027082P05LogH2 q11EdgeS004G027082P05LogH3_exact hBridge32
theorem q11EdgeS004G027082P05LogH1_exact : hsum (q11EdgeS004G027082P05LogY ^ 2) 1 5 = q11EdgeS004G027082P05LogH1 := by
  have hBridge1 : q11EdgeS004G027082P05LogY = N3.frac (-10226476795) (539529337093) := rfl
  have hInt2 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10226476795 : Int) * (-10226476795 : Int) * (291091905584012025690649 : Int) = (104580827638673472025 : Int) * 539529337093 * 539529337093 := rfl
  have hBridge6 : (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) = N3.frac (104580827638673472025) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P05LogY ^ 2) = (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) := pow_two q11EdgeS004G027082P05LogY
  have hBridge8 : (q11EdgeS004G027082P05LogY ^ 2) = N3.frac (104580827638673472025) (291091905584012025690649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P05LogH1 = N3.frac (1658922616422573429416773023678079944023957989396663767647039682443318875875970254096183468335591) (4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P05LogH2 = N3.frac (17097597477073848429326706681153672600643957013492383377613202757097448032) (85466048785317631305151111232244347517645576683141851925807821497798040785) := rfl
  have hInt19 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85466048785317631305151111232244347517645576683141851925807821497798040785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104580827638673472025 : Int) * (17097597477073848429326706681153672600643957013492383377613202757097448032 : Int) * (4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893 : Int) = (357616178957055710556054630317631396754753293891374177694774458625710419426362461972888660960 : Int) * 291091905584012025690649 * 85466048785317631305151111232244347517645576683141851925807821497798040785 := rfl
  have hBridge23 : ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH2) = N3.frac (357616178957055710556054630317631396754753293891374177694774458625710419426362461972888660960) (4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893 + (357616178957055710556054630317631396754753293891374177694774458625710419426362461972888660960 : Int) * 3) * (4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893 : Int) = (1658922616422573429416773023678079944023957989396663767647039682443318875875970254096183468335591 : Int) * 3 * 4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH2)) = N3.frac (1658922616422573429416773023678079944023957989396663767647039682443318875875970254096183468335591) (4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1658922616422573429416773023678079944023957989396663767647039682443318875875970254096183468335591 : Int) * 4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893 = (1658922616422573429416773023678079944023957989396663767647039682443318875875970254096183468335591 : Int) * 4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH2)) = q11EdgeS004G027082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P05LogY ^ 2) 1 4 q11EdgeS004G027082P05LogH2 q11EdgeS004G027082P05LogH1 q11EdgeS004G027082P05LogH2_exact hBridge32
theorem q11EdgeS004G027082P05LogH0_exact : hsum (q11EdgeS004G027082P05LogY ^ 2) 0 6 = q11EdgeS004G027082P05LogH0 := by
  have hBridge1 : q11EdgeS004G027082P05LogY = N3.frac (-10226476795) (539529337093) := rfl
  have hInt2 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10226476795 : Int) * (-10226476795 : Int) * (291091905584012025690649 : Int) = (104580827638673472025 : Int) * 539529337093 * 539529337093 := rfl
  have hBridge6 : (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) = N3.frac (104580827638673472025) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P05LogY ^ 2) = (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) := pow_two q11EdgeS004G027082P05LogY
  have hBridge8 : (q11EdgeS004G027082P05LogY ^ 2) = N3.frac (104580827638673472025) (291091905584012025690649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P05LogH0 = N3.frac (1448558030867798965907630309851289964790009510661934110985731178045286163225406263366038260418256735656945037790288018332) (1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P05LogH1 = N3.frac (1658922616422573429416773023678079944023957989396663767647039682443318875875970254096183468335591) (4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893) := rfl
  have hInt19 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104580827638673472025 : Int) * (1658922616422573429416773023678079944023957989396663767647039682443318875875970254096183468335591 : Int) * (1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557 : Int) = (173491500213986377968034507238665880121976088079659226732168637526392367362847220320704940111495394337055551850341775 : Int) * 291091905584012025690649 * 4975695000730849121118650907143286937881609708308317180408034723954079496369631674902631739023893 := rfl
  have hBridge23 : ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH1) = N3.frac (173491500213986377968034507238665880121976088079659226732168637526392367362847220320704940111495394337055551850341775) (1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557 + (173491500213986377968034507238665880121976088079659226732168637526392367362847220320704940111495394337055551850341775 : Int) * 1) * (1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557 : Int) = (1448558030867798965907630309851289964790009510661934110985731178045286163225406263366038260418256735656945037790288018332 : Int) * 1 * 1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH1)) = N3.frac (1448558030867798965907630309851289964790009510661934110985731178045286163225406263366038260418256735656945037790288018332) (1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1448558030867798965907630309851289964790009510661934110985731178045286163225406263366038260418256735656945037790288018332 : Int) * 1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557 = (1448558030867798965907630309851289964790009510661934110985731178045286163225406263366038260418256735656945037790288018332 : Int) * 1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P05LogY ^ 2) * q11EdgeS004G027082P05LogH1)) = q11EdgeS004G027082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P05LogY ^ 2) 0 5 q11EdgeS004G027082P05LogH1 q11EdgeS004G027082P05LogH0 q11EdgeS004G027082P05LogH1_exact hBridge32
theorem q11EdgeS004G027082P05LogP0_exact : (q11EdgeS004G027082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P05LogP0 := by
  have hBridge1 : q11EdgeS004G027082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082P05LogP1_exact : (q11EdgeS004G027082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P05LogP1 := by
  have hBridge1 : q11EdgeS004G027082P05LogP1 = N3.frac (104580827638673472025) (291091905584012025690649) := rfl
  have hBridge2 : q11EdgeS004G027082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P05LogY = N3.frac (-10226476795) (539529337093) := rfl
  have hInt4 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10226476795 : Int) * (-10226476795 : Int) * (291091905584012025690649 : Int) = (104580827638673472025 : Int) * 539529337093 * 539529337093 := rfl
  have hBridge8 : (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) = N3.frac (104580827638673472025) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P05LogY ^ 2) = (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) := pow_two q11EdgeS004G027082P05LogY
  have hBridge10 : (q11EdgeS004G027082P05LogY ^ 2) = N3.frac (104580827638673472025) (291091905584012025690649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (104580827638673472025 : Int) * (291091905584012025690649 : Int) = (104580827638673472025 : Int) * 1 * 291091905584012025690649 := rfl
  have hBridge15 : (q11EdgeS004G027082P05LogP0 * (q11EdgeS004G027082P05LogY ^ 2)) = N3.frac (104580827638673472025) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104580827638673472025 : Int) * 291091905584012025690649 = (104580827638673472025 : Int) * 291091905584012025690649 := rfl
  have hBridge19 : (q11EdgeS004G027082P05LogP0 * (q11EdgeS004G027082P05LogY ^ 2)) = q11EdgeS004G027082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P05LogY ^ 2) 0 q11EdgeS004G027082P05LogP0 q11EdgeS004G027082P05LogP1 q11EdgeS004G027082P05LogP0_exact hBridge19
theorem q11EdgeS004G027082P05LogP2_exact : (q11EdgeS004G027082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P05LogP2 := by
  have hBridge1 : q11EdgeS004G027082P05LogP2 = N3.frac (10937149509589929182575533218468457600625) (84734497496531371543469962343985267585446041201) := rfl
  have hBridge2 : q11EdgeS004G027082P05LogP1 = N3.frac (104580827638673472025) (291091905584012025690649) := rfl
  have hBridge3 : q11EdgeS004G027082P05LogY = N3.frac (-10226476795) (539529337093) := rfl
  have hInt4 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10226476795 : Int) * (-10226476795 : Int) * (291091905584012025690649 : Int) = (104580827638673472025 : Int) * 539529337093 * 539529337093 := rfl
  have hBridge8 : (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) = N3.frac (104580827638673472025) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P05LogY ^ 2) = (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) := pow_two q11EdgeS004G027082P05LogY
  have hBridge10 : (q11EdgeS004G027082P05LogY ^ 2) = N3.frac (104580827638673472025) (291091905584012025690649) := hBridge9.trans hBridge8
  have hInt11 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84734497496531371543469962343985267585446041201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104580827638673472025 : Int) * (104580827638673472025 : Int) * (84734497496531371543469962343985267585446041201 : Int) = (10937149509589929182575533218468457600625 : Int) * 291091905584012025690649 * 291091905584012025690649 := rfl
  have hBridge15 : (q11EdgeS004G027082P05LogP1 * (q11EdgeS004G027082P05LogY ^ 2)) = N3.frac (10937149509589929182575533218468457600625) (84734497496531371543469962343985267585446041201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84734497496531371543469962343985267585446041201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84734497496531371543469962343985267585446041201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10937149509589929182575533218468457600625 : Int) * 84734497496531371543469962343985267585446041201 = (10937149509589929182575533218468457600625 : Int) * 84734497496531371543469962343985267585446041201 := rfl
  have hBridge19 : (q11EdgeS004G027082P05LogP1 * (q11EdgeS004G027082P05LogY ^ 2)) = q11EdgeS004G027082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P05LogY ^ 2) 1 q11EdgeS004G027082P05LogP1 q11EdgeS004G027082P05LogP2 q11EdgeS004G027082P05LogP1_exact hBridge19
theorem q11EdgeS004G027082P05LogP3_exact : (q11EdgeS004G027082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P05LogP3 := by
  have hBridge1 : q11EdgeS004G027082P05LogP3 = N3.frac (1143816147720826476131509358962788901742770885612669560015625) (24665526344969013363679974381600100293692807123561862027650164934429449) := rfl
  have hBridge2 : q11EdgeS004G027082P05LogP2 = N3.frac (10937149509589929182575533218468457600625) (84734497496531371543469962343985267585446041201) := rfl
  have hBridge3 : q11EdgeS004G027082P05LogY = N3.frac (-10226476795) (539529337093) := rfl
  have hInt4 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10226476795 : Int) * (-10226476795 : Int) * (291091905584012025690649 : Int) = (104580827638673472025 : Int) * 539529337093 * 539529337093 := rfl
  have hBridge8 : (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) = N3.frac (104580827638673472025) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P05LogY ^ 2) = (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) := pow_two q11EdgeS004G027082P05LogY
  have hBridge10 : (q11EdgeS004G027082P05LogY ^ 2) = N3.frac (104580827638673472025) (291091905584012025690649) := hBridge9.trans hBridge8
  have hInt11 : (84734497496531371543469962343985267585446041201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24665526344969013363679974381600100293692807123561862027650164934429449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10937149509589929182575533218468457600625 : Int) * (104580827638673472025 : Int) * (24665526344969013363679974381600100293692807123561862027650164934429449 : Int) = (1143816147720826476131509358962788901742770885612669560015625 : Int) * 84734497496531371543469962343985267585446041201 * 291091905584012025690649 := rfl
  have hBridge15 : (q11EdgeS004G027082P05LogP2 * (q11EdgeS004G027082P05LogY ^ 2)) = N3.frac (1143816147720826476131509358962788901742770885612669560015625) (24665526344969013363679974381600100293692807123561862027650164934429449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24665526344969013363679974381600100293692807123561862027650164934429449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24665526344969013363679974381600100293692807123561862027650164934429449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1143816147720826476131509358962788901742770885612669560015625 : Int) * 24665526344969013363679974381600100293692807123561862027650164934429449 = (1143816147720826476131509358962788901742770885612669560015625 : Int) * 24665526344969013363679974381600100293692807123561862027650164934429449 := rfl
  have hBridge19 : (q11EdgeS004G027082P05LogP2 * (q11EdgeS004G027082P05LogY ^ 2)) = q11EdgeS004G027082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P05LogY ^ 2) 2 q11EdgeS004G027082P05LogP2 q11EdgeS004G027082P05LogP3 q11EdgeS004G027082P05LogP2_exact hBridge19
theorem q11EdgeS004G027082P05LogP4_exact : (q11EdgeS004G027082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P05LogP4 := by
  have hBridge1 : q11EdgeS004G027082P05LogP4 = N3.frac (119621239395123228420449545432025198363227161142087439222487982646083332000390625) (7179935065989681271455484714492477543840706649795551486880280986946723659985038491922989522401) := rfl
  have hBridge2 : q11EdgeS004G027082P05LogP3 = N3.frac (1143816147720826476131509358962788901742770885612669560015625) (24665526344969013363679974381600100293692807123561862027650164934429449) := rfl
  have hBridge3 : q11EdgeS004G027082P05LogY = N3.frac (-10226476795) (539529337093) := rfl
  have hInt4 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10226476795 : Int) * (-10226476795 : Int) * (291091905584012025690649 : Int) = (104580827638673472025 : Int) * 539529337093 * 539529337093 := rfl
  have hBridge8 : (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) = N3.frac (104580827638673472025) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P05LogY ^ 2) = (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) := pow_two q11EdgeS004G027082P05LogY
  have hBridge10 : (q11EdgeS004G027082P05LogY ^ 2) = N3.frac (104580827638673472025) (291091905584012025690649) := hBridge9.trans hBridge8
  have hInt11 : (24665526344969013363679974381600100293692807123561862027650164934429449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7179935065989681271455484714492477543840706649795551486880280986946723659985038491922989522401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1143816147720826476131509358962788901742770885612669560015625 : Int) * (104580827638673472025 : Int) * (7179935065989681271455484714492477543840706649795551486880280986946723659985038491922989522401 : Int) = (119621239395123228420449545432025198363227161142087439222487982646083332000390625 : Int) * 24665526344969013363679974381600100293692807123561862027650164934429449 * 291091905584012025690649 := rfl
  have hBridge15 : (q11EdgeS004G027082P05LogP3 * (q11EdgeS004G027082P05LogY ^ 2)) = N3.frac (119621239395123228420449545432025198363227161142087439222487982646083332000390625) (7179935065989681271455484714492477543840706649795551486880280986946723659985038491922989522401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7179935065989681271455484714492477543840706649795551486880280986946723659985038491922989522401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7179935065989681271455484714492477543840706649795551486880280986946723659985038491922989522401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119621239395123228420449545432025198363227161142087439222487982646083332000390625 : Int) * 7179935065989681271455484714492477543840706649795551486880280986946723659985038491922989522401 = (119621239395123228420449545432025198363227161142087439222487982646083332000390625 : Int) * 7179935065989681271455484714492477543840706649795551486880280986946723659985038491922989522401 := rfl
  have hBridge19 : (q11EdgeS004G027082P05LogP3 * (q11EdgeS004G027082P05LogY ^ 2)) = q11EdgeS004G027082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P05LogY ^ 2) 3 q11EdgeS004G027082P05LogP3 q11EdgeS004G027082P05LogP4 q11EdgeS004G027082P05LogP3_exact hBridge19
theorem q11EdgeS004G027082P05LogP5_exact : (q11EdgeS004G027082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P05LogP5 := by
  have hBridge1 : q11EdgeS004G027082P05LogP5 = N3.frac (12510088219105879287537580321070935222069854967033406990601179387056609506928404301717144125009765625) (2090020980328405453866756530077996102323070035460107433995669566244963594311750961249231681786645368344311662681728249) := rfl
  have hBridge2 : q11EdgeS004G027082P05LogP4 = N3.frac (119621239395123228420449545432025198363227161142087439222487982646083332000390625) (7179935065989681271455484714492477543840706649795551486880280986946723659985038491922989522401) := rfl
  have hBridge3 : q11EdgeS004G027082P05LogY = N3.frac (-10226476795) (539529337093) := rfl
  have hInt4 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10226476795 : Int) * (-10226476795 : Int) * (291091905584012025690649 : Int) = (104580827638673472025 : Int) * 539529337093 * 539529337093 := rfl
  have hBridge8 : (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) = N3.frac (104580827638673472025) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P05LogY ^ 2) = (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) := pow_two q11EdgeS004G027082P05LogY
  have hBridge10 : (q11EdgeS004G027082P05LogY ^ 2) = N3.frac (104580827638673472025) (291091905584012025690649) := hBridge9.trans hBridge8
  have hInt11 : (7179935065989681271455484714492477543840706649795551486880280986946723659985038491922989522401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2090020980328405453866756530077996102323070035460107433995669566244963594311750961249231681786645368344311662681728249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119621239395123228420449545432025198363227161142087439222487982646083332000390625 : Int) * (104580827638673472025 : Int) * (2090020980328405453866756530077996102323070035460107433995669566244963594311750961249231681786645368344311662681728249 : Int) = (12510088219105879287537580321070935222069854967033406990601179387056609506928404301717144125009765625 : Int) * 7179935065989681271455484714492477543840706649795551486880280986946723659985038491922989522401 * 291091905584012025690649 := rfl
  have hBridge15 : (q11EdgeS004G027082P05LogP4 * (q11EdgeS004G027082P05LogY ^ 2)) = N3.frac (12510088219105879287537580321070935222069854967033406990601179387056609506928404301717144125009765625) (2090020980328405453866756530077996102323070035460107433995669566244963594311750961249231681786645368344311662681728249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2090020980328405453866756530077996102323070035460107433995669566244963594311750961249231681786645368344311662681728249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2090020980328405453866756530077996102323070035460107433995669566244963594311750961249231681786645368344311662681728249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12510088219105879287537580321070935222069854967033406990601179387056609506928404301717144125009765625 : Int) * 2090020980328405453866756530077996102323070035460107433995669566244963594311750961249231681786645368344311662681728249 = (12510088219105879287537580321070935222069854967033406990601179387056609506928404301717144125009765625 : Int) * 2090020980328405453866756530077996102323070035460107433995669566244963594311750961249231681786645368344311662681728249 := rfl
  have hBridge19 : (q11EdgeS004G027082P05LogP4 * (q11EdgeS004G027082P05LogY ^ 2)) = q11EdgeS004G027082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P05LogY ^ 2) 4 q11EdgeS004G027082P05LogP4 q11EdgeS004G027082P05LogP5 q11EdgeS004G027082P05LogP4_exact hBridge19
theorem q11EdgeS004G027082P05LogP6_exact : (q11EdgeS004G027082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P05LogP6 := by
  have hBridge1 : q11EdgeS004G027082P05LogP6 = N3.frac (1308315379786911534688251809218683667513182548815630118588070524325895099241940890678523721142346779925989523750244140625) (608388189874360455636011908688195143628242824472141490165666361954622713119122776218422051660305217640967369121638873049227895717667158443601) := rfl
  have hBridge2 : q11EdgeS004G027082P05LogP5 = N3.frac (12510088219105879287537580321070935222069854967033406990601179387056609506928404301717144125009765625) (2090020980328405453866756530077996102323070035460107433995669566244963594311750961249231681786645368344311662681728249) := rfl
  have hBridge3 : q11EdgeS004G027082P05LogY = N3.frac (-10226476795) (539529337093) := rfl
  have hInt4 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10226476795 : Int) * (-10226476795 : Int) * (291091905584012025690649 : Int) = (104580827638673472025 : Int) * 539529337093 * 539529337093 := rfl
  have hBridge8 : (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) = N3.frac (104580827638673472025) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P05LogY ^ 2) = (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) := pow_two q11EdgeS004G027082P05LogY
  have hBridge10 : (q11EdgeS004G027082P05LogY ^ 2) = N3.frac (104580827638673472025) (291091905584012025690649) := hBridge9.trans hBridge8
  have hInt11 : (2090020980328405453866756530077996102323070035460107433995669566244963594311750961249231681786645368344311662681728249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608388189874360455636011908688195143628242824472141490165666361954622713119122776218422051660305217640967369121638873049227895717667158443601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12510088219105879287537580321070935222069854967033406990601179387056609506928404301717144125009765625 : Int) * (104580827638673472025 : Int) * (608388189874360455636011908688195143628242824472141490165666361954622713119122776218422051660305217640967369121638873049227895717667158443601 : Int) = (1308315379786911534688251809218683667513182548815630118588070524325895099241940890678523721142346779925989523750244140625 : Int) * 2090020980328405453866756530077996102323070035460107433995669566244963594311750961249231681786645368344311662681728249 * 291091905584012025690649 := rfl
  have hBridge15 : (q11EdgeS004G027082P05LogP5 * (q11EdgeS004G027082P05LogY ^ 2)) = N3.frac (1308315379786911534688251809218683667513182548815630118588070524325895099241940890678523721142346779925989523750244140625) (608388189874360455636011908688195143628242824472141490165666361954622713119122776218422051660305217640967369121638873049227895717667158443601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608388189874360455636011908688195143628242824472141490165666361954622713119122776218422051660305217640967369121638873049227895717667158443601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608388189874360455636011908688195143628242824472141490165666361954622713119122776218422051660305217640967369121638873049227895717667158443601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1308315379786911534688251809218683667513182548815630118588070524325895099241940890678523721142346779925989523750244140625 : Int) * 608388189874360455636011908688195143628242824472141490165666361954622713119122776218422051660305217640967369121638873049227895717667158443601 = (1308315379786911534688251809218683667513182548815630118588070524325895099241940890678523721142346779925989523750244140625 : Int) * 608388189874360455636011908688195143628242824472141490165666361954622713119122776218422051660305217640967369121638873049227895717667158443601 := rfl
  have hBridge19 : (q11EdgeS004G027082P05LogP5 * (q11EdgeS004G027082P05LogY ^ 2)) = q11EdgeS004G027082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P05LogY ^ 2) 5 q11EdgeS004G027082P05LogP5 q11EdgeS004G027082P05LogP6 q11EdgeS004G027082P05LogP5_exact hBridge19
def q11EdgeS004G027082P05LogPositive : QI := ⟨((11256830255 : Rat) / 17179869184), ((360218568161 : Rat) / 549755813888)⟩
theorem q11EdgeS004G027082P05LogPositive_exact : logPos q11EdgeS004G027082P05LogArgument q11EdgeS004G027082P05LogK = q11EdgeS004G027082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082P05LogArgument q11EdgeS004G027082P05LogK q11EdgeS004G027082P05LogDown q11EdgeS004G027082P05LogUp q11EdgeS004G027082P05LogY q11EdgeS004G027082P05LogH0 q11EdgeS004G027082P05LogP6 q11EdgeS004G027082P05LogPositive
    q11EdgeS004G027082P05LogDown_exact q11EdgeS004G027082P05LogUp_exact q11EdgeS004G027082P05LogY_exact q11EdgeS004G027082P05LogH0_exact q11EdgeS004G027082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P05LogDown = N3.frac (264651430149) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G027082P05LogUp = N3.frac (1058605720597) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082P05LogY = N3.frac (-10226476795) (539529337093) := rfl
  have hBridge7 : q11EdgeS004G027082P05LogH0 = N3.frac (1448558030867798965907630309851289964790009510661934110985731178045286163225406263366038260418256735656945037790288018332) (1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557) := rfl
  have hBridge8 : q11EdgeS004G027082P05LogP6 = N3.frac (1308315379786911534688251809218683667513182548815630118588070524325895099241940890678523721142346779925989523750244140625) (608388189874360455636011908688195143628242824472141490165666361954622713119122776218422051660305217640967369121638873049227895717667158443601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (264651430149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264651430148 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (539529337093 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539529337092 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-10226476795 : Int) * 1 < (0 : Int) * 539529337093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10226476794 rfl
  have hBridge16 : q11EdgeS004G027082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G027082P05LogY) = N3.frac (10226476795) (539529337093) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10226476795) (539529337093))
  have hInt18 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (781445950380743285457982662346546035801837215071815810607399683343012299701233744120112125797936152128058097892434597896793356628801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-10226476795 : Int) * (1448558030867798965907630309851289964790009510661934110985731178045286163225406263366038260418256735656945037790288018332 : Int) * (781445950380743285457982662346546035801837215071815810607399683343012299701233744120112125797936152128058097892434597896793356628801 : Int) = (-14813645088880439837579377477132876725741399308613574275814534468388132407359199506760448861249469501548197509552778495838732605940 : Int) * 539529337093 * 1448384539367584979529662275344051298909887534573854451758999009407759770858043416145717555478145240262607982238437676557 := rfl
  have hBridge22 : (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogH0) = N3.frac (-14813645088880439837579377477132876725741399308613574275814534468388132407359199506760448861249469501548197509552778495838732605940) (781445950380743285457982662346546035801837215071815810607399683343012299701233744120112125797936152128058097892434597896793356628801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (781445950380743285457982662346546035801837215071815810607399683343012299701233744120112125797936152128058097892434597896793356628801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (781445950380743285457982662346546035801837215071815810607399683343012299701233744120112125797936152128058097892434597896793356628801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14813645088880439837579377477132876725741399308613574275814534468388132407359199506760448861249469501548197509552778495838732605940 : Int) * (781445950380743285457982662346546035801837215071815810607399683343012299701233744120112125797936152128058097892434597896793356628801 : Int) = (-29627290177760879675158754954265753451482798617227148551629068936776264814718399013520897722498939003096395019105556991677465211880 : Int) * 1 * 781445950380743285457982662346546035801837215071815810607399683343012299701233744120112125797936152128058097892434597896793356628801 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogH0)) = N3.frac (-29627290177760879675158754954265753451482798617227148551629068936776264814718399013520897722498939003096395019105556991677465211880) (781445950380743285457982662346546035801837215071815810607399683343012299701233744120112125797936152128058097892434597896793356628801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (608388189874360455636011908688195143628242824472141490165666361954622713119122776218422051660305217640967369121638873049227895717667158443601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (328243276778123911586630940792795573076367773919888455835183151013986588156081425794803034906777474095880213941442058857989510132036295483493045157791893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10226476795 : Int) * (1308315379786911534688251809218683667513182548815630118588070524325895099241940890678523721142346779925989523750244140625 : Int) * (328243276778123911586630940792795573076367773919888455835183151013986588156081425794803034906777474095880213941442058857989510132036295483493045157791893 : Int) = (13379456871932462854207244686091635606269056692061996141044001380842249250001930609285554639119260236756103682044973079686279296875 : Int) * 539529337093 * 608388189874360455636011908688195143628242824472141490165666361954622713119122776218422051660305217640967369121638873049227895717667158443601 := rfl
  have hBridge32 : ((-q11EdgeS004G027082P05LogY) * q11EdgeS004G027082P05LogP6) = N3.frac (13379456871932462854207244686091635606269056692061996141044001380842249250001930609285554639119260236756103682044973079686279296875) (328243276778123911586630940792795573076367773919888455835183151013986588156081425794803034906777474095880213941442058857989510132036295483493045157791893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (539529337093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-10226476795 : Int) * (-10226476795 : Int) * (291091905584012025690649 : Int) = (104580827638673472025 : Int) * 539529337093 * 539529337093 := rfl
  have hBridge37 : (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) = N3.frac (104580827638673472025) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G027082P05LogY ^ 2) = (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogY) := pow_two q11EdgeS004G027082P05LogY
  have hBridge39 : (q11EdgeS004G027082P05LogY ^ 2) = N3.frac (104580827638673472025) (291091905584012025690649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 291091905584012025690649 - (104580827638673472025 : Int) * 1) * (291091905584012025690649 : Int) = (290987324756373352218624 : Int) * 1 * 291091905584012025690649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G027082P05LogY ^ 2)) = N3.frac (290987324756373352218624) (291091905584012025690649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (328243276778123911586630940792795573076367773919888455835183151013986588156081425794803034906777474095880213941442058857989510132036295483493045157791893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (291091905584012025690649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (328125348546889123857918908923526425855255436929233843005617825624830068486685330409012480016471617475824771543692371664492630406923271361861735801683968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (290987324756373352218624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13379456871932462854207244686091635606269056692061996141044001380842249250001930609285554639119260236756103682044973079686279296875 : Int) * 291091905584012025690649 * (328125348546889123857918908923526425855255436929233843005617825624830068486685330409012480016471617475824771543692371664492630406923271361861735801683968 : Int) = (13379456871932462854207244686091635606269056692061996141044001380842249250001930609285554639119260236756103682044973079686279296875 : Int) * 328243276778123911586630940792795573076367773919888455835183151013986588156081425794803034906777474095880213941442058857989510132036295483493045157791893 * (290987324756373352218624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G027082P05LogY) * q11EdgeS004G027082P05LogP6) / ((1 : Rat) - (q11EdgeS004G027082P05LogY ^ 2))) = N3.frac (13379456871932462854207244686091635606269056692061996141044001380842249250001930609285554639119260236756103682044973079686279296875) (328125348546889123857918908923526425855255436929233843005617825624830068486685330409012480016471617475824771543692371664492630406923271361861735801683968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (328125348546889123857918908923526425855255436929233843005617825624830068486685330409012480016471617475824771543692371664492630406923271361861735801683968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (164062674273444561928959454461763212927627718464616921502808912812415034243342665204506240008235808737912385771846185832246315203461635680930867900841984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13379456871932462854207244686091635606269056692061996141044001380842249250001930609285554639119260236756103682044973079686279296875 : Int) * (164062674273444561928959454461763212927627718464616921502808912812415034243342665204506240008235808737912385771846185832246315203461635680930867900841984 : Int) = (13379456871932462854207244686091635606269056692061996141044001380842249250001930609285554639119260236756103682044973079686279296875 : Int) * 1 * 328125348546889123857918908923526425855255436929233843005617825624830068486685330409012480016471617475824771543692371664492630406923271361861735801683968 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G027082P05LogY) * q11EdgeS004G027082P05LogP6) / ((1 : Rat) - (q11EdgeS004G027082P05LogY ^ 2)))) = N3.frac (13379456871932462854207244686091635606269056692061996141044001380842249250001930609285554639119260236756103682044973079686279296875) (164062674273444561928959454461763212927627718464616921502808912812415034243342665204506240008235808737912385771846185832246315203461635680930867900841984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G027082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G027082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G027082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G027082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1058605720597 : Int) * 274877906944 - (264651430149 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G027082P05LogUp - q11EdgeS004G027082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1058605720596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (264651430149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1058605720596 : Int) = (1 : Int) * 1099511627776 * (264651430149 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G027082P05LogUp - q11EdgeS004G027082P05LogDown) / q11EdgeS004G027082P05LogDown) = N3.frac (1) (1058605720596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (781445950380743285457982662346546035801837215071815810607399683343012299701233744120112125797936152128058097892434597896793356628801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (164062674273444561928959454461763212927627718464616921502808912812415034243342665204506240008235808737912385771846185832246315203461635680930867900841984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12632825919055231268529877993555767395427334321775502955716286286555957636737385220746980480634157272819253704432156309082966270666545947431676828364832768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29627290177760879675158754954265753451482798617227148551629068936776264814718399013520897722498939003096395019105556991677465211880 : Int) * 164062674273444561928959454461763212927627718464616921502808912812415034243342665204506240008235808737912385771846185832246315203461635680930867900841984 - (13379456871932462854207244686091635606269056692061996141044001380842249250001930609285554639119260236756103682044973079686279296875 : Int) * 781445950380743285457982662346546035801837215071815810607399683343012299701233744120112125797936152128058097892434597896793356628801) * (12632825919055231268529877993555767395427334321775502955716286286555957636737385220746980480634157272819253704432156309082966270666545947431676828364832768 : Int) = (-478953661589300859860327133818295863900732051267653394842741454632752248283424599311362317810636307084577696293635606530876682282801238818333619963751215 : Int) * 781445950380743285457982662346546035801837215071815810607399683343012299701233744120112125797936152128058097892434597896793356628801 * 164062674273444561928959454461763212927627718464616921502808912812415034243342665204506240008235808737912385771846185832246315203461635680930867900841984 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P05LogY) * q11EdgeS004G027082P05LogP6) / ((1 : Rat) - (q11EdgeS004G027082P05LogY ^ 2))))) = N3.frac (-478953661589300859860327133818295863900732051267653394842741454632752248283424599311362317810636307084577696293635606530876682282801238818333619963751215) (12632825919055231268529877993555767395427334321775502955716286286555957636737385220746980480634157272819253704432156309082966270666545947431676828364832768) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G027082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12632825919055231268529877993555767395427334321775502955716286286555957636737385220746980480634157272819253704432156309082966270666545947431676828364832768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6023800811317077287926615711954005906785647545707465627535002845075587099426930055974474182431296001824976780143812326947672972996972058978880323584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-478953661589300859860327133818295863900732051267653394842741454632752248283424599311362317810636307084577696293635606530876682282801238818333619963751215 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 12632825919055231268529877993555767395427334321775502955716286286555957636737385220746980480634157272819253704432156309082966270666545947431676828364832768) * (6023800811317077287926615711954005906785647545707465627535002845075587099426930055974474182431296001824976780143812326947672972996972058978880323584000000000000000000000 : Int) = (3946997645715919769394616800369452680009132831127971639509084276349799954134124752622005438641865373298516859600965948044050694960976620167214897944428600042672026843653 : Int) * 12632825919055231268529877993555767395427334321775502955716286286555957636737385220746980480634157272819253704432156309082966270666545947431676828364832768 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P05LogY) * q11EdgeS004G027082P05LogP6) / ((1 : Rat) - (q11EdgeS004G027082P05LogY ^ 2))))) + ((q11EdgeS004G027082P05LogK : Rat) * L2.lo)) = N3.frac (3946997645715919769394616800369452680009132831127971639509084276349799954134124752622005438641865373298516859600965948044050694960976620167214897944428600042672026843653) (6023800811317077287926615711954005906785647545707465627535002845075587099426930055974474182431296001824976780143812326947672972996972058978880323584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (781445950380743285457982662346546035801837215071815810607399683343012299701233744120112125797936152128058097892434597896793356628801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (164062674273444561928959454461763212927627718464616921502808912812415034243342665204506240008235808737912385771846185832246315203461635680930867900841984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1403647324339470140947764221506196377269703813530611439524031809617328626304153913416331164514906363646583744936906256564774030074060660825741869818314752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29627290177760879675158754954265753451482798617227148551629068936776264814718399013520897722498939003096395019105556991677465211880 : Int) * 164062674273444561928959454461763212927627718464616921502808912812415034243342665204506240008235808737912385771846185832246315203461635680930867900841984 + (13379456871932462854207244686091635606269056692061996141044001380842249250001930609285554639119260236756103682044973079686279296875 : Int) * 781445950380743285457982662346546035801837215071815810607399683343012299701233744120112125797936152128058097892434597896793356628801) * (1403647324339470140947764221506196377269703813530611439524031809617328626304153913416331164514906363646583744936906256564774030074060660825741869818314752 : Int) = (-53217073509922317762029633051113140513464903953999475884375113322463855653078202566523623491792889974527524542134582272712915812862923662673548105781385 : Int) * 781445950380743285457982662346546035801837215071815810607399683343012299701233744120112125797936152128058097892434597896793356628801 * 164062674273444561928959454461763212927627718464616921502808912812415034243342665204506240008235808737912385771846185832246315203461635680930867900841984 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P05LogY) * q11EdgeS004G027082P05LogP6) / ((1 : Rat) - (q11EdgeS004G027082P05LogY ^ 2))))) = N3.frac (-53217073509922317762029633051113140513464903953999475884375113322463855653078202566523623491792889974527524542134582272712915812862923662673548105781385) (1403647324339470140947764221506196377269703813530611439524031809617328626304153913416331164514906363646583744936906256564774030074060660825741869818314752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1403647324339470140947764221506196377269703813530611439524031809617328626304153913416331164514906363646583744936906256564774030074060660825741869818314752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1058605720596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12632825919055231268529877993555767395427334321775502955716286286555957636737385220746980480634157272819253704432156309082966270666545947431676828364832768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-53217073509922317762029633051113140513464903953999475884375113322463855653078202566523623491792889974527524542134582272712915812862923662673548105781385 : Int) * 1058605720596 + (1 : Int) * 1403647324339470140947764221506196377269703813530611439524031809617328626304153913416331164514906363646583744936906256564774030074060660825741869818314752) * (12632825919055231268529877993555767395427334321775502955716286286555957636737385220746980480634157272819253704432156309082966270666545947431676828364832768 : Int) = (-478953661577367402789904275560592032027714177035498088380001203198549770973494067445939102086233738211084881136327363709755004542306267275205879239349457 : Int) * 1403647324339470140947764221506196377269703813530611439524031809617328626304153913416331164514906363646583744936906256564774030074060660825741869818314752 * 1058605720596 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P05LogY) * q11EdgeS004G027082P05LogP6) / ((1 : Rat) - (q11EdgeS004G027082P05LogY ^ 2))))) + ((q11EdgeS004G027082P05LogUp - q11EdgeS004G027082P05LogDown) / q11EdgeS004G027082P05LogDown)) = N3.frac (-478953661577367402789904275560592032027714177035498088380001203198549770973494067445939102086233738211084881136327363709755004542306267275205879239349457) (12632825919055231268529877993555767395427334321775502955716286286555957636737385220746980480634157272819253704432156309082966270666545947431676828364832768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G027082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12632825919055231268529877993555767395427334321775502955716286286555957636737385220746980480634157272819253704432156309082966270666545947431676828364832768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6023800811317077287926615711954005906785647545707465627535002845075587099426930055974474182431296001824976780143812326947672972996972058978880323584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-478953661577367402789904275560592032027714177035498088380001203198549770973494067445939102086233738211084881136327363709755004542306267275205879239349457 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 12632825919055231268529877993555767395427334321775502955716286286555957636737385220746980480634157272819253704432156309082966270666545947431676828364832768) * (6023800811317077287926615711954005906785647545707465627535002845075587099426930055974474182431296001824976780143812326947672972996972058978880323584000000000000000000000 : Int) = (3946997645721610085157640026238039727176695197721194769667588564906842066611258893662797509679701426238046181098855657561501471750130257029116518330107989971218778260987 : Int) * 12632825919055231268529877993555767395427334321775502955716286286555957636737385220746980480634157272819253704432156309082966270666545947431676828364832768 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P05LogY) * q11EdgeS004G027082P05LogP6) / ((1 : Rat) - (q11EdgeS004G027082P05LogY ^ 2))))) + ((q11EdgeS004G027082P05LogUp - q11EdgeS004G027082P05LogDown) / q11EdgeS004G027082P05LogDown)) + ((q11EdgeS004G027082P05LogK : Rat) * L2.hi)) = N3.frac (3946997645721610085157640026238039727176695197721194769667588564906842066611258893662797509679701426238046181098855657561501471750130257029116518330107989971218778260987) (6023800811317077287926615711954005906785647545707465627535002845075587099426930055974474182431296001824976780143812326947672972996972058978880323584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6023800811317077287926615711954005906785647545707465627535002845075587099426930055974474182431296001824976780143812326947672972996972058978880323584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (720437136320 : Int) * 6023800811317077287926615711954005906785647545707465627535002845075587099426930055974474182431296001824976780143812326947672972996972058978880323584000000000000000000000 ≤ (3946997645715919769394616800369452680009132831127971639509084276349799954134124752622005438641865373298516859600965948044050694960976620167214897944428600042672026843653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1782889698130530436711747346030519793396574375647535959226983288109044769287036870066140595450393329135332762164139815408206236934638064424487452247183295366077484105728 rfl
  have hInt115 : (3946997645715919769394616800369452680009132831127971639509084276349799954134124752622005438641865373298516859600965948044050694960976620167214897944428600042672026843653 : Int) * 1099511627776 < ((720437136320 : Int)+1) * 6023800811317077287926615711954005906785647545707465627535002845075587099426930055974474182431296001824976780143812326947672972996972058978880323584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4240911113186546851214868365923486113389073170059929668308019556966542330139893185908333586980902672689644017979672511539466736062333994554392871336816704633922515894271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P05LogY) * q11EdgeS004G027082P05LogP6) / ((1 : Rat) - (q11EdgeS004G027082P05LogY ^ 2))))) + ((q11EdgeS004G027082P05LogK : Rat) * L2.lo))) = N3.frac (720437136320) 1099511627776 := root129_rdn_cert (720437136320 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6023800811317077287926615711954005906785647545707465627535002845075587099426930055974474182431296001824976780143812326947672972996972058978880323584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((720437136322 : Int)-1) * 6023800811317077287926615711954005906785647545707465627535002845075587099426930055974474182431296001824976780143812326947672972996972058978880323584000000000000000000000 < (3946997645721610085157640026238039727176695197721194769667588564906842066611258893662797509679701426238046181098855657561501471750130257029116518330107989971218778260987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2015657233974551694449787330432301805524534320891037532522163760548896665124963657257010665179891302735901042472430553858487271317513154475978068654242276355818926374911 rfl
  have hInt119 : (3946997645721610085157640026238039727176695197721194769667588564906842066611258893662797509679701426238046181098855657561501471750130257029116518330107989971218778260987 : Int) * 1099511627776 ≤ (720437136322 : Int) * 6023800811317077287926615711954005906785647545707465627535002845075587099426930055974474182431296001824976780143812326947672972996972058978880323584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4008143577342525593476828381521704101261113224816428095012839084526690434301966398717463517251404699089075737671381773089185701679458904502902254929757723644181073625088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P05LogY) * q11EdgeS004G027082P05LogP6) / ((1 : Rat) - (q11EdgeS004G027082P05LogY ^ 2))))) + ((q11EdgeS004G027082P05LogUp - q11EdgeS004G027082P05LogDown) / q11EdgeS004G027082P05LogDown)) + ((q11EdgeS004G027082P05LogK : Rat) * L2.hi))) = N3.frac (720437136322) 1099511627776 := root129_rup_cert (720437136322 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G027082P05LogPositive.lo = N3.frac (11256830255) (17179869184) := rfl
  have hBridge122 : q11EdgeS004G027082P05LogPositive.hi = N3.frac (360218568161) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (720437136320 : Int) * 17179869184 = (11256830255 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P05LogY) * q11EdgeS004G027082P05LogP6) / ((1 : Rat) - (q11EdgeS004G027082P05LogY ^ 2))))) + ((q11EdgeS004G027082P05LogK : Rat) * L2.lo))) = q11EdgeS004G027082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (720437136322 : Int) * 549755813888 = (360218568161 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G027082P05LogY * q11EdgeS004G027082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P05LogY) * q11EdgeS004G027082P05LogP6) / ((1 : Rat) - (q11EdgeS004G027082P05LogY ^ 2))))) + ((q11EdgeS004G027082P05LogUp - q11EdgeS004G027082P05LogDown) / q11EdgeS004G027082P05LogDown)) + ((q11EdgeS004G027082P05LogK : Rat) * L2.hi))) = q11EdgeS004G027082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G027082P05LogValue : QI := ⟨((11256830255 : Rat) / 17179869184), ((360218568161 : Rat) / 549755813888)⟩
theorem q11EdgeS004G027082P05LogValue_exact : logI q11EdgeS004G027082P05LogArgument = q11EdgeS004G027082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082P05LogArgument q11EdgeS004G027082P05LogK q11EdgeS004G027082P05LogPositive q11EdgeS004G027082P05LogValue q11EdgeS004G027082P05LogK_exact q11EdgeS004G027082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P05LogArgument = N3.frac (17815162785972806030533706681559225642511769) (9251781967919117485016582017626382506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9251781967919117485016582017626382506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9251781967919117485016582017626382506249999 rfl
  have hInt7 : (0 : Int) * 9251781967919117485016582017626382506250000 < (17815162785972806030533706681559225642511769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17815162785972806030533706681559225642511768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P05LogPositive.lo = N3.frac (11256830255) (17179869184) := rfl
  have hBridge10 : q11EdgeS004G027082P05LogPositive.hi = N3.frac (360218568161) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G027082P05LogValue.lo = N3.frac (11256830255) (17179869184) := rfl
  have hBridge12 : q11EdgeS004G027082P05LogValue.hi = N3.frac (360218568161) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11256830255 : Int) * 17179869184 = (11256830255 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS004G027082P05LogPositive.lo = q11EdgeS004G027082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (360218568161 : Int) * 549755813888 = (360218568161 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G027082P05LogPositive.hi = q11EdgeS004G027082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082P05AtanMagnitude : Rat := ((3273175605277227036613 : Rat) / 2664861017575000000000)
def q11EdgeS004G027082P05AtanReduced : Rat := ((2664861017575000000000 : Rat) / 3273175605277227036613)
def q11EdgeS004G027082P05AtanRatio : Rat := ((839917254468318890161 : Rat) / 21087285473833908146452)
def q11EdgeS004G027082P05AtanDown : Rat := ((43794104689 : Rat) / 1099511627776)
def q11EdgeS004G027082P05AtanUp : Rat := ((21897052345 : Rat) / 549755813888)
def q11EdgeS004G027082P05AtanIndex : Nat := 3
theorem q11EdgeS004G027082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082P05AtanArgument = q11EdgeS004G027082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082P05AtanArgument = N3.frac (3273175605277227036613) (2664861017575000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2664861017575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2664861017574999999999 rfl
  have hInt5 : (0 : Int) * 2664861017575000000000 ≤ (3273175605277227036613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3273175605277227036613 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G027082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082P05AtanMagnitude = N3.frac (3273175605277227036613) (2664861017575000000000) := rfl
  have hInt8 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3273175605277227036613 : Int) * 2664861017575000000000 = (3273175605277227036613 : Int) * 2664861017575000000000 := rfl
  have hBridge11 : q11EdgeS004G027082P05AtanArgument = q11EdgeS004G027082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082P05AtanMagnitude = q11EdgeS004G027082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G027082P05AtanMagnitude = N3.frac (3273175605277227036613) (2664861017575000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2664861017575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2664861017574999999999 rfl
  have hInt5 : (1 : Int) * 2664861017575000000000 < (3273175605277227036613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608314587702227036612 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G027082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3273175605277227036613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3273175605277227036613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2664861017575000000000 * (3273175605277227036613 : Int) = (2664861017575000000000 : Int) * 1 * (3273175605277227036613 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G027082P05AtanMagnitude) = N3.frac (2664861017575000000000) (3273175605277227036613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G027082P05AtanReduced = N3.frac (2664861017575000000000) (3273175605277227036613) := rfl
  have hInt14 : (3273175605277227036613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3273175605277227036613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2664861017575000000000 : Int) * 3273175605277227036613 = (2664861017575000000000 : Int) * 3273175605277227036613 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G027082P05AtanMagnitude) = q11EdgeS004G027082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G027082P05AtanIndex_exact : atIdx q11EdgeS004G027082P05AtanReduced = q11EdgeS004G027082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G027082P05AtanReduced = N3.frac (2664861017575000000000) (3273175605277227036613) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3273175605277227036613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3273175605277227036612 rfl
  have hInt12 : (1 : Int) * 3273175605277227036613 ≤ (2664861017575000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18045712535322772963387 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3273175605277227036613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3273175605277227036612 rfl
  have hInt24 : (3 : Int) * 3273175605277227036613 ≤ (2664861017575000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11499361324768318890161 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (3273175605277227036613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3273175605277227036612 rfl
  have hInt36 : (5 : Int) * 3273175605277227036613 ≤ (2664861017575000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4953010114213864816935 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G027082P05AtanIndex]
theorem q11EdgeS004G027082P05AtanRatio_exact : (q11EdgeS004G027082P05AtanReduced - (q11EdgeS004G027082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082P05AtanReduced * ((q11EdgeS004G027082P05AtanIndex : Rat) / 4)) = q11EdgeS004G027082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G027082P05AtanReduced = N3.frac (2664861017575000000000) (3273175605277227036613) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G027082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G027082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G027082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3273175605277227036613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13092702421108908146452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2664861017575000000000 : Int) * 4 - (3 : Int) * 3273175605277227036613) * (13092702421108908146452 : Int) = (839917254468318890161 : Int) * 3273175605277227036613 * 4 := rfl
  have hBridge16 : (q11EdgeS004G027082P05AtanReduced - ((q11EdgeS004G027082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (839917254468318890161) (13092702421108908146452) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3273175605277227036613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3273175605277227036613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2664861017575000000000 : Int) * (3 : Int) * (3273175605277227036613 : Int) = (1998645763181250000000 : Int) * 3273175605277227036613 * 4 := rfl
  have hBridge22 : (q11EdgeS004G027082P05AtanReduced * ((q11EdgeS004G027082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1998645763181250000000) (3273175605277227036613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3273175605277227036613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3273175605277227036613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3273175605277227036613 + (1998645763181250000000 : Int) * 1) * (3273175605277227036613 : Int) = (5271821368458477036613 : Int) * 1 * 3273175605277227036613 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082P05AtanReduced * ((q11EdgeS004G027082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5271821368458477036613) (3273175605277227036613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13092702421108908146452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3273175605277227036613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21087285473833908146452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5271821368458477036613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (839917254468318890161 : Int) * 3273175605277227036613 * (21087285473833908146452 : Int) = (839917254468318890161 : Int) * 13092702421108908146452 * (5271821368458477036613 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P05AtanReduced - ((q11EdgeS004G027082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P05AtanReduced * ((q11EdgeS004G027082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (839917254468318890161) (21087285473833908146452) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082P05AtanRatio = N3.frac (839917254468318890161) (21087285473833908146452) := rfl
  have hInt35 : (21087285473833908146452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21087285473833908146452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (839917254468318890161 : Int) * 21087285473833908146452 = (839917254468318890161 : Int) * 21087285473833908146452 := rfl
  have hBridge38 : ((q11EdgeS004G027082P05AtanReduced - ((q11EdgeS004G027082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P05AtanReduced * ((q11EdgeS004G027082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082P05AtanDown_exact : rdn q11EdgeS004G027082P05AtanRatio = q11EdgeS004G027082P05AtanDown := by
  have hBridge1 : q11EdgeS004G027082P05AtanRatio = N3.frac (839917254468318890161) (21087285473833908146452) := rfl
  have hInt2 : 0 < (21087285473833908146452 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43794104689 : Int) * 21087285473833908146452 ≤ (839917254468318890161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9698968779442028798508 rfl
  have hInt4 : (839917254468318890161 : Int) * 1099511627776 < ((43794104689 : Int)+1) * 21087285473833908146452 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11388316694391879347943 rfl
  have hBridge5 : (rdn q11EdgeS004G027082P05AtanRatio) = N3.frac (43794104689) 1099511627776 := root129_rdn_cert (43794104689 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P05AtanDown = N3.frac (43794104689) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43794104689 : Int) * 1099511627776 = (43794104689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082P05AtanRatio) = q11EdgeS004G027082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082P05AtanUp_exact : rup q11EdgeS004G027082P05AtanRatio = q11EdgeS004G027082P05AtanUp := by
  have hBridge1 : q11EdgeS004G027082P05AtanRatio = N3.frac (839917254468318890161) (21087285473833908146452) := rfl
  have hInt2 : 0 < (21087285473833908146452 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43794104690 : Int)-1) * 21087285473833908146452 < (839917254468318890161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9698968779442028798507 rfl
  have hInt4 : (839917254468318890161 : Int) * 1099511627776 ≤ (43794104690 : Int) * 21087285473833908146452 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11388316694391879347944 rfl
  have hBridge5 : (rup q11EdgeS004G027082P05AtanRatio) = N3.frac (43794104690) 1099511627776 := root129_rup_cert (43794104690 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P05AtanUp = N3.frac (21897052345) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43794104690 : Int) * 549755813888 = (21897052345 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082P05AtanRatio) = q11EdgeS004G027082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082P05AtanH0 : Rat := ((8942768684185820805102569804832842741434601063868775398745791618690083916845352280013842265442017776345251114802786760228773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G027082P05AtanH1 : Rat := ((2464719330704394896216228432414072908785706701924670620887273372956583676067801889594684100239645627 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G027082P05AtanH2 : Rat := ((1223039216742506097633048524335395278216178884485878490347087507145683262693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G027082P05AtanH3 : Rat := ((144510359529669846147816552375414301044072314815615 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G027082P05AtanH4 : Rat := ((13280922703311321095687447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G027082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P05AtanP1 : Rat := ((1917923605511091786721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G027082P05AtanP2 : Rat := ((3678430956576666029408877712863664151931841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G027082P05AtanP3 : Rat := ((7054949562861133619931516168647521665509270321896526820500883361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G027082P05AtanP4 : Rat := ((13530854302301526284034988029906563863321706106784987845761316823387730134132309649281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G027082P05AtanP5 : Rat := ((25951144869115411588903455119443030547387487358666362061162524990529363873393163863927556303670455162997601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G027082P05AtanP6 : Rat := ((49772313334514500354260200039367859153736906035660570689439652370299311598192446605927729596897980969957480895907368181326656321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G027082P05AtanH6_exact : hsum (-q11EdgeS004G027082P05AtanDown ^ 2) 6 0 = q11EdgeS004G027082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G027082P05AtanDown = N3.frac (43794104689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43794104689 : Int) * (43794104689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1917923605511091786721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P05AtanDown ^ 2) = (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) := pow_two q11EdgeS004G027082P05AtanDown
  have hBridge8 : (q11EdgeS004G027082P05AtanDown ^ 2) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P05AtanDown ^ 2)) = N3.frac (-1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082P05AtanH5_exact : hsum (-q11EdgeS004G027082P05AtanDown ^ 2) 5 1 = q11EdgeS004G027082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G027082P05AtanDown = N3.frac (43794104689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43794104689 : Int) * (43794104689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1917923605511091786721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P05AtanDown ^ 2) = (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) := pow_two q11EdgeS004G027082P05AtanDown
  have hBridge8 : (q11EdgeS004G027082P05AtanDown ^ 2) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P05AtanDown ^ 2)) = N3.frac (-1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1917923605511091786721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH6)) = q11EdgeS004G027082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P05AtanDown ^ 2) 5 0 q11EdgeS004G027082P05AtanH6 q11EdgeS004G027082P05AtanH5 q11EdgeS004G027082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7a958bcdece7ece4 : q11EdgeS004G027082P05AtanH4 = N3.frac (13280922703311321095687447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P05AtanH4_exact : hsum (-q11EdgeS004G027082P05AtanDown ^ 2) 4 2 = q11EdgeS004G027082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G027082P05AtanDown = N3.frac (43794104689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43794104689 : Int) * (43794104689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1917923605511091786721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P05AtanDown ^ 2) = (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) := pow_two q11EdgeS004G027082P05AtanDown
  have hBridge8 : (q11EdgeS004G027082P05AtanDown ^ 2) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P05AtanDown ^ 2)) = N3.frac (-1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P05AtanH4 = N3.frac (13280922703311321095687447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a958bcdece7ece4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1917923605511091786721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1917923605511091786721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH5) = N3.frac (-1917923605511091786721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1917923605511091786721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280922703311321095687447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH5)) = N3.frac (13280922703311321095687447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280922703311321095687447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280922703311321095687447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH5)) = q11EdgeS004G027082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P05AtanDown ^ 2) 4 1 q11EdgeS004G027082P05AtanH5 q11EdgeS004G027082P05AtanH4 q11EdgeS004G027082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3301b10a2d89f432 : q11EdgeS004G027082P05AtanH3 = N3.frac (144510359529669846147816552375414301044072314815615) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P05AtanH3_exact : hsum (-q11EdgeS004G027082P05AtanDown ^ 2) 3 3 = q11EdgeS004G027082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G027082P05AtanDown = N3.frac (43794104689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43794104689 : Int) * (43794104689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1917923605511091786721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P05AtanDown ^ 2) = (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) := pow_two q11EdgeS004G027082P05AtanDown
  have hBridge8 : (q11EdgeS004G027082P05AtanDown ^ 2) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P05AtanDown ^ 2)) = N3.frac (-1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P05AtanH3 = N3.frac (144510359529669846147816552375414301044072314815615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3301b10a2d89f432
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P05AtanH4 = N3.frac (13280922703311321095687447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a958bcdece7ece4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1917923605511091786721 : Int) * (13280922703311321095687447 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-25471795155648964906892294785388271695000991287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH4) = N3.frac (-25471795155648964906892294785388271695000991287) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-25471795155648964906892294785388271695000991287 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144510359529669846147816552375414301044072314815615 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH4)) = N3.frac (144510359529669846147816552375414301044072314815615) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144510359529669846147816552375414301044072314815615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144510359529669846147816552375414301044072314815615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH4)) = q11EdgeS004G027082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P05AtanDown ^ 2) 3 2 q11EdgeS004G027082P05AtanH4 q11EdgeS004G027082P05AtanH3 q11EdgeS004G027082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_82de5d48714628de : q11EdgeS004G027082P05AtanH2 = N3.frac (1223039216742506097633048524335395278216178884485878490347087507145683262693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P05AtanH2_exact : hsum (-q11EdgeS004G027082P05AtanDown ^ 2) 2 4 = q11EdgeS004G027082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G027082P05AtanDown = N3.frac (43794104689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43794104689 : Int) * (43794104689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1917923605511091786721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P05AtanDown ^ 2) = (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) := pow_two q11EdgeS004G027082P05AtanDown
  have hBridge8 : (q11EdgeS004G027082P05AtanDown ^ 2) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P05AtanDown ^ 2)) = N3.frac (-1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P05AtanH2 = N3.frac (1223039216742506097633048524335395278216178884485878490347087507145683262693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82de5d48714628de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P05AtanH3 = N3.frac (144510359529669846147816552375414301044072314815615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3301b10a2d89f432
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1917923605511091786721 : Int) * (144510359529669846147816552375414301044072314815615 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-277159829782848553635328735889450650453491209785089526237118070020448415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH3) = N3.frac (-277159829782848553635328735889450650453491209785089526237118070020448415) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-277159829782848553635328735889450650453491209785089526237118070020448415 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223039216742506097633048524335395278216178884485878490347087507145683262693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH3)) = N3.frac (1223039216742506097633048524335395278216178884485878490347087507145683262693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223039216742506097633048524335395278216178884485878490347087507145683262693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223039216742506097633048524335395278216178884485878490347087507145683262693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH3)) = q11EdgeS004G027082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P05AtanDown ^ 2) 2 3 q11EdgeS004G027082P05AtanH3 q11EdgeS004G027082P05AtanH2 q11EdgeS004G027082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_498311ba0a0d606f : q11EdgeS004G027082P05AtanH1 = N3.frac (2464719330704394896216228432414072908785706701924670620887273372956583676067801889594684100239645627) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P05AtanH1_exact : hsum (-q11EdgeS004G027082P05AtanDown ^ 2) 1 5 = q11EdgeS004G027082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G027082P05AtanDown = N3.frac (43794104689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43794104689 : Int) * (43794104689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1917923605511091786721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P05AtanDown ^ 2) = (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) := pow_two q11EdgeS004G027082P05AtanDown
  have hBridge8 : (q11EdgeS004G027082P05AtanDown ^ 2) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P05AtanDown ^ 2)) = N3.frac (-1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P05AtanH1 = N3.frac (2464719330704394896216228432414072908785706701924670620887273372956583676067801889594684100239645627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_498311ba0a0d606f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P05AtanH2 = N3.frac (1223039216742506097633048524335395278216178884485878490347087507145683262693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82de5d48714628de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1917923605511091786721 : Int) * (1223039216742506097633048524335395278216178884485878490347087507145683262693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2345695784256248950021638211759783580417021397263328401559684078080107208837945681837110172099653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH2) = N3.frac (-2345695784256248950021638211759783580417021397263328401559684078080107208837945681837110172099653) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2345695784256248950021638211759783580417021397263328401559684078080107208837945681837110172099653 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464719330704394896216228432414072908785706701924670620887273372956583676067801889594684100239645627 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH2)) = N3.frac (2464719330704394896216228432414072908785706701924670620887273372956583676067801889594684100239645627) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464719330704394896216228432414072908785706701924670620887273372956583676067801889594684100239645627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464719330704394896216228432414072908785706701924670620887273372956583676067801889594684100239645627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH2)) = q11EdgeS004G027082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P05AtanDown ^ 2) 1 4 q11EdgeS004G027082P05AtanH2 q11EdgeS004G027082P05AtanH1 q11EdgeS004G027082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_675ca3c036729013 : q11EdgeS004G027082P05AtanH0 = N3.frac (8942768684185820805102569804832842741434601063868775398745791618690083916845352280013842265442017776345251114802786760228773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P05AtanH0_exact : hsum (-q11EdgeS004G027082P05AtanDown ^ 2) 0 6 = q11EdgeS004G027082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G027082P05AtanDown = N3.frac (43794104689) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43794104689 : Int) * (43794104689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1917923605511091786721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P05AtanDown ^ 2) = (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) := pow_two q11EdgeS004G027082P05AtanDown
  have hBridge8 : (q11EdgeS004G027082P05AtanDown ^ 2) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P05AtanDown ^ 2)) = N3.frac (-1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P05AtanH0 = N3.frac (8942768684185820805102569804832842741434601063868775398745791618690083916845352280013842265442017776345251114802786760228773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_675ca3c036729013
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P05AtanH1 = N3.frac (2464719330704394896216228432414072908785706701924670620887273372956583676067801889594684100239645627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_498311ba0a0d606f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1917923605511091786721 : Int) * (2464719330704394896216228432414072908785706701924670620887273372956583676067801889594684100239645627 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4727143385317458055190126157593403117829508284484073212443051723260093443002459377878883673659809580153376082783304319067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH1) = N3.frac (-4727143385317458055190126157593403117829508284484073212443051723260093443002459377878883673659809580153376082783304319067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4727143385317458055190126157593403117829508284484073212443051723260093443002459377878883673659809580153376082783304319067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942768684185820805102569804832842741434601063868775398745791618690083916845352280013842265442017776345251114802786760228773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH1)) = N3.frac (8942768684185820805102569804832842741434601063868775398745791618690083916845352280013842265442017776345251114802786760228773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942768684185820805102569804832842741434601063868775398745791618690083916845352280013842265442017776345251114802786760228773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942768684185820805102569804832842741434601063868775398745791618690083916845352280013842265442017776345251114802786760228773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P05AtanDown ^ 2)) * q11EdgeS004G027082P05AtanH1)) = q11EdgeS004G027082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P05AtanDown ^ 2) 0 5 q11EdgeS004G027082P05AtanH1 q11EdgeS004G027082P05AtanH0 q11EdgeS004G027082P05AtanH1_exact hBridge33
theorem q11EdgeS004G027082P05AtanP0_exact : (q11EdgeS004G027082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G027082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_195f659723e0ecdc : q11EdgeS004G027082P05AtanP1 = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P05AtanP1_exact : (q11EdgeS004G027082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G027082P05AtanP1 = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_195f659723e0ecdc
  have hBridge2 : q11EdgeS004G027082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P05AtanDown = N3.frac (43794104689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43794104689 : Int) * (43794104689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1917923605511091786721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P05AtanDown ^ 2) = (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) := pow_two q11EdgeS004G027082P05AtanDown
  have hBridge10 : (q11EdgeS004G027082P05AtanDown ^ 2) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1917923605511091786721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1917923605511091786721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P05AtanP0 * (q11EdgeS004G027082P05AtanDown ^ 2)) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1917923605511091786721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1917923605511091786721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P05AtanP0 * (q11EdgeS004G027082P05AtanDown ^ 2)) = q11EdgeS004G027082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P05AtanDown ^ 2) 0 q11EdgeS004G027082P05AtanP0 q11EdgeS004G027082P05AtanP1 q11EdgeS004G027082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_75f09cb5ad37af39 : q11EdgeS004G027082P05AtanP2 = N3.frac (3678430956576666029408877712863664151931841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P05AtanP2_exact : (q11EdgeS004G027082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G027082P05AtanP2 = N3.frac (3678430956576666029408877712863664151931841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75f09cb5ad37af39
  have hBridge2 : q11EdgeS004G027082P05AtanP1 = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_195f659723e0ecdc
  have hBridge3 : q11EdgeS004G027082P05AtanDown = N3.frac (43794104689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43794104689 : Int) * (43794104689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1917923605511091786721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P05AtanDown ^ 2) = (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) := pow_two q11EdgeS004G027082P05AtanDown
  have hBridge10 : (q11EdgeS004G027082P05AtanDown ^ 2) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1917923605511091786721 : Int) * (1917923605511091786721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3678430956576666029408877712863664151931841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P05AtanP1 * (q11EdgeS004G027082P05AtanDown ^ 2)) = N3.frac (3678430956576666029408877712863664151931841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3678430956576666029408877712863664151931841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3678430956576666029408877712863664151931841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P05AtanP1 * (q11EdgeS004G027082P05AtanDown ^ 2)) = q11EdgeS004G027082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P05AtanDown ^ 2) 1 q11EdgeS004G027082P05AtanP1 q11EdgeS004G027082P05AtanP2 q11EdgeS004G027082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_391a2d4c22d80832 : q11EdgeS004G027082P05AtanP3 = N3.frac (7054949562861133619931516168647521665509270321896526820500883361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P05AtanP3_exact : (q11EdgeS004G027082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G027082P05AtanP3 = N3.frac (7054949562861133619931516168647521665509270321896526820500883361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_391a2d4c22d80832
  have hBridge2 : q11EdgeS004G027082P05AtanP2 = N3.frac (3678430956576666029408877712863664151931841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75f09cb5ad37af39
  have hBridge3 : q11EdgeS004G027082P05AtanDown = N3.frac (43794104689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43794104689 : Int) * (43794104689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1917923605511091786721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P05AtanDown ^ 2) = (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) := pow_two q11EdgeS004G027082P05AtanDown
  have hBridge10 : (q11EdgeS004G027082P05AtanDown ^ 2) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3678430956576666029408877712863664151931841 : Int) * (1917923605511091786721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7054949562861133619931516168647521665509270321896526820500883361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P05AtanP2 * (q11EdgeS004G027082P05AtanDown ^ 2)) = N3.frac (7054949562861133619931516168647521665509270321896526820500883361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7054949562861133619931516168647521665509270321896526820500883361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7054949562861133619931516168647521665509270321896526820500883361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P05AtanP2 * (q11EdgeS004G027082P05AtanDown ^ 2)) = q11EdgeS004G027082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P05AtanDown ^ 2) 2 q11EdgeS004G027082P05AtanP2 q11EdgeS004G027082P05AtanP3 q11EdgeS004G027082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aa341bb0fdcf6449 : q11EdgeS004G027082P05AtanP4 = N3.frac (13530854302301526284034988029906563863321706106784987845761316823387730134132309649281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P05AtanP4_exact : (q11EdgeS004G027082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G027082P05AtanP4 = N3.frac (13530854302301526284034988029906563863321706106784987845761316823387730134132309649281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa341bb0fdcf6449
  have hBridge2 : q11EdgeS004G027082P05AtanP3 = N3.frac (7054949562861133619931516168647521665509270321896526820500883361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_391a2d4c22d80832
  have hBridge3 : q11EdgeS004G027082P05AtanDown = N3.frac (43794104689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43794104689 : Int) * (43794104689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1917923605511091786721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P05AtanDown ^ 2) = (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) := pow_two q11EdgeS004G027082P05AtanDown
  have hBridge10 : (q11EdgeS004G027082P05AtanDown ^ 2) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7054949562861133619931516168647521665509270321896526820500883361 : Int) * (1917923605511091786721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13530854302301526284034988029906563863321706106784987845761316823387730134132309649281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P05AtanP3 * (q11EdgeS004G027082P05AtanDown ^ 2)) = N3.frac (13530854302301526284034988029906563863321706106784987845761316823387730134132309649281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13530854302301526284034988029906563863321706106784987845761316823387730134132309649281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13530854302301526284034988029906563863321706106784987845761316823387730134132309649281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P05AtanP3 * (q11EdgeS004G027082P05AtanDown ^ 2)) = q11EdgeS004G027082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P05AtanDown ^ 2) 3 q11EdgeS004G027082P05AtanP3 q11EdgeS004G027082P05AtanP4 q11EdgeS004G027082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ccbe4f37b9bec13e : q11EdgeS004G027082P05AtanP5 = N3.frac (25951144869115411588903455119443030547387487358666362061162524990529363873393163863927556303670455162997601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P05AtanP5_exact : (q11EdgeS004G027082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G027082P05AtanP5 = N3.frac (25951144869115411588903455119443030547387487358666362061162524990529363873393163863927556303670455162997601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ccbe4f37b9bec13e
  have hBridge2 : q11EdgeS004G027082P05AtanP4 = N3.frac (13530854302301526284034988029906563863321706106784987845761316823387730134132309649281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa341bb0fdcf6449
  have hBridge3 : q11EdgeS004G027082P05AtanDown = N3.frac (43794104689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43794104689 : Int) * (43794104689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1917923605511091786721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P05AtanDown ^ 2) = (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) := pow_two q11EdgeS004G027082P05AtanDown
  have hBridge10 : (q11EdgeS004G027082P05AtanDown ^ 2) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13530854302301526284034988029906563863321706106784987845761316823387730134132309649281 : Int) * (1917923605511091786721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (25951144869115411588903455119443030547387487358666362061162524990529363873393163863927556303670455162997601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P05AtanP4 * (q11EdgeS004G027082P05AtanDown ^ 2)) = N3.frac (25951144869115411588903455119443030547387487358666362061162524990529363873393163863927556303670455162997601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25951144869115411588903455119443030547387487358666362061162524990529363873393163863927556303670455162997601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (25951144869115411588903455119443030547387487358666362061162524990529363873393163863927556303670455162997601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P05AtanP4 * (q11EdgeS004G027082P05AtanDown ^ 2)) = q11EdgeS004G027082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P05AtanDown ^ 2) 4 q11EdgeS004G027082P05AtanP4 q11EdgeS004G027082P05AtanP5 q11EdgeS004G027082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_db0cb34c28afb774 : q11EdgeS004G027082P05AtanP6 = N3.frac (49772313334514500354260200039367859153736906035660570689439652370299311598192446605927729596897980969957480895907368181326656321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P05AtanP6_exact : (q11EdgeS004G027082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G027082P05AtanP6 = N3.frac (49772313334514500354260200039367859153736906035660570689439652370299311598192446605927729596897980969957480895907368181326656321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_db0cb34c28afb774
  have hBridge2 : q11EdgeS004G027082P05AtanP5 = N3.frac (25951144869115411588903455119443030547387487358666362061162524990529363873393163863927556303670455162997601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ccbe4f37b9bec13e
  have hBridge3 : q11EdgeS004G027082P05AtanDown = N3.frac (43794104689) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43794104689 : Int) * (43794104689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1917923605511091786721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P05AtanDown ^ 2) = (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanDown) := pow_two q11EdgeS004G027082P05AtanDown
  have hBridge10 : (q11EdgeS004G027082P05AtanDown ^ 2) = N3.frac (1917923605511091786721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25951144869115411588903455119443030547387487358666362061162524990529363873393163863927556303670455162997601 : Int) * (1917923605511091786721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (49772313334514500354260200039367859153736906035660570689439652370299311598192446605927729596897980969957480895907368181326656321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P05AtanP5 * (q11EdgeS004G027082P05AtanDown ^ 2)) = N3.frac (49772313334514500354260200039367859153736906035660570689439652370299311598192446605927729596897980969957480895907368181326656321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49772313334514500354260200039367859153736906035660570689439652370299311598192446605927729596897980969957480895907368181326656321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (49772313334514500354260200039367859153736906035660570689439652370299311598192446605927729596897980969957480895907368181326656321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P05AtanP5 * (q11EdgeS004G027082P05AtanDown ^ 2)) = q11EdgeS004G027082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P05AtanDown ^ 2) 5 q11EdgeS004G027082P05AtanP5 q11EdgeS004G027082P05AtanP6 q11EdgeS004G027082P05AtanP5_exact hBridge19
def q11EdgeS004G027082P05AtanSeries : QI := ⟨((6155036815753817850209678473761601019336173512158686857257706090017582191844675974442091686372398243912596648169141506140672066473456477079819832789608508769351 : Rat) / (45045 * 2 ^ 520)), ((6155036815894437028764218276267275295687988286955327020556737504334550667387639790000127500254109767440350749297049171632796265683989552036139127870639642688441 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G027082P05AtanShifted : QI := ⟨((10075406175583665769595634994071417103844040907444455170686050000790835527608223678734172853253601740642319310663974158203530015750096118096853311621764468943066283239160638359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10075406175597076259508540897678400854536169530981895550976556580272384415969777883562200789257266256324700411379106420977673268636281545055076690285376334180241146916394013801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G027082P05AtanPositive : QI := ⟨((13085966802863420670464427730186997602393263282950031006911225746400232738214923769046405158442621095161976414618746673432555946823450550352027081693238609963243772815751998359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13085966802876831160451058573760322208352763971434270989107531646363786553297615403712378267875809893506715965988289112586130045052898949009555556017405178965462228255617094761 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G027082P05AtanValue : QI := ⟨((243950226799 : Rat) / 274877906944), ((487900453599 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2339c151da0efa78 : q11EdgeS004G027082P05AtanSeries.lo = N3.frac (6155036815753817850209678473761601019336173512158686857257706090017582191844675974442091686372398243912596648169141506140672066473456477079819832789608508769351) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c36293359f6c8b60 : q11EdgeS004G027082P05AtanSeries.hi = N3.frac (6155036815894437028764218276267275295687988286955327020556737504334550667387639790000127500254109767440350749297049171632796265683989552036139127870639642688441) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P05AtanSeries_exact : atser q11EdgeS004G027082P05AtanRatio = q11EdgeS004G027082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082P05AtanRatio q11EdgeS004G027082P05AtanDown q11EdgeS004G027082P05AtanUp q11EdgeS004G027082P05AtanH0 q11EdgeS004G027082P05AtanP6 q11EdgeS004G027082P05AtanSeries
    q11EdgeS004G027082P05AtanDown_exact q11EdgeS004G027082P05AtanUp_exact q11EdgeS004G027082P05AtanH0_exact q11EdgeS004G027082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P05AtanDown = N3.frac (43794104689) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082P05AtanUp = N3.frac (21897052345) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G027082P05AtanH0 = N3.frac (8942768684185820805102569804832842741434601063868775398745791618690083916845352280013842265442017776345251114802786760228773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_675ca3c036729013
  have hBridge7 : q11EdgeS004G027082P05AtanP6 = N3.frac (49772313334514500354260200039367859153736906035660570689439652370299311598192446605927729596897980969957480895907368181326656321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_db0cb34c28afb774
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (43794104689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43794104689 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G027082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (43794104689 : Int) * (8942768684185820805102569804832842741434601063868775398745791618690083916845352280013842265442017776345251114802786760228773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (391640547964744615068056207415779813163860677038019925170900917447092304100520528374011050541900653356662915129667200966402026352016597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanH0) = N3.frac (391640547964744615068056207415779813163860677038019925170900917447092304100520528374011050541900653356662915129667200966402026352016597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43794104689 : Int) * (49772313334514500354260200039367859153736906035660570689439652370299311598192446605927729596897980969957480895907368181326656321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2179733900785438705502998787670157945160561008488675000042805042652655046395871909829041717934633948251047682234084793779487121828197589169 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanP6) = N3.frac (2179733900785438705502998787670157945160561008488675000042805042652655046395871909829041717934633948251047682234084793779487121828197589169) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2179733900785438705502998787670157945160561008488675000042805042652655046395871909829041717934633948251047682234084793779487121828197589169 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2179733900785438705502998787670157945160561008488675000042805042652655046395871909829041717934633948251047682234084793779487121828197589169 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanP6) / (13 : Rat)) = N3.frac (2179733900785438705502998787670157945160561008488675000042805042652655046395871909829041717934633948251047682234084793779487121828197589169) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((391640547964744615068056207415779813163860677038019925170900917447092304100520528374011050541900653356662915129667200966402026352016597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2179733900785438705502998787670157945160561008488675000042805042652655046395871909829041717934633948251047682234084793779487121828197589169 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6155036815753817850209678473761601019336173512158686857257706090017582191844675974442091686372398243912596648169141506140672066473456477079819832789608508769351 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanH0) - ((q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanP6) / (13 : Rat))) = N3.frac (6155036815753817850209678473761601019336173512158686857257706090017582191844675974442091686372398243912596648169141506140672066473456477079819832789608508769351) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((391640547964744615068056207415779813163860677038019925170900917447092304100520528374011050541900653356662915129667200966402026352016597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2179733900785438705502998787670157945160561008488675000042805042652655046395871909829041717934633948251047682234084793779487121828197589169 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6155036815753817865315234406204691248471955110712881417220393878844099942141314920024991157895790579027855753456154767520432504355664097971665587059017801710521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanH0) + ((q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanP6) / (13 : Rat))) = N3.frac (6155036815753817865315234406204691248471955110712881417220393878844099942141314920024991157895790579027855753456154767520432504355664097971665587059017801710521) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21897052345 : Int) * 1099511627776 - (43794104689 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G027082P05AtanUp - q11EdgeS004G027082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6155036815753817865315234406204691248471955110712881417220393878844099942141314920024991157895790579027855753456154767520432504355664097971665587059017801710521 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6155036815894437028764218276267275295687988286955327020556737504334550667387639790000127500254109767440350749297049171632796265683989552036139127870639642688441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanH0) + ((q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P05AtanUp - q11EdgeS004G027082P05AtanDown)) = N3.frac (6155036815894437028764218276267275295687988286955327020556737504334550667387639790000127500254109767440350749297049171632796265683989552036139127870639642688441) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G027082P05AtanSeries.lo = N3.frac (6155036815753817850209678473761601019336173512158686857257706090017582191844675974442091686372398243912596648169141506140672066473456477079819832789608508769351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2339c151da0efa78
  have hBridge52 : q11EdgeS004G027082P05AtanSeries.hi = N3.frac (6155036815894437028764218276267275295687988286955327020556737504334550667387639790000127500254109767440350749297049171632796265683989552036139127870639642688441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c36293359f6c8b60
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6155036815753817850209678473761601019336173512158686857257706090017582191844675974442091686372398243912596648169141506140672066473456477079819832789608508769351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6155036815753817850209678473761601019336173512158686857257706090017582191844675974442091686372398243912596648169141506140672066473456477079819832789608508769351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanH0) - ((q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanP6) / (13 : Rat))) = q11EdgeS004G027082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6155036815894437028764218276267275295687988286955327020556737504334550667387639790000127500254109767440350749297049171632796265683989552036139127870639642688441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6155036815894437028764218276267275295687988286955327020556737504334550667387639790000127500254109767440350749297049171632796265683989552036139127870639642688441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanH0) + ((q11EdgeS004G027082P05AtanDown * q11EdgeS004G027082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P05AtanUp - q11EdgeS004G027082P05AtanDown)) = q11EdgeS004G027082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_50083017a205ffc0 : q11EdgeS004G027082P05AtanShifted.lo = N3.frac (10075406175583665769595634994071417103844040907444455170686050000790835527608223678734172853253601740642319310663974158203530015750096118096853311621764468943066283239160638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f55440eea01d29ad : q11EdgeS004G027082P05AtanShifted.hi = N3.frac (10075406175597076259508540897678400854536169530981895550976556580272384415969777883562200789257266256324700411379106420977673268636281545055076690285376334180241146916394013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P05AtanShifted_exact : atanS q11EdgeS004G027082P05AtanReduced = q11EdgeS004G027082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082P05AtanReduced q11EdgeS004G027082P05AtanRatio q11EdgeS004G027082P05AtanIndex q11EdgeS004G027082P05AtanSeries q11EdgeS004G027082P05AtanShifted
    q11EdgeS004G027082P05AtanIndex_exact q11EdgeS004G027082P05AtanRatio_exact q11EdgeS004G027082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G027082P05AtanSeries.lo = N3.frac (6155036815753817850209678473761601019336173512158686857257706090017582191844675974442091686372398243912596648169141506140672066473456477079819832789608508769351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2339c151da0efa78
  have hBridge9 : q11EdgeS004G027082P05AtanSeries.hi = N3.frac (6155036815894437028764218276267275295687988286955327020556737504334550667387639790000127500254109767440350749297049171632796265683989552036139127870639642688441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c36293359f6c8b60
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6155036815753817850209678473761601019336173512158686857257706090017582191844675974442091686372398243912596648169141506140672066473456477079819832789608508769351 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10075406175583665769595634994071417103844040907444455170686050000790835527608223678734172853253601740642319310663974158203530015750096118096853311621764468943066283239160638359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G027082P05AtanSeries.lo) = N3.frac (10075406175583665769595634994071417103844040907444455170686050000790835527608223678734172853253601740642319310663974158203530015750096118096853311621764468943066283239160638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6155036815894437028764218276267275295687988286955327020556737504334550667387639790000127500254109767440350749297049171632796265683989552036139127870639642688441 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10075406175597076259508540897678400854536169530981895550976556580272384415969777883562200789257266256324700411379106420977673268636281545055076690285376334180241146916394013801 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G027082P05AtanSeries.hi) = N3.frac (10075406175597076259508540897678400854536169530981895550976556580272384415969777883562200789257266256324700411379106420977673268636281545055076690285376334180241146916394013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G027082P05AtanShifted.lo = N3.frac (10075406175583665769595634994071417103844040907444455170686050000790835527608223678734172853253601740642319310663974158203530015750096118096853311621764468943066283239160638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50083017a205ffc0
  have hBridge21 : q11EdgeS004G027082P05AtanShifted.hi = N3.frac (10075406175597076259508540897678400854536169530981895550976556580272384415969777883562200789257266256324700411379106420977673268636281545055076690285376334180241146916394013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f55440eea01d29ad
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10075406175583665769595634994071417103844040907444455170686050000790835527608223678734172853253601740642319310663974158203530015750096118096853311621764468943066283239160638359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10075406175583665769595634994071417103844040907444455170686050000790835527608223678734172853253601740642319310663974158203530015750096118096853311621764468943066283239160638359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G027082P05AtanSeries.lo) = q11EdgeS004G027082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10075406175597076259508540897678400854536169530981895550976556580272384415969777883562200789257266256324700411379106420977673268636281545055076690285376334180241146916394013801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10075406175597076259508540897678400854536169530981895550976556580272384415969777883562200789257266256324700411379106420977673268636281545055076690285376334180241146916394013801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G027082P05AtanSeries.hi) = q11EdgeS004G027082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G027082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4336123d7d847cf5 : q11EdgeS004G027082P05AtanPositive.lo = N3.frac (13085966802863420670464427730186997602393263282950031006911225746400232738214923769046405158442621095161976414618746673432555946823450550352027081693238609963243772815751998359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cce1e6cca5a251a6 : q11EdgeS004G027082P05AtanPositive.hi = N3.frac (13085966802876831160451058573760322208352763971434270989107531646363786553297615403712378267875809893506715965988289112586130045052898949009555556017405178965462228255617094761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P05AtanPositive_exact : atanP q11EdgeS004G027082P05AtanMagnitude = q11EdgeS004G027082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082P05AtanMagnitude q11EdgeS004G027082P05AtanReduced q11EdgeS004G027082P05AtanShifted q11EdgeS004G027082P05AtanPositive
    q11EdgeS004G027082P05AtanReduced_exact q11EdgeS004G027082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P05AtanMagnitude = N3.frac (3273175605277227036613) (2664861017575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2664861017575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2664861017574999999999 rfl
  have hInt7 : (1 : Int) * 2664861017575000000000 < (3273175605277227036613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608314587702227036612 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G027082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G027082P05AtanShifted.lo = N3.frac (10075406175583665769595634994071417103844040907444455170686050000790835527608223678734172853253601740642319310663974158203530015750096118096853311621764468943066283239160638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50083017a205ffc0
  have hBridge24 : q11EdgeS004G027082P05AtanShifted.hi = N3.frac (10075406175597076259508540897678400854536169530981895550976556580272384415969777883562200789257266256324700411379106420977673268636281545055076690285376334180241146916394013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f55440eea01d29ad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10075406175597076259508540897678400854536169530981895550976556580272384415969777883562200789257266256324700411379106420977673268636281545055076690285376334180241146916394013801 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13085966802863420670464427730186997602393263282950031006911225746400232738214923769046405158442621095161976414618746673432555946823450550352027081693238609963243772815751998359 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082P05AtanShifted.hi) = N3.frac (13085966802863420670464427730186997602393263282950031006911225746400232738214923769046405158442621095161976414618746673432555946823450550352027081693238609963243772815751998359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10075406175583665769595634994071417103844040907444455170686050000790835527608223678734172853253601740642319310663974158203530015750096118096853311621764468943066283239160638359 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13085966802876831160451058573760322208352763971434270989107531646363786553297615403712378267875809893506715965988289112586130045052898949009555556017405178965462228255617094761 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082P05AtanShifted.lo) = N3.frac (13085966802876831160451058573760322208352763971434270989107531646363786553297615403712378267875809893506715965988289112586130045052898949009555556017405178965462228255617094761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G027082P05AtanPositive.lo = N3.frac (13085966802863420670464427730186997602393263282950031006911225746400232738214923769046405158442621095161976414618746673432555946823450550352027081693238609963243772815751998359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4336123d7d847cf5
  have hBridge46 : q11EdgeS004G027082P05AtanPositive.hi = N3.frac (13085966802876831160451058573760322208352763971434270989107531646363786553297615403712378267875809893506715965988289112586130045052898949009555556017405178965462228255617094761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cce1e6cca5a251a6
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13085966802863420670464427730186997602393263282950031006911225746400232738214923769046405158442621095161976414618746673432555946823450550352027081693238609963243772815751998359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13085966802863420670464427730186997602393263282950031006911225746400232738214923769046405158442621095161976414618746673432555946823450550352027081693238609963243772815751998359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082P05AtanShifted.hi) = q11EdgeS004G027082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13085966802876831160451058573760322208352763971434270989107531646363786553297615403712378267875809893506715965988289112586130045052898949009555556017405178965462228255617094761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13085966802876831160451058573760322208352763971434270989107531646363786553297615403712378267875809893506715965988289112586130045052898949009555556017405178965462228255617094761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082P05AtanShifted.lo) = q11EdgeS004G027082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G027082P05AtanValue_exact : atanI q11EdgeS004G027082P05AtanArgument = q11EdgeS004G027082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082P05AtanArgument q11EdgeS004G027082P05AtanMagnitude q11EdgeS004G027082P05AtanPositive q11EdgeS004G027082P05AtanValue
    q11EdgeS004G027082P05AtanMagnitude_exact q11EdgeS004G027082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P05AtanArgument = N3.frac (3273175605277227036613) (2664861017575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2664861017575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2664861017574999999999 rfl
  have hInt7 : (0 : Int) * 2664861017575000000000 ≤ (3273175605277227036613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3273175605277227036613 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G027082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P05AtanPositive.lo = N3.frac (13085966802863420670464427730186997602393263282950031006911225746400232738214923769046405158442621095161976414618746673432555946823450550352027081693238609963243772815751998359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4336123d7d847cf5
  have hBridge10 : q11EdgeS004G027082P05AtanPositive.hi = N3.frac (13085966802876831160451058573760322208352763971434270989107531646363786553297615403712378267875809893506715965988289112586130045052898949009555556017405178965462228255617094761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cce1e6cca5a251a6
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (975800907196 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (13085966802863420670464427730186997602393263282950031006911225746400232738214923769046405158442621095161976414618746673432555946823450550352027081693238609963243772815751998359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13849304297748996731242063379500653560771962193152977380180570972066595311863957138359511568942565998542475155457468773072449803685611521306513290912126545743018649228970819584 rfl
  have hInt13 : (13085966802863420670464427730186997602393263282950031006911225746400232738214923769046405158442621095161976414618746673432555946823450550352027081693238609963243772815751998359 : Int) * 1099511627776 < ((975800907196 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 895683695519174322232349609859266820387901903248007964046914995522439374040899394112178561939469277343693913195125566788569328425329231702205061614217646256981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G027082P05AtanPositive.lo) = N3.frac (975800907196) 1099511627776 := root129_rdn_cert (975800907196 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((975800907198 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (13085966802876831160451058573760322208352763971434270989107531646363786553297615403712378267875809893506715965988289112586130045052898949009555556017405178965462228255617094761 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13849305978955052973081816300705125507111499043633551678912759299822739901001504197817417824414529255749883468864566825703559018110376729532000716576020449577612876039151681535 rfl
  have hInt17 : (13085966802876831160451058573760322208352763971434270989107531646363786553297615403712378267875809893506715965988289112586130045052898949009555556017405178965462228255617094761 : Int) * 1099511627776 ≤ (975800907198 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 895682014313118080392596688654794874048365052767433665314726667766294784903352334654272306467506020136285599788027514157460114000564023476717635950323742422387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G027082P05AtanPositive.hi) = N3.frac (975800907198) 1099511627776 := root129_rup_cert (975800907198 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G027082P05AtanValue.lo = N3.frac (243950226799) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G027082P05AtanValue.hi = N3.frac (487900453599) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (975800907196 : Int) * 274877906944 = (243950226799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G027082P05AtanPositive.lo) = q11EdgeS004G027082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (975800907198 : Int) * 549755813888 = (487900453599 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G027082P05AtanPositive.hi) = q11EdgeS004G027082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G027082P05 : EV := ⟨⟨((59354742967 : Rat) / 1099511627776), ((59354742971 : Rat) / 1099511627776)⟩, ⟨((11256830255 : Rat) / 34359738368), ((360218568161 : Rat) / 1099511627776)⟩, ⟨((243950226799 : Rat) / 274877906944), ((487900453599 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G027082P05AtU_exact : edge q11EdgeS004G027082P05U q11EdgeS004G027082Y = q11EdgeS004G027082P05 := by
  refine q11Edge082_exact q11EdgeS004G027082P05U q11EdgeS004G027082Y q11EdgeS004G027082P05LogArgument q11EdgeS004G027082P05AtanArgument q11EdgeS004G027082P05LogValue q11EdgeS004G027082P05AtanValue q11EdgeS004G027082P05
    q11EdgeS004G027082P05LogArgument_exact q11EdgeS004G027082P05AtanArgument_exact q11EdgeS004G027082P05LogValue_exact q11EdgeS004G027082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P05U = N3.frac (3273175605277227036613) (3041674204762751622500) := rfl
  have hBridge5 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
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
  have hInt17 : 0 < (3041674204762751622500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3041674204762751622499 rfl
  have hInt18 : (0 : Int) * 3041674204762751622500 ≤ (3273175605277227036613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3273175605277227036613 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G027082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082P05LogValue.lo = N3.frac (11256830255) (17179869184) := rfl
  have hBridge25 : q11EdgeS004G027082P05LogValue.hi = N3.frac (360218568161) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (11256830255 : Int) * (34359738368 : Int) = (11256830255 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P05LogValue.lo) = N3.frac (11256830255) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (360218568161 : Int) * (1099511627776 : Int) = (360218568161 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P05LogValue.hi) = N3.frac (360218568161) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082P05AtanValue.lo = N3.frac (243950226799) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G027082P05AtanValue.hi = N3.frac (487900453599) (549755813888) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((11256830255 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-23102908113 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P05LogValue.lo) - (1 : Rat)) = N3.frac (-23102908113) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (104511129876342605260867502080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3273175605277227036613 : Int) * (-23102908113 : Int) * (104511129876342605260867502080000 : Int) = (-75619875246432934118309425741269 : Int) * 3041674204762751622500 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS004G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P05LogValue.lo) - (1 : Rat))) = N3.frac (-75619875246432934118309425741269) (104511129876342605260867502080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2612778246908565131521687552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (243950226799 : Int) * (2612778246908565131521687552 : Int) = (2031542030078859921851328125 : Int) * 1216669681905100649 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082P05AtanValue.lo) = N3.frac (2031542030078859921851328125) (2612778246908565131521687552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (104511129876342605260867502080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2612778246908565131521687552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (104511129876342605260867502080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-75619875246432934118309425741269 : Int) * 2612778246908565131521687552 + (2031542030078859921851328125 : Int) * 104511129876342605260867502080000) * (104511129876342605260867502080000 : Int) = (5641805956721462755743699258731 : Int) * 104511129876342605260867502080000 * 2612778246908565131521687552 := rfl
  have hBridge57 : ((q11EdgeS004G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P05AtanValue.lo)) = N3.frac (5641805956721462755743699258731) (104511129876342605260867502080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((360218568161 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-739293059615 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P05LogValue.hi) - (1 : Rat)) = N3.frac (-739293059615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3041674204762751622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (668871231208592673669552013312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3273175605277227036613 : Int) * (-739293059615 : Int) * (668871231208592673669552013312000 : Int) = (-483967201576516143236124879336799 : Int) * 3041674204762751622500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P05LogValue.hi) - (1 : Rat))) = N3.frac (-483967201576516143236124879336799) (668871231208592673669552013312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (487900453599 : Int) * (5225556493817130263043375104 : Int) = (4063084060166047534382578125 : Int) * 1216669681905100649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082P05AtanValue.hi) = N3.frac (4063084060166047534382578125) (5225556493817130263043375104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (668871231208592673669552013312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (39345366541681921980561883136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-483967201576516143236124879336799 : Int) * 5225556493817130263043375104 + (4063084060166047534382578125 : Int) * 668871231208592673669552013312000) * (39345366541681921980561883136000 : Int) = (2123974007337525950873242391953 : Int) * 668871231208592673669552013312000 * 5225556493817130263043375104 := rfl
  have hBridge77 : ((q11EdgeS004G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P05AtanValue.hi)) = N3.frac (2123974007337525950873242391953) (39345366541681921980561883136000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (104511129876342605260867502080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (59354742967 : Int) * 104511129876342605260867502080000 ≤ (5641805956721462755743699258731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70078693513580896021388518752256 rfl
  have hInt80 : (5641805956721462755743699258731 : Int) * 1099511627776 < ((59354742967 : Int)+1) * 104511129876342605260867502080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34432436362761709239478983327743 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P05AtanValue.lo))) = N3.frac (59354742967) 1099511627776 := root129_rdn_cert (59354742967 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (39345366541681921980561883136000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((59354742971 : Int)-1) * 39345366541681921980561883136000 < (2123974007337525950873242391953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19628655441437041302793279766527 rfl
  have hInt84 : (2123974007337525950873242391953 : Int) * 1099511627776 ≤ (59354742971 : Int) * 39345366541681921980561883136000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19716711100244880677768603369472 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P05AtanValue.hi))) = N3.frac (59354742971) 1099511627776 := root129_rup_cert (59354742971 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082P05.g.lo = N3.frac (59354742967) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (59354742967 : Int) * 1099511627776 = (59354742967 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P05AtanValue.lo))) = q11EdgeS004G027082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082P05.g.hi = N3.frac (59354742971) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (59354742971 : Int) * 1099511627776 = (59354742971 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P05AtanValue.hi))) = q11EdgeS004G027082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082P05.l.lo = N3.frac (11256830255) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (11256830255 : Int) * 34359738368 = (11256830255 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P05LogValue.lo) = q11EdgeS004G027082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082P05.l.hi = N3.frac (360218568161) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (360218568161 : Int) * 1099511627776 = (360218568161 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P05LogValue.hi) = q11EdgeS004G027082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082P05.a.lo = N3.frac (243950226799) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (243950226799 : Int) * 274877906944 = (243950226799 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G027082P05AtanValue.lo = q11EdgeS004G027082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082P05.a.hi = N3.frac (487900453599) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (487900453599 : Int) * 549755813888 = (487900453599 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G027082P05AtanValue.hi = q11EdgeS004G027082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082P05_exact : edge (q11EdgeS004G027082X - pinnedEdge 5) q11EdgeS004G027082Y = q11EdgeS004G027082P05 := by
  rw [q11EdgeS004G027082P05U_exact]
  exact q11EdgeS004G027082P05AtU_exact

end Li2Lean.P0.Q11Data
end
