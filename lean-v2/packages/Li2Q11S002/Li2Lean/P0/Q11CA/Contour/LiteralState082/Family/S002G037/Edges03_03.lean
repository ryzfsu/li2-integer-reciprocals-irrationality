/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G037.Coordinates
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
def q11EdgeS002G037082P03U : Rat := ((2218837106032088397831 : Rat) / 1260207551558193501250)
def q11EdgeS002G037082P03LogArgument : Rat := ((4990149879512756266441461349447360525504561 : Rat) / 1588123073004296931700335862337733751562500)
def q11EdgeS002G037082P03AtanArgument : Rat := ((2218837106032088397831 : Rat) / 258673107237500000000)
theorem q11EdgeS002G037082P03U_exact : q11EdgeS002G037082X - pinnedEdge 3 = q11EdgeS002G037082P03U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260207551558193501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025867303023837344449 : Int) * 32 - (20 : Int) * 5040830206232774005000) * (1260207551558193501250 : Int) = (2218837106032088397831 : Int) * 5040830206232774005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G037082X - pinnedEdge 3) = N3.frac (2218837106032088397831) (1260207551558193501250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082P03U = N3.frac (2218837106032088397831) (1260207551558193501250) := rfl
  have hInt9 : (1260207551558193501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260207551558193501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2218837106032088397831 : Int) * 1260207551558193501250 = (2218837106032088397831 : Int) * 1260207551558193501250 := rfl
  have hBridge12 : (q11EdgeS002G037082X - pinnedEdge 3) = q11EdgeS002G037082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G037082P03LogArgument_exact : q11EdgeS002G037082P03U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082P03LogArgument := by
  have hBridge1 : q11EdgeS002G037082P03U = N3.frac (2218837106032088397831) (1260207551558193501250) := rfl
  have hInt2 : (1260207551558193501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260207551558193501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1588123073004296931700335862337733751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218837106032088397831 : Int) * (2218837106032088397831 : Int) * (1588123073004296931700335862337733751562500 : Int) = (4923238103104853091560055099447360525504561 : Int) * 1260207551558193501250 * 1260207551558193501250 := rfl
  have hBridge6 : (q11EdgeS002G037082P03U * q11EdgeS002G037082P03U) = N3.frac (4923238103104853091560055099447360525504561) (1588123073004296931700335862337733751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P03U ^ 2) = (q11EdgeS002G037082P03U * q11EdgeS002G037082P03U) := pow_two q11EdgeS002G037082P03U
  have hBridge8 : (q11EdgeS002G037082P03U ^ 2) = N3.frac (4923238103104853091560055099447360525504561) (1588123073004296931700335862337733751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt10 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206938485790000000 : Int) * (206938485790000000 : Int) * (1016398766722750036288214951896149601 : Int) = (42823536901058031924100000000000000 : Int) * 1008166041246554801 * 1008166041246554801 := rfl
  have hBridge14 : (q11EdgeS002G037082Y * q11EdgeS002G037082Y) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G037082Y ^ 2) = (q11EdgeS002G037082Y * q11EdgeS002G037082Y) := pow_two q11EdgeS002G037082Y
  have hBridge16 : (q11EdgeS002G037082Y ^ 2) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := hBridge15.trans hBridge14
  have hInt17 : (1588123073004296931700335862337733751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1588123073004296931700335862337733751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4923238103104853091560055099447360525504561 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 1588123073004296931700335862337733751562500) * (1588123073004296931700335862337733751562500 : Int) = (4990149879512756266441461349447360525504561 : Int) * 1588123073004296931700335862337733751562500 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082P03U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (4990149879512756266441461349447360525504561) (1588123073004296931700335862337733751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082P03LogArgument = N3.frac (4990149879512756266441461349447360525504561) (1588123073004296931700335862337733751562500) := rfl
  have hInt23 : (1588123073004296931700335862337733751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1588123073004296931700335862337733751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4990149879512756266441461349447360525504561 : Int) * 1588123073004296931700335862337733751562500 = (4990149879512756266441461349447360525504561 : Int) * 1588123073004296931700335862337733751562500 := rfl
  have hBridge26 : ((q11EdgeS002G037082P03U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082P03AtanArgument_exact : q11EdgeS002G037082P03U / q11EdgeS002G037082Y = q11EdgeS002G037082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G037082P03U = N3.frac (2218837106032088397831) (1260207551558193501250) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (1260207551558193501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (258673107237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2218837106032088397831 : Int) * 1008166041246554801 * (258673107237500000000 : Int) = (2218837106032088397831 : Int) * 1260207551558193501250 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082P03U / q11EdgeS002G037082Y) = N3.frac (2218837106032088397831) (258673107237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082P03AtanArgument = N3.frac (2218837106032088397831) (258673107237500000000) := rfl
  have hInt10 : (258673107237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (258673107237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2218837106032088397831 : Int) * 258673107237500000000 = (2218837106032088397831 : Int) * 258673107237500000000 := rfl
  have hBridge13 : (q11EdgeS002G037082P03U / q11EdgeS002G037082Y) = q11EdgeS002G037082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082P03LogK : Int := 2
def q11EdgeS002G037082P03LogDown : Rat := ((53982039299 : Rat) / 68719476736)
def q11EdgeS002G037082P03LogUp : Rat := ((863712628785 : Rat) / 1099511627776)
def q11EdgeS002G037082P03LogY : Rat := ((-14737437437 : Rat) / 122701516035)
theorem q11EdgeS002G037082P03LogK_exact : logRed q11EdgeS002G037082P03LogArgument = q11EdgeS002G037082P03LogK := by
  have hBridge1 : q11EdgeS002G037082P03LogArgument = N3.frac (4990149879512756266441461349447360525504561) (1588123073004296931700335862337733751562500) := rfl
  have hInt2 : (1588123073004296931700335862337733751562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (386660395061341464625957784202908235520541 : Int) * 4990149879512756266441461349447360525504561 + (-1214952012615515524353788833871962699305763 : Int) * 1588123073004296931700335862337733751562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082P03LogArgument.num = (4990149879512756266441461349447360525504561 : Int) ∧ q11EdgeS002G037082P03LogArgument.den = (1588123073004296931700335862337733751562500 : Nat) := N3.canonical hInt2 (386660395061341464625957784202908235520541) (-1214952012615515524353788833871962699305763) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4990149879512756266441461349447360525504561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4990149879512756266441461349447360525504561 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4990149879512756266441461349447360525504561 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1588123073004296931700335862337733751562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1588123073004296931700335862337733751562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1588123073004296931700335862337733751562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1588123073004296931700335862337733751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3176246146008593863400671724675467503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4990149879512756266441461349447360525504561 : Int) * 1 * (3176246146008593863400671724675467503125000 : Int) = (4990149879512756266441461349447360525504561 : Int) * 1588123073004296931700335862337733751562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G037082P03LogArgument / pow2z (1 : Int)) = N3.frac (4990149879512756266441461349447360525504561) (3176246146008593863400671724675467503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3176246146008593863400671724675467503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3176246146008593863400671724675467503124999 rfl
  have hInt41 : (4 : Int) * 3176246146008593863400671724675467503125000 < (4990149879512756266441461349447360525504561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2265465054503893345721697149640211564013682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G037082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G037082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4990149879512756266441461349447360525504561 : Int) - (Nat.log2 1588123073004296931700335862337733751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G037082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G037082P03LogDown_exact : rdn (q11EdgeS002G037082P03LogArgument / pow2z q11EdgeS002G037082P03LogK) = q11EdgeS002G037082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G037082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P03LogArgument = N3.frac (4990149879512756266441461349447360525504561) (1588123073004296931700335862337733751562500) := rfl
  have hInt10 : (1588123073004296931700335862337733751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4990149879512756266441461349447360525504561 : Int) * 1 * (6352492292017187726801343449350935006250000 : Int) = (4990149879512756266441461349447360525504561 : Int) * 1588123073004296931700335862337733751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P03LogArgument / pow2z q11EdgeS002G037082P03LogK) = N3.frac (4990149879512756266441461349447360525504561) (6352492292017187726801343449350935006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6352492292017187726801343449350935006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (863712628784 : Int) * 6352492292017187726801343449350935006250000 ≤ (4990149879512756266441461349447360525504561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1018326644985968965322696627729658922286336 rfl
  have hInt18 : (4990149879512756266441461349447360525504561 : Int) * 1099511627776 < ((863712628784 : Int)+1) * 6352492292017187726801343449350935006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5334165647031218761478646821621276083963663 rfl
  have hBridge19 : (rdn (q11EdgeS002G037082P03LogArgument / pow2z q11EdgeS002G037082P03LogK)) = N3.frac (863712628784) 1099511627776 := root129_rdn_cert (863712628784 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P03LogDown = N3.frac (53982039299) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (863712628784 : Int) * 68719476736 = (53982039299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G037082P03LogArgument / pow2z q11EdgeS002G037082P03LogK)) = q11EdgeS002G037082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P03LogUp_exact : rup (q11EdgeS002G037082P03LogArgument / pow2z q11EdgeS002G037082P03LogK) = q11EdgeS002G037082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G037082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P03LogArgument = N3.frac (4990149879512756266441461349447360525504561) (1588123073004296931700335862337733751562500) := rfl
  have hInt10 : (1588123073004296931700335862337733751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4990149879512756266441461349447360525504561 : Int) * 1 * (6352492292017187726801343449350935006250000 : Int) = (4990149879512756266441461349447360525504561 : Int) * 1588123073004296931700335862337733751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P03LogArgument / pow2z q11EdgeS002G037082P03LogK) = N3.frac (4990149879512756266441461349447360525504561) (6352492292017187726801343449350935006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6352492292017187726801343449350935006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((863712628785 : Int)-1) * 6352492292017187726801343449350935006250000 < (4990149879512756266441461349447360525504561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1018326644985968965322696627729658922286335 rfl
  have hInt18 : (4990149879512756266441461349447360525504561 : Int) * 1099511627776 ≤ (863712628785 : Int) * 6352492292017187726801343449350935006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5334165647031218761478646821621276083963664 rfl
  have hBridge19 : (rup (q11EdgeS002G037082P03LogArgument / pow2z q11EdgeS002G037082P03LogK)) = N3.frac (863712628785) 1099511627776 := root129_rup_cert (863712628785 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P03LogUp = N3.frac (863712628785) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (863712628785 : Int) * 1099511627776 = (863712628785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G037082P03LogArgument / pow2z q11EdgeS002G037082P03LogK)) = q11EdgeS002G037082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P03LogY_exact : logCoordinate q11EdgeS002G037082P03LogDown = q11EdgeS002G037082P03LogY := by
  have hBridge1 : q11EdgeS002G037082P03LogDown = N3.frac (53982039299) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((53982039299 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-14737437437 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082P03LogDown - (1 : Rat)) = N3.frac (-14737437437) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((53982039299 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (122701516035 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082P03LogDown + (1 : Rat)) = N3.frac (122701516035) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-14737437437 : Int) * 68719476736 * (122701516035 : Int) = (-14737437437 : Int) * 68719476736 * (122701516035 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082P03LogDown - (1 : Rat)) / (q11EdgeS002G037082P03LogDown + (1 : Rat))) = N3.frac (-14737437437) (122701516035) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082P03LogDown = ((q11EdgeS002G037082P03LogDown - (1 : Rat)) / (q11EdgeS002G037082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082P03LogDown = N3.frac (-14737437437) (122701516035) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082P03LogY = N3.frac (-14737437437) (122701516035) := rfl
  have hInt23 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-14737437437 : Int) * 122701516035 = (-14737437437 : Int) * 122701516035 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082P03LogDown = q11EdgeS002G037082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082P03LogH0 : Rat := ((316686644053064123408113645224228986916534031168135197359504086645778355548378793462514081651381940297585866412 : Rat) / 315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625)
def q11EdgeS002G037082P03LogH1 : Rat := ((7038641083368514317327384490044346646847057692001759812159343686809915009172596302850523 : Rat) / 20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625)
def q11EdgeS002G037082P03LogH2 : Rat := ((280970644680951100636666370668544297142688551209523142898389066592 : Rat) / 1390363931990953526167077023691829798340818194298750566330516515625)
def q11EdgeS002G037082P03LogH3 : Rat := ((13342376573437166209625207750328708785696243 : Rat) / 92348242710784232466914329053815342501870625)
def q11EdgeS002G037082P03LogH4 : Rat := ((2068728530494399820916 : Rat) / 18401364712240109259275)
def q11EdgeS002G037082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P03LogP1 : Rat := ((217192062209489128969 : Rat) / 15055662037287362121225)
def q11EdgeS002G037082P03LogP2 : Rat := ((47172391886810595818607783312190315002961 : Rat) / 226672959381015843327880625859364931595500625)
def q11EdgeS002G037082P03LogP3 : Rat := ((10245469073250567197044276584343862300237278585110032545877209 : Rat) / 3412711469432340473319189058152673141382008295096933208265813265625)
def q11EdgeS002G037082P03LogP4 : Rat := ((2225234556322834124229695716245969663013515800826474718343878072574016045438767521 : Rat) / 51380630514547658411195290191484409049022198037121608770541819881920718381784744375390625)
def q11EdgeS002G037082P03LogP5 : Rat := ((483303282187573930081201466494377943979629397912583229057432782719694816167000801765815635399177415849 : Rat) / 773569408289763803943215044671528069873897175173630325759072018306713044038245264859783423403259762687978515625)
def q11EdgeS002G037082P03LogP6 : Rat := ((104969636530933836265113649433340859717168868348230087313735109965247489661236542411500316167232890631690750103303305629681 : Rat) / 11646599573595044544805488277943731591063460517024258089518233612463463292847477503236658415111274667894280247952631442182226806640625)
theorem q11EdgeS002G037082P03LogH6_exact : hsum (q11EdgeS002G037082P03LogY ^ 2) 6 0 = q11EdgeS002G037082P03LogH6 := by
  have hBridge1 : q11EdgeS002G037082P03LogY = N3.frac (-14737437437) (122701516035) := rfl
  have hInt2 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14737437437 : Int) * (-14737437437 : Int) * (15055662037287362121225 : Int) = (217192062209489128969 : Int) * 122701516035 * 122701516035 := rfl
  have hBridge6 : (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) = N3.frac (217192062209489128969) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P03LogY ^ 2) = (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) := pow_two q11EdgeS002G037082P03LogY
  have hBridge8 : (q11EdgeS002G037082P03LogY ^ 2) = N3.frac (217192062209489128969) (15055662037287362121225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082P03LogH5_exact : hsum (q11EdgeS002G037082P03LogY ^ 2) 5 1 = q11EdgeS002G037082P03LogH5 := by
  have hBridge1 : q11EdgeS002G037082P03LogY = N3.frac (-14737437437) (122701516035) := rfl
  have hInt2 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14737437437 : Int) * (-14737437437 : Int) * (15055662037287362121225 : Int) = (217192062209489128969 : Int) * 122701516035 * 122701516035 := rfl
  have hBridge6 : (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) = N3.frac (217192062209489128969) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P03LogY ^ 2) = (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) := pow_two q11EdgeS002G037082P03LogY
  have hBridge8 : (q11EdgeS002G037082P03LogY ^ 2) = N3.frac (217192062209489128969) (15055662037287362121225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217192062209489128969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15055662037287362121225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH6)) = q11EdgeS002G037082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P03LogY ^ 2) 5 0 q11EdgeS002G037082P03LogH6 q11EdgeS002G037082P03LogH5 q11EdgeS002G037082P03LogH6_exact hBridge32
theorem q11EdgeS002G037082P03LogH4_exact : hsum (q11EdgeS002G037082P03LogY ^ 2) 4 2 = q11EdgeS002G037082P03LogH4 := by
  have hBridge1 : q11EdgeS002G037082P03LogY = N3.frac (-14737437437) (122701516035) := rfl
  have hInt2 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14737437437 : Int) * (-14737437437 : Int) * (15055662037287362121225 : Int) = (217192062209489128969 : Int) * 122701516035 * 122701516035 := rfl
  have hBridge6 : (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) = N3.frac (217192062209489128969) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P03LogY ^ 2) = (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) := pow_two q11EdgeS002G037082P03LogY
  have hBridge8 : (q11EdgeS002G037082P03LogY ^ 2) = N3.frac (217192062209489128969) (15055662037287362121225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P03LogH4 = N3.frac (2068728530494399820916) (18401364712240109259275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165612282410160983333475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217192062209489128969 : Int) * (1 : Int) * (165612282410160983333475 : Int) = (217192062209489128969 : Int) * 15055662037287362121225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH5) = N3.frac (217192062209489128969) (165612282410160983333475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165612282410160983333475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18401364712240109259275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165612282410160983333475 + (217192062209489128969 : Int) * 9) * (18401364712240109259275 : Int) = (2068728530494399820916 : Int) * 9 * 165612282410160983333475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH5)) = N3.frac (2068728530494399820916) (18401364712240109259275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18401364712240109259275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18401364712240109259275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2068728530494399820916 : Int) * 18401364712240109259275 = (2068728530494399820916 : Int) * 18401364712240109259275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH5)) = q11EdgeS002G037082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P03LogY ^ 2) 4 1 q11EdgeS002G037082P03LogH5 q11EdgeS002G037082P03LogH4 q11EdgeS002G037082P03LogH5_exact hBridge32
theorem q11EdgeS002G037082P03LogH3_exact : hsum (q11EdgeS002G037082P03LogY ^ 2) 3 3 = q11EdgeS002G037082P03LogH3 := by
  have hBridge1 : q11EdgeS002G037082P03LogY = N3.frac (-14737437437) (122701516035) := rfl
  have hInt2 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14737437437 : Int) * (-14737437437 : Int) * (15055662037287362121225 : Int) = (217192062209489128969 : Int) * 122701516035 * 122701516035 := rfl
  have hBridge6 : (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) = N3.frac (217192062209489128969) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P03LogY ^ 2) = (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) := pow_two q11EdgeS002G037082P03LogY
  have hBridge8 : (q11EdgeS002G037082P03LogY ^ 2) = N3.frac (217192062209489128969) (15055662037287362121225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P03LogH3 = N3.frac (13342376573437166209625207750328708785696243) (92348242710784232466914329053815342501870625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P03LogH4 = N3.frac (2068728530494399820916) (18401364712240109259275) := rfl
  have hInt19 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18401364712240109259275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92348242710784232466914329053815342501870625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217192062209489128969 : Int) * (2068728530494399820916 : Int) * (92348242710784232466914329053815342501870625 : Int) = (149770471896561571494589314069374142571868 : Int) * 15055662037287362121225 * 18401364712240109259275 := rfl
  have hBridge23 : ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH4) = N3.frac (149770471896561571494589314069374142571868) (92348242710784232466914329053815342501870625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92348242710784232466914329053815342501870625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92348242710784232466914329053815342501870625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92348242710784232466914329053815342501870625 + (149770471896561571494589314069374142571868 : Int) * 7) * (92348242710784232466914329053815342501870625 : Int) = (13342376573437166209625207750328708785696243 : Int) * 7 * 92348242710784232466914329053815342501870625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH4)) = N3.frac (13342376573437166209625207750328708785696243) (92348242710784232466914329053815342501870625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92348242710784232466914329053815342501870625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92348242710784232466914329053815342501870625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13342376573437166209625207750328708785696243 : Int) * 92348242710784232466914329053815342501870625 = (13342376573437166209625207750328708785696243 : Int) * 92348242710784232466914329053815342501870625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH4)) = q11EdgeS002G037082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P03LogY ^ 2) 3 2 q11EdgeS002G037082P03LogH4 q11EdgeS002G037082P03LogH3 q11EdgeS002G037082P03LogH4_exact hBridge32
theorem q11EdgeS002G037082P03LogH2_exact : hsum (q11EdgeS002G037082P03LogY ^ 2) 2 4 = q11EdgeS002G037082P03LogH2 := by
  have hBridge1 : q11EdgeS002G037082P03LogY = N3.frac (-14737437437) (122701516035) := rfl
  have hInt2 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14737437437 : Int) * (-14737437437 : Int) * (15055662037287362121225 : Int) = (217192062209489128969 : Int) * 122701516035 * 122701516035 := rfl
  have hBridge6 : (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) = N3.frac (217192062209489128969) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P03LogY ^ 2) = (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) := pow_two q11EdgeS002G037082P03LogY
  have hBridge8 : (q11EdgeS002G037082P03LogY ^ 2) = N3.frac (217192062209489128969) (15055662037287362121225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P03LogH2 = N3.frac (280970644680951100636666370668544297142688551209523142898389066592) (1390363931990953526167077023691829798340818194298750566330516515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P03LogH3 = N3.frac (13342376573437166209625207750328708785696243) (92348242710784232466914329053815342501870625) := rfl
  have hInt19 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92348242710784232466914329053815342501870625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1390363931990953526167077023691829798340818194298750566330516515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217192062209489128969 : Int) * (13342376573437166209625207750328708785696243 : Int) * (1390363931990953526167077023691829798340818194298750566330516515625 : Int) = (2897858282760395403250965930178337474524912349773029632285763467 : Int) * 15055662037287362121225 * 92348242710784232466914329053815342501870625 := rfl
  have hBridge23 : ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH3) = N3.frac (2897858282760395403250965930178337474524912349773029632285763467) (1390363931990953526167077023691829798340818194298750566330516515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1390363931990953526167077023691829798340818194298750566330516515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1390363931990953526167077023691829798340818194298750566330516515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1390363931990953526167077023691829798340818194298750566330516515625 + (2897858282760395403250965930178337474524912349773029632285763467 : Int) * 5) * (1390363931990953526167077023691829798340818194298750566330516515625 : Int) = (280970644680951100636666370668544297142688551209523142898389066592 : Int) * 5 * 1390363931990953526167077023691829798340818194298750566330516515625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH3)) = N3.frac (280970644680951100636666370668544297142688551209523142898389066592) (1390363931990953526167077023691829798340818194298750566330516515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1390363931990953526167077023691829798340818194298750566330516515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1390363931990953526167077023691829798340818194298750566330516515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280970644680951100636666370668544297142688551209523142898389066592 : Int) * 1390363931990953526167077023691829798340818194298750566330516515625 = (280970644680951100636666370668544297142688551209523142898389066592 : Int) * 1390363931990953526167077023691829798340818194298750566330516515625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH3)) = q11EdgeS002G037082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P03LogY ^ 2) 2 3 q11EdgeS002G037082P03LogH3 q11EdgeS002G037082P03LogH2 q11EdgeS002G037082P03LogH3_exact hBridge32
theorem q11EdgeS002G037082P03LogH1_exact : hsum (q11EdgeS002G037082P03LogY ^ 2) 1 5 = q11EdgeS002G037082P03LogH1 := by
  have hBridge1 : q11EdgeS002G037082P03LogY = N3.frac (-14737437437) (122701516035) := rfl
  have hInt2 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14737437437 : Int) * (-14737437437 : Int) * (15055662037287362121225 : Int) = (217192062209489128969 : Int) * 122701516035 * 122701516035 := rfl
  have hBridge6 : (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) = N3.frac (217192062209489128969) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P03LogY ^ 2) = (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) := pow_two q11EdgeS002G037082P03LogY
  have hBridge8 : (q11EdgeS002G037082P03LogY ^ 2) = N3.frac (217192062209489128969) (15055662037287362121225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P03LogH1 = N3.frac (7038641083368514317327384490044346646847057692001759812159343686809915009172596302850523) (20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P03LogH2 = N3.frac (280970644680951100636666370668544297142688551209523142898389066592) (1390363931990953526167077023691829798340818194298750566330516515625) := rfl
  have hInt19 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1390363931990953526167077023691829798340818194298750566330516515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217192062209489128969 : Int) * (280970644680951100636666370668544297142688551209523142898389066592 : Int) * (20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625 : Int) = (61024593738585397288517920830414553769969069676603065542553332475002636337631017303648 : Int) * 15055662037287362121225 * 1390363931990953526167077023691829798340818194298750566330516515625 := rfl
  have hBridge23 : ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH2) = N3.frac (61024593738585397288517920830414553769969069676603065542553332475002636337631017303648) (20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625 + (61024593738585397288517920830414553769969069676603065542553332475002636337631017303648 : Int) * 3) * (20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625 : Int) = (7038641083368514317327384490044346646847057692001759812159343686809915009172596302850523 : Int) * 3 * 20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH2)) = N3.frac (7038641083368514317327384490044346646847057692001759812159343686809915009172596302850523) (20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7038641083368514317327384490044346646847057692001759812159343686809915009172596302850523 : Int) * 20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625 = (7038641083368514317327384490044346646847057692001759812159343686809915009172596302850523 : Int) * 20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH2)) = q11EdgeS002G037082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P03LogY ^ 2) 1 4 q11EdgeS002G037082P03LogH2 q11EdgeS002G037082P03LogH1 q11EdgeS002G037082P03LogH2_exact hBridge32
theorem q11EdgeS002G037082P03LogH0_exact : hsum (q11EdgeS002G037082P03LogY ^ 2) 0 6 = q11EdgeS002G037082P03LogH0 := by
  have hBridge1 : q11EdgeS002G037082P03LogY = N3.frac (-14737437437) (122701516035) := rfl
  have hInt2 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14737437437 : Int) * (-14737437437 : Int) * (15055662037287362121225 : Int) = (217192062209489128969 : Int) * 122701516035 * 122701516035 := rfl
  have hBridge6 : (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) = N3.frac (217192062209489128969) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P03LogY ^ 2) = (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) := pow_two q11EdgeS002G037082P03LogY
  have hBridge8 : (q11EdgeS002G037082P03LogY ^ 2) = N3.frac (217192062209489128969) (15055662037287362121225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P03LogH0 = N3.frac (316686644053064123408113645224228986916534031168135197359504086645778355548378793462514081651381940297585866412) (315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P03LogH1 = N3.frac (7038641083368514317327384490044346646847057692001759812159343686809915009172596302850523) (20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625) := rfl
  have hInt19 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (217192062209489128969 : Int) * (7038641083368514317327384490044346646847057692001759812159343686809915009172596302850523 : Int) * (315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625 : Int) = (1528736972049240320137145543236069560501848689989509087289560668969337606871463334454168413016851795076100787 : Int) * 15055662037287362121225 * 20932849468889786760116599707641796279231265866975470239850371063004737118504895856640625 := rfl
  have hBridge23 : ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH1) = N3.frac (1528736972049240320137145543236069560501848689989509087289560668969337606871463334454168413016851795076100787) (315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625 + (1528736972049240320137145543236069560501848689989509087289560668969337606871463334454168413016851795076100787 : Int) * 1) * (315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625 : Int) = (316686644053064123408113645224228986916534031168135197359504086645778355548378793462514081651381940297585866412 : Int) * 1 * 315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH1)) = N3.frac (316686644053064123408113645224228986916534031168135197359504086645778355548378793462514081651381940297585866412) (315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (316686644053064123408113645224228986916534031168135197359504086645778355548378793462514081651381940297585866412 : Int) * 315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625 = (316686644053064123408113645224228986916534031168135197359504086645778355548378793462514081651381940297585866412 : Int) * 315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P03LogY ^ 2) * q11EdgeS002G037082P03LogH1)) = q11EdgeS002G037082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P03LogY ^ 2) 0 5 q11EdgeS002G037082P03LogH1 q11EdgeS002G037082P03LogH0 q11EdgeS002G037082P03LogH1_exact hBridge32
theorem q11EdgeS002G037082P03LogP0_exact : (q11EdgeS002G037082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P03LogP0 := by
  have hBridge1 : q11EdgeS002G037082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082P03LogP1_exact : (q11EdgeS002G037082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P03LogP1 := by
  have hBridge1 : q11EdgeS002G037082P03LogP1 = N3.frac (217192062209489128969) (15055662037287362121225) := rfl
  have hBridge2 : q11EdgeS002G037082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P03LogY = N3.frac (-14737437437) (122701516035) := rfl
  have hInt4 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14737437437 : Int) * (-14737437437 : Int) * (15055662037287362121225 : Int) = (217192062209489128969 : Int) * 122701516035 * 122701516035 := rfl
  have hBridge8 : (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) = N3.frac (217192062209489128969) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P03LogY ^ 2) = (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) := pow_two q11EdgeS002G037082P03LogY
  have hBridge10 : (q11EdgeS002G037082P03LogY ^ 2) = N3.frac (217192062209489128969) (15055662037287362121225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (217192062209489128969 : Int) * (15055662037287362121225 : Int) = (217192062209489128969 : Int) * 1 * 15055662037287362121225 := rfl
  have hBridge15 : (q11EdgeS002G037082P03LogP0 * (q11EdgeS002G037082P03LogY ^ 2)) = N3.frac (217192062209489128969) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217192062209489128969 : Int) * 15055662037287362121225 = (217192062209489128969 : Int) * 15055662037287362121225 := rfl
  have hBridge19 : (q11EdgeS002G037082P03LogP0 * (q11EdgeS002G037082P03LogY ^ 2)) = q11EdgeS002G037082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P03LogY ^ 2) 0 q11EdgeS002G037082P03LogP0 q11EdgeS002G037082P03LogP1 q11EdgeS002G037082P03LogP0_exact hBridge19
theorem q11EdgeS002G037082P03LogP2_exact : (q11EdgeS002G037082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P03LogP2 := by
  have hBridge1 : q11EdgeS002G037082P03LogP2 = N3.frac (47172391886810595818607783312190315002961) (226672959381015843327880625859364931595500625) := rfl
  have hBridge2 : q11EdgeS002G037082P03LogP1 = N3.frac (217192062209489128969) (15055662037287362121225) := rfl
  have hBridge3 : q11EdgeS002G037082P03LogY = N3.frac (-14737437437) (122701516035) := rfl
  have hInt4 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14737437437 : Int) * (-14737437437 : Int) * (15055662037287362121225 : Int) = (217192062209489128969 : Int) * 122701516035 * 122701516035 := rfl
  have hBridge8 : (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) = N3.frac (217192062209489128969) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P03LogY ^ 2) = (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) := pow_two q11EdgeS002G037082P03LogY
  have hBridge10 : (q11EdgeS002G037082P03LogY ^ 2) = N3.frac (217192062209489128969) (15055662037287362121225) := hBridge9.trans hBridge8
  have hInt11 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226672959381015843327880625859364931595500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (217192062209489128969 : Int) * (217192062209489128969 : Int) * (226672959381015843327880625859364931595500625 : Int) = (47172391886810595818607783312190315002961 : Int) * 15055662037287362121225 * 15055662037287362121225 := rfl
  have hBridge15 : (q11EdgeS002G037082P03LogP1 * (q11EdgeS002G037082P03LogY ^ 2)) = N3.frac (47172391886810595818607783312190315002961) (226672959381015843327880625859364931595500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (226672959381015843327880625859364931595500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (226672959381015843327880625859364931595500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47172391886810595818607783312190315002961 : Int) * 226672959381015843327880625859364931595500625 = (47172391886810595818607783312190315002961 : Int) * 226672959381015843327880625859364931595500625 := rfl
  have hBridge19 : (q11EdgeS002G037082P03LogP1 * (q11EdgeS002G037082P03LogY ^ 2)) = q11EdgeS002G037082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P03LogY ^ 2) 1 q11EdgeS002G037082P03LogP1 q11EdgeS002G037082P03LogP2 q11EdgeS002G037082P03LogP1_exact hBridge19
theorem q11EdgeS002G037082P03LogP3_exact : (q11EdgeS002G037082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P03LogP3 := by
  have hBridge1 : q11EdgeS002G037082P03LogP3 = N3.frac (10245469073250567197044276584343862300237278585110032545877209) (3412711469432340473319189058152673141382008295096933208265813265625) := rfl
  have hBridge2 : q11EdgeS002G037082P03LogP2 = N3.frac (47172391886810595818607783312190315002961) (226672959381015843327880625859364931595500625) := rfl
  have hBridge3 : q11EdgeS002G037082P03LogY = N3.frac (-14737437437) (122701516035) := rfl
  have hInt4 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14737437437 : Int) * (-14737437437 : Int) * (15055662037287362121225 : Int) = (217192062209489128969 : Int) * 122701516035 * 122701516035 := rfl
  have hBridge8 : (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) = N3.frac (217192062209489128969) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P03LogY ^ 2) = (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) := pow_two q11EdgeS002G037082P03LogY
  have hBridge10 : (q11EdgeS002G037082P03LogY ^ 2) = N3.frac (217192062209489128969) (15055662037287362121225) := hBridge9.trans hBridge8
  have hInt11 : (226672959381015843327880625859364931595500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3412711469432340473319189058152673141382008295096933208265813265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47172391886810595818607783312190315002961 : Int) * (217192062209489128969 : Int) * (3412711469432340473319189058152673141382008295096933208265813265625 : Int) = (10245469073250567197044276584343862300237278585110032545877209 : Int) * 226672959381015843327880625859364931595500625 * 15055662037287362121225 := rfl
  have hBridge15 : (q11EdgeS002G037082P03LogP2 * (q11EdgeS002G037082P03LogY ^ 2)) = N3.frac (10245469073250567197044276584343862300237278585110032545877209) (3412711469432340473319189058152673141382008295096933208265813265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3412711469432340473319189058152673141382008295096933208265813265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3412711469432340473319189058152673141382008295096933208265813265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10245469073250567197044276584343862300237278585110032545877209 : Int) * 3412711469432340473319189058152673141382008295096933208265813265625 = (10245469073250567197044276584343862300237278585110032545877209 : Int) * 3412711469432340473319189058152673141382008295096933208265813265625 := rfl
  have hBridge19 : (q11EdgeS002G037082P03LogP2 * (q11EdgeS002G037082P03LogY ^ 2)) = q11EdgeS002G037082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P03LogY ^ 2) 2 q11EdgeS002G037082P03LogP2 q11EdgeS002G037082P03LogP3 q11EdgeS002G037082P03LogP2_exact hBridge19
theorem q11EdgeS002G037082P03LogP4_exact : (q11EdgeS002G037082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P03LogP4 := by
  have hBridge1 : q11EdgeS002G037082P03LogP4 = N3.frac (2225234556322834124229695716245969663013515800826474718343878072574016045438767521) (51380630514547658411195290191484409049022198037121608770541819881920718381784744375390625) := rfl
  have hBridge2 : q11EdgeS002G037082P03LogP3 = N3.frac (10245469073250567197044276584343862300237278585110032545877209) (3412711469432340473319189058152673141382008295096933208265813265625) := rfl
  have hBridge3 : q11EdgeS002G037082P03LogY = N3.frac (-14737437437) (122701516035) := rfl
  have hInt4 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14737437437 : Int) * (-14737437437 : Int) * (15055662037287362121225 : Int) = (217192062209489128969 : Int) * 122701516035 * 122701516035 := rfl
  have hBridge8 : (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) = N3.frac (217192062209489128969) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P03LogY ^ 2) = (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) := pow_two q11EdgeS002G037082P03LogY
  have hBridge10 : (q11EdgeS002G037082P03LogY ^ 2) = N3.frac (217192062209489128969) (15055662037287362121225) := hBridge9.trans hBridge8
  have hInt11 : (3412711469432340473319189058152673141382008295096933208265813265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51380630514547658411195290191484409049022198037121608770541819881920718381784744375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10245469073250567197044276584343862300237278585110032545877209 : Int) * (217192062209489128969 : Int) * (51380630514547658411195290191484409049022198037121608770541819881920718381784744375390625 : Int) = (2225234556322834124229695716245969663013515800826474718343878072574016045438767521 : Int) * 3412711469432340473319189058152673141382008295096933208265813265625 * 15055662037287362121225 := rfl
  have hBridge15 : (q11EdgeS002G037082P03LogP3 * (q11EdgeS002G037082P03LogY ^ 2)) = N3.frac (2225234556322834124229695716245969663013515800826474718343878072574016045438767521) (51380630514547658411195290191484409049022198037121608770541819881920718381784744375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51380630514547658411195290191484409049022198037121608770541819881920718381784744375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51380630514547658411195290191484409049022198037121608770541819881920718381784744375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2225234556322834124229695716245969663013515800826474718343878072574016045438767521 : Int) * 51380630514547658411195290191484409049022198037121608770541819881920718381784744375390625 = (2225234556322834124229695716245969663013515800826474718343878072574016045438767521 : Int) * 51380630514547658411195290191484409049022198037121608770541819881920718381784744375390625 := rfl
  have hBridge19 : (q11EdgeS002G037082P03LogP3 * (q11EdgeS002G037082P03LogY ^ 2)) = q11EdgeS002G037082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P03LogY ^ 2) 3 q11EdgeS002G037082P03LogP3 q11EdgeS002G037082P03LogP4 q11EdgeS002G037082P03LogP3_exact hBridge19
theorem q11EdgeS002G037082P03LogP5_exact : (q11EdgeS002G037082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P03LogP5 := by
  have hBridge1 : q11EdgeS002G037082P03LogP5 = N3.frac (483303282187573930081201466494377943979629397912583229057432782719694816167000801765815635399177415849) (773569408289763803943215044671528069873897175173630325759072018306713044038245264859783423403259762687978515625) := rfl
  have hBridge2 : q11EdgeS002G037082P03LogP4 = N3.frac (2225234556322834124229695716245969663013515800826474718343878072574016045438767521) (51380630514547658411195290191484409049022198037121608770541819881920718381784744375390625) := rfl
  have hBridge3 : q11EdgeS002G037082P03LogY = N3.frac (-14737437437) (122701516035) := rfl
  have hInt4 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14737437437 : Int) * (-14737437437 : Int) * (15055662037287362121225 : Int) = (217192062209489128969 : Int) * 122701516035 * 122701516035 := rfl
  have hBridge8 : (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) = N3.frac (217192062209489128969) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P03LogY ^ 2) = (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) := pow_two q11EdgeS002G037082P03LogY
  have hBridge10 : (q11EdgeS002G037082P03LogY ^ 2) = N3.frac (217192062209489128969) (15055662037287362121225) := hBridge9.trans hBridge8
  have hInt11 : (51380630514547658411195290191484409049022198037121608770541819881920718381784744375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (773569408289763803943215044671528069873897175173630325759072018306713044038245264859783423403259762687978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2225234556322834124229695716245969663013515800826474718343878072574016045438767521 : Int) * (217192062209489128969 : Int) * (773569408289763803943215044671528069873897175173630325759072018306713044038245264859783423403259762687978515625 : Int) = (483303282187573930081201466494377943979629397912583229057432782719694816167000801765815635399177415849 : Int) * 51380630514547658411195290191484409049022198037121608770541819881920718381784744375390625 * 15055662037287362121225 := rfl
  have hBridge15 : (q11EdgeS002G037082P03LogP4 * (q11EdgeS002G037082P03LogY ^ 2)) = N3.frac (483303282187573930081201466494377943979629397912583229057432782719694816167000801765815635399177415849) (773569408289763803943215044671528069873897175173630325759072018306713044038245264859783423403259762687978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (773569408289763803943215044671528069873897175173630325759072018306713044038245264859783423403259762687978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (773569408289763803943215044671528069873897175173630325759072018306713044038245264859783423403259762687978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (483303282187573930081201466494377943979629397912583229057432782719694816167000801765815635399177415849 : Int) * 773569408289763803943215044671528069873897175173630325759072018306713044038245264859783423403259762687978515625 = (483303282187573930081201466494377943979629397912583229057432782719694816167000801765815635399177415849 : Int) * 773569408289763803943215044671528069873897175173630325759072018306713044038245264859783423403259762687978515625 := rfl
  have hBridge19 : (q11EdgeS002G037082P03LogP4 * (q11EdgeS002G037082P03LogY ^ 2)) = q11EdgeS002G037082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P03LogY ^ 2) 4 q11EdgeS002G037082P03LogP4 q11EdgeS002G037082P03LogP5 q11EdgeS002G037082P03LogP4_exact hBridge19
theorem q11EdgeS002G037082P03LogP6_exact : (q11EdgeS002G037082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P03LogP6 := by
  have hBridge1 : q11EdgeS002G037082P03LogP6 = N3.frac (104969636530933836265113649433340859717168868348230087313735109965247489661236542411500316167232890631690750103303305629681) (11646599573595044544805488277943731591063460517024258089518233612463463292847477503236658415111274667894280247952631442182226806640625) := rfl
  have hBridge2 : q11EdgeS002G037082P03LogP5 = N3.frac (483303282187573930081201466494377943979629397912583229057432782719694816167000801765815635399177415849) (773569408289763803943215044671528069873897175173630325759072018306713044038245264859783423403259762687978515625) := rfl
  have hBridge3 : q11EdgeS002G037082P03LogY = N3.frac (-14737437437) (122701516035) := rfl
  have hInt4 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14737437437 : Int) * (-14737437437 : Int) * (15055662037287362121225 : Int) = (217192062209489128969 : Int) * 122701516035 * 122701516035 := rfl
  have hBridge8 : (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) = N3.frac (217192062209489128969) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P03LogY ^ 2) = (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) := pow_two q11EdgeS002G037082P03LogY
  have hBridge10 : (q11EdgeS002G037082P03LogY ^ 2) = N3.frac (217192062209489128969) (15055662037287362121225) := hBridge9.trans hBridge8
  have hInt11 : (773569408289763803943215044671528069873897175173630325759072018306713044038245264859783423403259762687978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11646599573595044544805488277943731591063460517024258089518233612463463292847477503236658415111274667894280247952631442182226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (483303282187573930081201466494377943979629397912583229057432782719694816167000801765815635399177415849 : Int) * (217192062209489128969 : Int) * (11646599573595044544805488277943731591063460517024258089518233612463463292847477503236658415111274667894280247952631442182226806640625 : Int) = (104969636530933836265113649433340859717168868348230087313735109965247489661236542411500316167232890631690750103303305629681 : Int) * 773569408289763803943215044671528069873897175173630325759072018306713044038245264859783423403259762687978515625 * 15055662037287362121225 := rfl
  have hBridge15 : (q11EdgeS002G037082P03LogP5 * (q11EdgeS002G037082P03LogY ^ 2)) = N3.frac (104969636530933836265113649433340859717168868348230087313735109965247489661236542411500316167232890631690750103303305629681) (11646599573595044544805488277943731591063460517024258089518233612463463292847477503236658415111274667894280247952631442182226806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11646599573595044544805488277943731591063460517024258089518233612463463292847477503236658415111274667894280247952631442182226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11646599573595044544805488277943731591063460517024258089518233612463463292847477503236658415111274667894280247952631442182226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104969636530933836265113649433340859717168868348230087313735109965247489661236542411500316167232890631690750103303305629681 : Int) * 11646599573595044544805488277943731591063460517024258089518233612463463292847477503236658415111274667894280247952631442182226806640625 = (104969636530933836265113649433340859717168868348230087313735109965247489661236542411500316167232890631690750103303305629681 : Int) * 11646599573595044544805488277943731591063460517024258089518233612463463292847477503236658415111274667894280247952631442182226806640625 := rfl
  have hBridge19 : (q11EdgeS002G037082P03LogP5 * (q11EdgeS002G037082P03LogY ^ 2)) = q11EdgeS002G037082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P03LogY ^ 2) 5 q11EdgeS002G037082P03LogP5 q11EdgeS002G037082P03LogP6 q11EdgeS002G037082P03LogP5_exact hBridge19
def q11EdgeS002G037082P03LogPositive : QI := ⟨((1258845248179 : Rat) / 1099511627776), ((629422624093 : Rat) / 549755813888)⟩
theorem q11EdgeS002G037082P03LogPositive_exact : logPos q11EdgeS002G037082P03LogArgument q11EdgeS002G037082P03LogK = q11EdgeS002G037082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082P03LogArgument q11EdgeS002G037082P03LogK q11EdgeS002G037082P03LogDown q11EdgeS002G037082P03LogUp q11EdgeS002G037082P03LogY q11EdgeS002G037082P03LogH0 q11EdgeS002G037082P03LogP6 q11EdgeS002G037082P03LogPositive
    q11EdgeS002G037082P03LogDown_exact q11EdgeS002G037082P03LogUp_exact q11EdgeS002G037082P03LogY_exact q11EdgeS002G037082P03LogH0_exact q11EdgeS002G037082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P03LogDown = N3.frac (53982039299) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G037082P03LogUp = N3.frac (863712628785) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G037082P03LogY = N3.frac (-14737437437) (122701516035) := rfl
  have hBridge7 : q11EdgeS002G037082P03LogH0 = N3.frac (316686644053064123408113645224228986916534031168135197359504086645778355548378793462514081651381940297585866412) (315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625) := rfl
  have hBridge8 : q11EdgeS002G037082P03LogP6 = N3.frac (104969636530933836265113649433340859717168868348230087313735109965247489661236542411500316167232890631690750103303305629681) (11646599573595044544805488277943731591063460517024258089518233612463463292847477503236658415111274667894280247952631442182226806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (53982039299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53982039298 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (122701516035 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122701516034 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-14737437437 : Int) * 1 < (0 : Int) * 122701516035 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14737437436 rfl
  have hBridge16 : q11EdgeS002G037082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G037082P03LogY) = N3.frac (14737437437) (122701516035) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-14737437437) (122701516035))
  have hInt18 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38670352989258187721292998791310524833682612642318239206599242104103355753082464359778182047657962684074896144580029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-14737437437 : Int) * (316686644053064123408113645224228986916534031168135197359504086645778355548378793462514081651381940297585866412 : Int) * (38670352989258187721292998791310524833682612642318239206599242104103355753082464359778182047657962684074896144580029296875 : Int) = (-4667149603865520626876322064678088531244311825221800499043339074287985695062974295431345883068750989727340868382289666044 : Int) * 122701516035 * 315157907081014883087976499680992917356032182478145688272214525976809017941507330128059913238365088502509765625 := rfl
  have hBridge22 : (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogH0) = N3.frac (-4667149603865520626876322064678088531244311825221800499043339074287985695062974295431345883068750989727340868382289666044) (38670352989258187721292998791310524833682612642318239206599242104103355753082464359778182047657962684074896144580029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (38670352989258187721292998791310524833682612642318239206599242104103355753082464359778182047657962684074896144580029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38670352989258187721292998791310524833682612642318239206599242104103355753082464359778182047657962684074896144580029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4667149603865520626876322064678088531244311825221800499043339074287985695062974295431345883068750989727340868382289666044 : Int) * (38670352989258187721292998791310524833682612642318239206599242104103355753082464359778182047657962684074896144580029296875 : Int) = (-9334299207731041253752644129356177062488623650443600998086678148575971390125948590862691766137501979454681736764579332088 : Int) * 1 * 38670352989258187721292998791310524833682612642318239206599242104103355753082464359778182047657962684074896144580029296875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogH0)) = N3.frac (-9334299207731041253752644129356177062488623650443600998086678148575971390125948590862691766137501979454681736764579332088) (38670352989258187721292998791310524833682612642318239206599242104103355753082464359778182047657962684074896144580029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11646599573595044544805488277943731591063460517024258089518233612463463292847477503236658415111274667894280247952631442182226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1429055424332696520810989895892117318648609263332241394455000007024561617078958661672694606921593754971919327528943582823367677907021492919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14737437437 : Int) * (104969636530933836265113649433340859717168868348230087313735109965247489661236542411500316167232890631690750103303305629681 : Int) * (1429055424332696520810989895892117318648609263332241394455000007024561617078958661672694606921593754971919327528943582823367677907021492919921875 : Int) = (1546983451159267127143514154218611421977569712046130441467218573903150123103777867847683018820314355093205839179033753752713627767597 : Int) * 122701516035 * 11646599573595044544805488277943731591063460517024258089518233612463463292847477503236658415111274667894280247952631442182226806640625 := rfl
  have hBridge32 : ((-q11EdgeS002G037082P03LogY) * q11EdgeS002G037082P03LogP6) = N3.frac (1546983451159267127143514154218611421977569712046130441467218573903150123103777867847683018820314355093205839179033753752713627767597) (1429055424332696520810989895892117318648609263332241394455000007024561617078958661672694606921593754971919327528943582823367677907021492919921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (122701516035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-14737437437 : Int) * (-14737437437 : Int) * (15055662037287362121225 : Int) = (217192062209489128969 : Int) * 122701516035 * 122701516035 := rfl
  have hBridge37 : (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) = N3.frac (217192062209489128969) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G037082P03LogY ^ 2) = (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogY) := pow_two q11EdgeS002G037082P03LogY
  have hBridge39 : (q11EdgeS002G037082P03LogY ^ 2) = N3.frac (217192062209489128969) (15055662037287362121225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 15055662037287362121225 - (217192062209489128969 : Int) * 1) * (15055662037287362121225 : Int) = (14838469975077872992256 : Int) * 1 * 15055662037287362121225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G037082P03LogY ^ 2)) = N3.frac (14838469975077872992256) (15055662037287362121225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1429055424332696520810989895892117318648609263332241394455000007024561617078958661672694606921593754971919327528943582823367677907021492919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15055662037287362121225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1408439957948436662486646021931526241448763597481145477581335439772376929917254655771718909615984338145122833070722597894895928187289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14838469975077872992256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1546983451159267127143514154218611421977569712046130441467218573903150123103777867847683018820314355093205839179033753752713627767597 : Int) * 15055662037287362121225 * (1408439957948436662486646021931526241448763597481145477581335439772376929917254655771718909615984338145122833070722597894895928187289600000000000 : Int) = (1546983451159267127143514154218611421977569712046130441467218573903150123103777867847683018820314355093205839179033753752713627767597 : Int) * 1429055424332696520810989895892117318648609263332241394455000007024561617078958661672694606921593754971919327528943582823367677907021492919921875 * (14838469975077872992256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G037082P03LogY) * q11EdgeS002G037082P03LogP6) / ((1 : Rat) - (q11EdgeS002G037082P03LogY ^ 2))) = N3.frac (1546983451159267127143514154218611421977569712046130441467218573903150123103777867847683018820314355093205839179033753752713627767597) (1408439957948436662486646021931526241448763597481145477581335439772376929917254655771718909615984338145122833070722597894895928187289600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1408439957948436662486646021931526241448763597481145477581335439772376929917254655771718909615984338145122833070722597894895928187289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (704219978974218331243323010965763120724381798740572738790667719886188464958627327885859454807992169072561416535361298947447964093644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1546983451159267127143514154218611421977569712046130441467218573903150123103777867847683018820314355093205839179033753752713627767597 : Int) * (704219978974218331243323010965763120724381798740572738790667719886188464958627327885859454807992169072561416535361298947447964093644800000000000 : Int) = (1546983451159267127143514154218611421977569712046130441467218573903150123103777867847683018820314355093205839179033753752713627767597 : Int) * 1 * 1408439957948436662486646021931526241448763597481145477581335439772376929917254655771718909615984338145122833070722597894895928187289600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G037082P03LogY) * q11EdgeS002G037082P03LogP6) / ((1 : Rat) - (q11EdgeS002G037082P03LogY ^ 2)))) = N3.frac (1546983451159267127143514154218611421977569712046130441467218573903150123103777867847683018820314355093205839179033753752713627767597) (704219978974218331243323010965763120724381798740572738790667719886188464958627327885859454807992169072561416535361298947447964093644800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G037082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G037082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G037082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G037082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((863712628785 : Int) * 68719476736 - (53982039299 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G037082P03LogUp - q11EdgeS002G037082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (863712628784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (53982039299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (863712628784 : Int) = (1 : Int) * 1099511627776 * (53982039299 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G037082P03LogUp - q11EdgeS002G037082P03LogDown) / q11EdgeS002G037082P03LogDown) = N3.frac (1) (863712628784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (38670352989258187721292998791310524833682612642318239206599242104103355753082464359778182047657962684074896144580029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (704219978974218331243323010965763120724381798740572738790667719886188464958627327885859454807992169072561416535361298947447964093644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1549283953743280328735310624124678865593639957229260025339468983749614622908980121348890800577582771959635116377794857684385521006018560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9334299207731041253752644129356177062488623650443600998086678148575971390125948590862691766137501979454681736764579332088 : Int) * 704219978974218331243323010965763120724381798740572738790667719886188464958627327885859454807992169072561416535361298947447964093644800000000000 - (1546983451159267127143514154218611421977569712046130441467218573903150123103777867847683018820314355093205839179033753752713627767597 : Int) * 38670352989258187721292998791310524833682612642318239206599242104103355753082464359778182047657962684074896144580029296875) * (1549283953743280328735310624124678865593639957229260025339468983749614622908980121348890800577582771959635116377794857684385521006018560000000000 : Int) = (-373968140040640993581427626892944784285595194416405721064743894667107006102820976083609841315543165891548468274071225390838932149737493467127139 : Int) * 38670352989258187721292998791310524833682612642318239206599242104103355753082464359778182047657962684074896144580029296875 * 704219978974218331243323010965763120724381798740572738790667719886188464958627327885859454807992169072561416535361298947447964093644800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P03LogY) * q11EdgeS002G037082P03LogP6) / ((1 : Rat) - (q11EdgeS002G037082P03LogY ^ 2))))) = N3.frac (-373968140040640993581427626892944784285595194416405721064743894667107006102820976083609841315543165891548468274071225390838932149737493467127139) (1549283953743280328735310624124678865593639957229260025339468983749614622908980121348890800577582771959635116377794857684385521006018560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G037082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1549283953743280328735310624124678865593639957229260025339468983749614622908980121348890800577582771959635116377794857684385521006018560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (75648630553871109801528839068587835234064451036584962174778758972149151509227544987738808621952283787091558416884514535370386767872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-373968140040640993581427626892944784285595194416405721064743894667107006102820976083609841315543165891548468274071225390838932149737493467127139 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1549283953743280328735310624124678865593639957229260025339468983749614622908980121348890800577582771959635116377794857684385521006018560000000000) * (75648630553871109801528839068587835234064451036584962174778758972149151509227544987738808621952283787091558416884514535370386767872000000000000000000000 : Int) = (86611106875351463855001360463657394108216177466911193433246305893028898386021971154932928180383706386112241032038197675937190790773292172590531855316873 : Int) * 1549283953743280328735310624124678865593639957229260025339468983749614622908980121348890800577582771959635116377794857684385521006018560000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P03LogY) * q11EdgeS002G037082P03LogP6) / ((1 : Rat) - (q11EdgeS002G037082P03LogY ^ 2))))) + ((q11EdgeS002G037082P03LogK : Rat) * L2.lo)) = N3.frac (86611106875351463855001360463657394108216177466911193433246305893028898386021971154932928180383706386112241032038197675937190790773292172590531855316873) (75648630553871109801528839068587835234064451036584962174778758972149151509227544987738808621952283787091558416884514535370386767872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (38670352989258187721292998791310524833682612642318239206599242104103355753082464359778182047657962684074896144580029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (704219978974218331243323010965763120724381798740572738790667719886188464958627327885859454807992169072561416535361298947447964093644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7746419768716401643676553120623394327968199786146300126697344918748073114544900606744454002887913859798175581888974288421927605030092800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9334299207731041253752644129356177062488623650443600998086678148575971390125948590862691766137501979454681736764579332088 : Int) * 704219978974218331243323010965763120724381798740572738790667719886188464958627327885859454807992169072561416535361298947447964093644800000000000 + (1546983451159267127143514154218611421977569712046130441467218573903150123103777867847683018820314355093205839179033753752713627767597 : Int) * 38670352989258187721292998791310524833682612642318239206599242104103355753082464359778182047657962684074896144580029296875) * (7746419768716401643676553120623394327968199786146300126697344918748073114544900606744454002887913859798175581888974288421927605030092800000000000 : Int) = (-1869840700169171331981634257667566610035166520798522071658704603623256221888235577709766093485066803043695425558305598492255918166127767524748561 : Int) * 38670352989258187721292998791310524833682612642318239206599242104103355753082464359778182047657962684074896144580029296875 * 704219978974218331243323010965763120724381798740572738790667719886188464958627327885859454807992169072561416535361298947447964093644800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P03LogY) * q11EdgeS002G037082P03LogP6) / ((1 : Rat) - (q11EdgeS002G037082P03LogY ^ 2))))) = N3.frac (-1869840700169171331981634257667566610035166520798522071658704603623256221888235577709766093485066803043695425558305598492255918166127767524748561) (7746419768716401643676553120623394327968199786146300126697344918748073114544900606744454002887913859798175581888974288421927605030092800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7746419768716401643676553120623394327968199786146300126697344918748073114544900606744454002887913859798175581888974288421927605030092800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (863712628784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7746419768716401643676553120623394327968199786146300126697344918748073114544900606744454002887913859798175581888974288421927605030092800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1869840700169171331981634257667566610035166520798522071658704603623256221888235577709766093485066803043695425558305598492255918166127767524748561 : Int) * 863712628784 + (1 : Int) * 7746419768716401643676553120623394327968199786146300126697344918748073114544900606744454002887913859798175581888974288421927605030092800000000000) * (7746419768716401643676553120623394327968199786146300126697344918748073114544900606744454002887913859798175581888974288421927605030092800000000000 : Int) = (-1869840700160202585305297710867154771632474424208893887989404582540357190348598030130145591161784828079408061349712735308655261637948567524748561 : Int) * 7746419768716401643676553120623394327968199786146300126697344918748073114544900606744454002887913859798175581888974288421927605030092800000000000 * 863712628784 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P03LogY) * q11EdgeS002G037082P03LogP6) / ((1 : Rat) - (q11EdgeS002G037082P03LogY ^ 2))))) + ((q11EdgeS002G037082P03LogUp - q11EdgeS002G037082P03LogDown) / q11EdgeS002G037082P03LogDown)) = N3.frac (-1869840700160202585305297710867154771632474424208893887989404582540357190348598030130145591161784828079408061349712735308655261637948567524748561) (7746419768716401643676553120623394327968199786146300126697344918748073114544900606744454002887913859798175581888974288421927605030092800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G037082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7746419768716401643676553120623394327968199786146300126697344918748073114544900606744454002887913859798175581888974288421927605030092800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (75648630553871109801528839068587835234064451036584962174778758972149151509227544987738808621952283787091558416884514535370386767872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1869840700160202585305297710867154771632474424208893887989404582540357190348598030130145591161784828079408061349712735308655261637948567524748561 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 7746419768716401643676553120623394327968199786146300126697344918748073114544900606744454002887913859798175581888974288421927605030092800000000000) * (75648630553871109801528839068587835234064451036584962174778758972149151509227544987738808621952283787091558416884514535370386767872000000000000000000000 : Int) = (86611106875771408997748755611460147556290929948496950327682353650523726905737806507720035227698362661423014352608697865049844602047870770126967296821367 : Int) * 7746419768716401643676553120623394327968199786146300126697344918748073114544900606744454002887913859798175581888974288421927605030092800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P03LogY) * q11EdgeS002G037082P03LogP6) / ((1 : Rat) - (q11EdgeS002G037082P03LogY ^ 2))))) + ((q11EdgeS002G037082P03LogUp - q11EdgeS002G037082P03LogDown) / q11EdgeS002G037082P03LogDown)) + ((q11EdgeS002G037082P03LogK : Rat) * L2.hi)) = N3.frac (86611106875771408997748755611460147556290929948496950327682353650523726905737806507720035227698362661423014352608697865049844602047870770126967296821367) (75648630553871109801528839068587835234064451036584962174778758972149151509227544987738808621952283787091558416884514535370386767872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (75648630553871109801528839068587835234064451036584962174778758972149151509227544987738808621952283787091558416884514535370386767872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1258845248179 : Int) * 75648630553871109801528839068587835234064451036584962174778758972149151509227544987738808621952283787091558416884514535370386767872000000000000000000000 ≤ (86611106875351463855001360463657394108216177466911193433246305893028898386021971154932928180383706386112241032038197675937190790773292172590531855316873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9433708033243031168266838016896762308828153094753375670303814785295431187474503984483089405205645476713849418693388210773614766367210965036352508264448 rfl
  have hInt115 : (86611106875351463855001360463657394108216177466911193433246305893028898386021971154932928180383706386112241032038197675937190790773292172590531855316873 : Int) * 1099511627776 < ((1258845248179 : Int)+1) * 75648630553871109801528839068587835234064451036584962174778758972149151509227544987738808621952283787091558416884514535370386767872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66214922520628078633262001051691072925236297941831586504474944186853720321753041003255719216746638310377708998191126324596772001504789034963647491735551 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P03LogY) * q11EdgeS002G037082P03LogP6) / ((1 : Rat) - (q11EdgeS002G037082P03LogY ^ 2))))) + ((q11EdgeS002G037082P03LogK : Rat) * L2.lo))) = N3.frac (1258845248179) 1099511627776 := root129_rdn_cert (1258845248179 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (75648630553871109801528839068587835234064451036584962174778758972149151509227544987738808621952283787091558416884514535370386767872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1258845248186 : Int)-1) * 75648630553871109801528839068587835234064451036584962174778758972149151509227544987738808621952283787091558416884514535370386767872000000000000000000000 < (86611106875771408997748755611460147556290929948496950327682353650523726905737806507720035227698362661423014352608697865049844602047870770126967296821367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17276492188829492103583357072837545261092475613637069996844670567147159838668522036949008602373516723987826815156126072233509224872526722379780867489791 rfl
  have hInt119 : (86611106875771408997748755611460147556290929948496950327682353650523726905737806507720035227698362661423014352608697865049844602047870770126967296821367 : Int) * 1099511627776 ≤ (1258845248186 : Int) * 75648630553871109801528839068587835234064451036584962174778758972149151509227544987738808621952283787091558416884514535370386767872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58372138365041617697945481995750289972971975422947892177934088405001991670559022950789800019578767063103731601728388463136877542999473277620219132510208 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P03LogY) * q11EdgeS002G037082P03LogP6) / ((1 : Rat) - (q11EdgeS002G037082P03LogY ^ 2))))) + ((q11EdgeS002G037082P03LogUp - q11EdgeS002G037082P03LogDown) / q11EdgeS002G037082P03LogDown)) + ((q11EdgeS002G037082P03LogK : Rat) * L2.hi))) = N3.frac (1258845248186) 1099511627776 := root129_rup_cert (1258845248186 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G037082P03LogPositive.lo = N3.frac (1258845248179) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G037082P03LogPositive.hi = N3.frac (629422624093) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1258845248179 : Int) * 1099511627776 = (1258845248179 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P03LogY) * q11EdgeS002G037082P03LogP6) / ((1 : Rat) - (q11EdgeS002G037082P03LogY ^ 2))))) + ((q11EdgeS002G037082P03LogK : Rat) * L2.lo))) = q11EdgeS002G037082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1258845248186 : Int) * 549755813888 = (629422624093 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G037082P03LogY * q11EdgeS002G037082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P03LogY) * q11EdgeS002G037082P03LogP6) / ((1 : Rat) - (q11EdgeS002G037082P03LogY ^ 2))))) + ((q11EdgeS002G037082P03LogUp - q11EdgeS002G037082P03LogDown) / q11EdgeS002G037082P03LogDown)) + ((q11EdgeS002G037082P03LogK : Rat) * L2.hi))) = q11EdgeS002G037082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G037082P03LogValue : QI := ⟨((1258845248179 : Rat) / 1099511627776), ((629422624093 : Rat) / 549755813888)⟩
theorem q11EdgeS002G037082P03LogValue_exact : logI q11EdgeS002G037082P03LogArgument = q11EdgeS002G037082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082P03LogArgument q11EdgeS002G037082P03LogK q11EdgeS002G037082P03LogPositive q11EdgeS002G037082P03LogValue q11EdgeS002G037082P03LogK_exact q11EdgeS002G037082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P03LogArgument = N3.frac (4990149879512756266441461349447360525504561) (1588123073004296931700335862337733751562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1588123073004296931700335862337733751562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588123073004296931700335862337733751562499 rfl
  have hInt7 : (0 : Int) * 1588123073004296931700335862337733751562500 < (4990149879512756266441461349447360525504561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4990149879512756266441461349447360525504560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P03LogPositive.lo = N3.frac (1258845248179) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G037082P03LogPositive.hi = N3.frac (629422624093) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G037082P03LogValue.lo = N3.frac (1258845248179) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G037082P03LogValue.hi = N3.frac (629422624093) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1258845248179 : Int) * 1099511627776 = (1258845248179 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G037082P03LogPositive.lo = q11EdgeS002G037082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (629422624093 : Int) * 549755813888 = (629422624093 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G037082P03LogPositive.hi = q11EdgeS002G037082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082P03AtanMagnitude : Rat := ((2218837106032088397831 : Rat) / 258673107237500000000)
def q11EdgeS002G037082P03AtanReduced : Rat := ((258673107237500000000 : Rat) / 2218837106032088397831)
def q11EdgeS002G037082P03AtanRatio : Rat := ((258673107237500000000 : Rat) / 2218837106032088397831)
def q11EdgeS002G037082P03AtanDown : Rat := ((128181599463 : Rat) / 1099511627776)
def q11EdgeS002G037082P03AtanUp : Rat := ((16022699933 : Rat) / 137438953472)
def q11EdgeS002G037082P03AtanIndex : Nat := 0
theorem q11EdgeS002G037082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082P03AtanArgument = q11EdgeS002G037082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082P03AtanArgument = N3.frac (2218837106032088397831) (258673107237500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (258673107237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258673107237499999999 rfl
  have hInt5 : (0 : Int) * 258673107237500000000 ≤ (2218837106032088397831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218837106032088397831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082P03AtanMagnitude = N3.frac (2218837106032088397831) (258673107237500000000) := rfl
  have hInt8 : (258673107237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (258673107237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2218837106032088397831 : Int) * 258673107237500000000 = (2218837106032088397831 : Int) * 258673107237500000000 := rfl
  have hBridge11 : q11EdgeS002G037082P03AtanArgument = q11EdgeS002G037082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082P03AtanMagnitude = q11EdgeS002G037082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G037082P03AtanMagnitude = N3.frac (2218837106032088397831) (258673107237500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (258673107237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258673107237499999999 rfl
  have hInt5 : (1 : Int) * 258673107237500000000 < (2218837106032088397831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1960163998794588397830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (258673107237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2218837106032088397831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2218837106032088397831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 258673107237500000000 * (2218837106032088397831 : Int) = (258673107237500000000 : Int) * 1 * (2218837106032088397831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082P03AtanMagnitude) = N3.frac (258673107237500000000) (2218837106032088397831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082P03AtanReduced = N3.frac (258673107237500000000) (2218837106032088397831) := rfl
  have hInt14 : (2218837106032088397831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2218837106032088397831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (258673107237500000000 : Int) * 2218837106032088397831 = (258673107237500000000 : Int) * 2218837106032088397831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082P03AtanMagnitude) = q11EdgeS002G037082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082P03AtanIndex_exact : atIdx q11EdgeS002G037082P03AtanReduced = q11EdgeS002G037082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G037082P03AtanReduced = N3.frac (258673107237500000000) (2218837106032088397831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2218837106032088397831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2218837106032088397830 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (258673107237500000000 : Int) * 8 < (1 : Int) * 2218837106032088397831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149452248132088397830 rfl
  have hBridge13 : q11EdgeS002G037082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G037082P03AtanIndex]
theorem q11EdgeS002G037082P03AtanRatio_exact : (q11EdgeS002G037082P03AtanReduced - (q11EdgeS002G037082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082P03AtanReduced * ((q11EdgeS002G037082P03AtanIndex : Rat) / 4)) = q11EdgeS002G037082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G037082P03AtanReduced = N3.frac (258673107237500000000) (2218837106032088397831) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G037082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G037082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G037082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2218837106032088397831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2218837106032088397831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((258673107237500000000 : Int) * 1 - (0 : Int) * 2218837106032088397831) * (2218837106032088397831 : Int) = (258673107237500000000 : Int) * 2218837106032088397831 * 1 := rfl
  have hBridge16 : (q11EdgeS002G037082P03AtanReduced - ((q11EdgeS002G037082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (258673107237500000000) (2218837106032088397831) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2218837106032088397831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (258673107237500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2218837106032088397831 * 1 := rfl
  have hBridge22 : (q11EdgeS002G037082P03AtanReduced * ((q11EdgeS002G037082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082P03AtanReduced * ((q11EdgeS002G037082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2218837106032088397831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2218837106032088397831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (258673107237500000000 : Int) * 1 * (2218837106032088397831 : Int) = (258673107237500000000 : Int) * 2218837106032088397831 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082P03AtanReduced - ((q11EdgeS002G037082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P03AtanReduced * ((q11EdgeS002G037082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (258673107237500000000) (2218837106032088397831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082P03AtanRatio = N3.frac (258673107237500000000) (2218837106032088397831) := rfl
  have hInt35 : (2218837106032088397831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2218837106032088397831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (258673107237500000000 : Int) * 2218837106032088397831 = (258673107237500000000 : Int) * 2218837106032088397831 := rfl
  have hBridge38 : ((q11EdgeS002G037082P03AtanReduced - ((q11EdgeS002G037082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P03AtanReduced * ((q11EdgeS002G037082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082P03AtanDown_exact : rdn q11EdgeS002G037082P03AtanRatio = q11EdgeS002G037082P03AtanDown := by
  have hBridge1 : q11EdgeS002G037082P03AtanRatio = N3.frac (258673107237500000000) (2218837106032088397831) := rfl
  have hInt2 : 0 < (2218837106032088397831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (128181599463 : Int) * 2218837106032088397831 ≤ (258673107237500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1532215392617360035247 rfl
  have hInt4 : (258673107237500000000 : Int) * 1099511627776 < ((128181599463 : Int)+1) * 2218837106032088397831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686621713414728362583 rfl
  have hBridge5 : (rdn q11EdgeS002G037082P03AtanRatio) = N3.frac (128181599463) 1099511627776 := root129_rdn_cert (128181599463 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P03AtanDown = N3.frac (128181599463) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128181599463 : Int) * 1099511627776 = (128181599463 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082P03AtanRatio) = q11EdgeS002G037082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082P03AtanUp_exact : rup q11EdgeS002G037082P03AtanRatio = q11EdgeS002G037082P03AtanUp := by
  have hBridge1 : q11EdgeS002G037082P03AtanRatio = N3.frac (258673107237500000000) (2218837106032088397831) := rfl
  have hInt2 : 0 < (2218837106032088397831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((128181599464 : Int)-1) * 2218837106032088397831 < (258673107237500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1532215392617360035246 rfl
  have hInt4 : (258673107237500000000 : Int) * 1099511627776 ≤ (128181599464 : Int) * 2218837106032088397831 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 686621713414728362584 rfl
  have hBridge5 : (rup q11EdgeS002G037082P03AtanRatio) = N3.frac (128181599464) 1099511627776 := root129_rup_cert (128181599464 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P03AtanUp = N3.frac (16022699933) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128181599464 : Int) * 137438953472 = (16022699933 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082P03AtanRatio) = q11EdgeS002G037082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082P03AtanH0 : Rat := ((989698670358315341892721958266803258378969501541186714834316589431485994191484658226934935745860114017594081495851119258957 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G037082P03AtanH1 : Rat := ((815713448166228508153162843324398253805419844204559509557142193320058461825726294723845540084805161 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G037082P03AtanH2 : Rat := ((134740301923126588574186579313294892309506455106155645228585563457349816557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G037082P03AtanH3 : Rat := ((15908466325529409435769971819505707755845970472231 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G037082P03AtanH4 : Rat := ((13150309313792884264772615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G037082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P03AtanP1 : Rat := ((16430522440892961888369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G037082P03AtanP2 : Rat := ((269962067680687214290620639934799530417480161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G037082P03AtanP3 : Rat := ((4435617811217395866767277344960470590827056155284360379493154147409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G037082P03AtanP4 : Rat := ((72879517986431944164070857038047756464956658762983624990229112388027174748538344828585921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G037082P03AtanP5 : Rat := ((1197448555757532306125180027694928278052140814126776617737238821200662409407632108936481681579307009628127052849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G037082P03AtanP6 : Rat := ((19674705367189001678388697729454404689556806009963329381024747955718311098267845530123699362514497064002272146558491229128697701413281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G037082P03AtanH6_exact : hsum (-q11EdgeS002G037082P03AtanDown ^ 2) 6 0 = q11EdgeS002G037082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G037082P03AtanDown = N3.frac (128181599463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128181599463 : Int) * (128181599463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16430522440892961888369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P03AtanDown ^ 2) = (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) := pow_two q11EdgeS002G037082P03AtanDown
  have hBridge8 : (q11EdgeS002G037082P03AtanDown ^ 2) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P03AtanDown ^ 2)) = N3.frac (-16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082P03AtanH5_exact : hsum (-q11EdgeS002G037082P03AtanDown ^ 2) 5 1 = q11EdgeS002G037082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G037082P03AtanDown = N3.frac (128181599463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128181599463 : Int) * (128181599463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16430522440892961888369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P03AtanDown ^ 2) = (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) := pow_two q11EdgeS002G037082P03AtanDown
  have hBridge8 : (q11EdgeS002G037082P03AtanDown ^ 2) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P03AtanDown ^ 2)) = N3.frac (-16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16430522440892961888369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH6)) = q11EdgeS002G037082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P03AtanDown ^ 2) 5 0 q11EdgeS002G037082P03AtanH6 q11EdgeS002G037082P03AtanH5 q11EdgeS002G037082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3ac478f7ee9afeee : q11EdgeS002G037082P03AtanH4 = N3.frac (13150309313792884264772615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P03AtanH4_exact : hsum (-q11EdgeS002G037082P03AtanDown ^ 2) 4 2 = q11EdgeS002G037082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G037082P03AtanDown = N3.frac (128181599463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128181599463 : Int) * (128181599463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16430522440892961888369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P03AtanDown ^ 2) = (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) := pow_two q11EdgeS002G037082P03AtanDown
  have hBridge8 : (q11EdgeS002G037082P03AtanDown ^ 2) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P03AtanDown ^ 2)) = N3.frac (-16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P03AtanH4 = N3.frac (13150309313792884264772615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ac478f7ee9afeee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16430522440892961888369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16430522440892961888369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH5) = N3.frac (-16430522440892961888369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16430522440892961888369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13150309313792884264772615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH5)) = N3.frac (13150309313792884264772615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13150309313792884264772615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13150309313792884264772615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH5)) = q11EdgeS002G037082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P03AtanDown ^ 2) 4 1 q11EdgeS002G037082P03AtanH5 q11EdgeS002G037082P03AtanH4 q11EdgeS002G037082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_24308aa50c27bd72 : q11EdgeS002G037082P03AtanH3 = N3.frac (15908466325529409435769971819505707755845970472231) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P03AtanH3_exact : hsum (-q11EdgeS002G037082P03AtanDown ^ 2) 3 3 = q11EdgeS002G037082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G037082P03AtanDown = N3.frac (128181599463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128181599463 : Int) * (128181599463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16430522440892961888369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P03AtanDown ^ 2) = (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) := pow_two q11EdgeS002G037082P03AtanDown
  have hBridge8 : (q11EdgeS002G037082P03AtanDown ^ 2) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P03AtanDown ^ 2)) = N3.frac (-16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P03AtanH3 = N3.frac (15908466325529409435769971819505707755845970472231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24308aa50c27bd72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P03AtanH4 = N3.frac (13150309313792884264772615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ac478f7ee9afeee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16430522440892961888369 : Int) * (13150309313792884264772615 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-24007383587217523495794477196200780052755357215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH4) = N3.frac (-24007383587217523495794477196200780052755357215) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-24007383587217523495794477196200780052755357215 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15908466325529409435769971819505707755845970472231 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH4)) = N3.frac (15908466325529409435769971819505707755845970472231) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15908466325529409435769971819505707755845970472231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15908466325529409435769971819505707755845970472231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH4)) = q11EdgeS002G037082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P03AtanDown ^ 2) 3 2 q11EdgeS002G037082P03AtanH4 q11EdgeS002G037082P03AtanH3 q11EdgeS002G037082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_daeb0190ea949a98 : q11EdgeS002G037082P03AtanH2 = N3.frac (134740301923126588574186579313294892309506455106155645228585563457349816557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P03AtanH2_exact : hsum (-q11EdgeS002G037082P03AtanDown ^ 2) 2 4 = q11EdgeS002G037082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G037082P03AtanDown = N3.frac (128181599463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128181599463 : Int) * (128181599463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16430522440892961888369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P03AtanDown ^ 2) = (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) := pow_two q11EdgeS002G037082P03AtanDown
  have hBridge8 : (q11EdgeS002G037082P03AtanDown ^ 2) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P03AtanDown ^ 2)) = N3.frac (-16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P03AtanH2 = N3.frac (134740301923126588574186579313294892309506455106155645228585563457349816557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_daeb0190ea949a98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P03AtanH3 = N3.frac (15908466325529409435769971819505707755845970472231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24308aa50c27bd72
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-16430522440892961888369 : Int) * (15908466325529409435769971819505707755845970472231 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-261384412961800960745465648781966681841960990653402909355622808436381239 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH3) = N3.frac (-261384412961800960745465648781966681841960990653402909355622808436381239) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-261384412961800960745465648781966681841960990653402909355622808436381239 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134740301923126588574186579313294892309506455106155645228585563457349816557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH3)) = N3.frac (134740301923126588574186579313294892309506455106155645228585563457349816557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134740301923126588574186579313294892309506455106155645228585563457349816557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134740301923126588574186579313294892309506455106155645228585563457349816557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH3)) = q11EdgeS002G037082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P03AtanDown ^ 2) 2 3 q11EdgeS002G037082P03AtanH3 q11EdgeS002G037082P03AtanH2 q11EdgeS002G037082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_df6ad7c8529d131d : q11EdgeS002G037082P03AtanH1 = N3.frac (815713448166228508153162843324398253805419844204559509557142193320058461825726294723845540084805161) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P03AtanH1_exact : hsum (-q11EdgeS002G037082P03AtanDown ^ 2) 1 5 = q11EdgeS002G037082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G037082P03AtanDown = N3.frac (128181599463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128181599463 : Int) * (128181599463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16430522440892961888369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P03AtanDown ^ 2) = (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) := pow_two q11EdgeS002G037082P03AtanDown
  have hBridge8 : (q11EdgeS002G037082P03AtanDown ^ 2) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P03AtanDown ^ 2)) = N3.frac (-16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P03AtanH1 = N3.frac (815713448166228508153162843324398253805419844204559509557142193320058461825726294723845540084805161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df6ad7c8529d131d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P03AtanH2 = N3.frac (134740301923126588574186579313294892309506455106155645228585563457349816557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_daeb0190ea949a98
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-16430522440892961888369 : Int) * (134740301923126588574186579313294892309506455106155645228585563457349816557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2213853554440624522973504516959770105540465634250602290822941897165377533273439011664954461925533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH2) = N3.frac (-2213853554440624522973504516959770105540465634250602290822941897165377533273439011664954461925533) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2213853554440624522973504516959770105540465634250602290822941897165377533273439011664954461925533 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (815713448166228508153162843324398253805419844204559509557142193320058461825726294723845540084805161 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH2)) = N3.frac (815713448166228508153162843324398253805419844204559509557142193320058461825726294723845540084805161) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (815713448166228508153162843324398253805419844204559509557142193320058461825726294723845540084805161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (815713448166228508153162843324398253805419844204559509557142193320058461825726294723845540084805161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH2)) = q11EdgeS002G037082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P03AtanDown ^ 2) 1 4 q11EdgeS002G037082P03AtanH2 q11EdgeS002G037082P03AtanH1 q11EdgeS002G037082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8e9ef38ed7703892 : q11EdgeS002G037082P03AtanH0 = N3.frac (989698670358315341892721958266803258378969501541186714834316589431485994191484658226934935745860114017594081495851119258957) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P03AtanH0_exact : hsum (-q11EdgeS002G037082P03AtanDown ^ 2) 0 6 = q11EdgeS002G037082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G037082P03AtanDown = N3.frac (128181599463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128181599463 : Int) * (128181599463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16430522440892961888369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P03AtanDown ^ 2) = (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) := pow_two q11EdgeS002G037082P03AtanDown
  have hBridge8 : (q11EdgeS002G037082P03AtanDown ^ 2) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P03AtanDown ^ 2)) = N3.frac (-16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P03AtanH0 = N3.frac (989698670358315341892721958266803258378969501541186714834316589431485994191484658226934935745860114017594081495851119258957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8e9ef38ed7703892
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P03AtanH1 = N3.frac (815713448166228508153162843324398253805419844204559509557142193320058461825726294723845540084805161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df6ad7c8529d131d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-16430522440892961888369 : Int) * (815713448166228508153162843324398253805419844204559509557142193320058461825726294723845540084805161 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4467532705144465124806922954356313237967228698064337605487262836663340284999201705478525266992951085228639713656665690803 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH1) = N3.frac (-4467532705144465124806922954356313237967228698064337605487262836663340284999201705478525266992951085228639713656665690803) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4467532705144465124806922954356313237967228698064337605487262836663340284999201705478525266992951085228639713656665690803 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989698670358315341892721958266803258378969501541186714834316589431485994191484658226934935745860114017594081495851119258957 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH1)) = N3.frac (989698670358315341892721958266803258378969501541186714834316589431485994191484658226934935745860114017594081495851119258957) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989698670358315341892721958266803258378969501541186714834316589431485994191484658226934935745860114017594081495851119258957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989698670358315341892721958266803258378969501541186714834316589431485994191484658226934935745860114017594081495851119258957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P03AtanDown ^ 2)) * q11EdgeS002G037082P03AtanH1)) = q11EdgeS002G037082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P03AtanDown ^ 2) 0 5 q11EdgeS002G037082P03AtanH1 q11EdgeS002G037082P03AtanH0 q11EdgeS002G037082P03AtanH1_exact hBridge33
theorem q11EdgeS002G037082P03AtanP0_exact : (q11EdgeS002G037082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G037082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_78b27122f59fe817 : q11EdgeS002G037082P03AtanP1 = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P03AtanP1_exact : (q11EdgeS002G037082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G037082P03AtanP1 = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78b27122f59fe817
  have hBridge2 : q11EdgeS002G037082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P03AtanDown = N3.frac (128181599463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128181599463 : Int) * (128181599463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16430522440892961888369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P03AtanDown ^ 2) = (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) := pow_two q11EdgeS002G037082P03AtanDown
  have hBridge10 : (q11EdgeS002G037082P03AtanDown ^ 2) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16430522440892961888369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16430522440892961888369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P03AtanP0 * (q11EdgeS002G037082P03AtanDown ^ 2)) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16430522440892961888369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16430522440892961888369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P03AtanP0 * (q11EdgeS002G037082P03AtanDown ^ 2)) = q11EdgeS002G037082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P03AtanDown ^ 2) 0 q11EdgeS002G037082P03AtanP0 q11EdgeS002G037082P03AtanP1 q11EdgeS002G037082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_02398bc581b54fac : q11EdgeS002G037082P03AtanP2 = N3.frac (269962067680687214290620639934799530417480161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P03AtanP2_exact : (q11EdgeS002G037082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G037082P03AtanP2 = N3.frac (269962067680687214290620639934799530417480161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_02398bc581b54fac
  have hBridge2 : q11EdgeS002G037082P03AtanP1 = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78b27122f59fe817
  have hBridge3 : q11EdgeS002G037082P03AtanDown = N3.frac (128181599463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128181599463 : Int) * (128181599463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16430522440892961888369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P03AtanDown ^ 2) = (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) := pow_two q11EdgeS002G037082P03AtanDown
  have hBridge10 : (q11EdgeS002G037082P03AtanDown ^ 2) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16430522440892961888369 : Int) * (16430522440892961888369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (269962067680687214290620639934799530417480161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P03AtanP1 * (q11EdgeS002G037082P03AtanDown ^ 2)) = N3.frac (269962067680687214290620639934799530417480161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (269962067680687214290620639934799530417480161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (269962067680687214290620639934799530417480161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P03AtanP1 * (q11EdgeS002G037082P03AtanDown ^ 2)) = q11EdgeS002G037082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P03AtanDown ^ 2) 1 q11EdgeS002G037082P03AtanP1 q11EdgeS002G037082P03AtanP2 q11EdgeS002G037082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ab5897a48936587d : q11EdgeS002G037082P03AtanP3 = N3.frac (4435617811217395866767277344960470590827056155284360379493154147409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P03AtanP3_exact : (q11EdgeS002G037082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G037082P03AtanP3 = N3.frac (4435617811217395866767277344960470590827056155284360379493154147409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab5897a48936587d
  have hBridge2 : q11EdgeS002G037082P03AtanP2 = N3.frac (269962067680687214290620639934799530417480161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_02398bc581b54fac
  have hBridge3 : q11EdgeS002G037082P03AtanDown = N3.frac (128181599463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128181599463 : Int) * (128181599463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16430522440892961888369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P03AtanDown ^ 2) = (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) := pow_two q11EdgeS002G037082P03AtanDown
  have hBridge10 : (q11EdgeS002G037082P03AtanDown ^ 2) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (269962067680687214290620639934799530417480161 : Int) * (16430522440892961888369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4435617811217395866767277344960470590827056155284360379493154147409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P03AtanP2 * (q11EdgeS002G037082P03AtanDown ^ 2)) = N3.frac (4435617811217395866767277344960470590827056155284360379493154147409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4435617811217395866767277344960470590827056155284360379493154147409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4435617811217395866767277344960470590827056155284360379493154147409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P03AtanP2 * (q11EdgeS002G037082P03AtanDown ^ 2)) = q11EdgeS002G037082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P03AtanDown ^ 2) 2 q11EdgeS002G037082P03AtanP2 q11EdgeS002G037082P03AtanP3 q11EdgeS002G037082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_928175e5f0287f82 : q11EdgeS002G037082P03AtanP4 = N3.frac (72879517986431944164070857038047756464956658762983624990229112388027174748538344828585921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P03AtanP4_exact : (q11EdgeS002G037082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G037082P03AtanP4 = N3.frac (72879517986431944164070857038047756464956658762983624990229112388027174748538344828585921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_928175e5f0287f82
  have hBridge2 : q11EdgeS002G037082P03AtanP3 = N3.frac (4435617811217395866767277344960470590827056155284360379493154147409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab5897a48936587d
  have hBridge3 : q11EdgeS002G037082P03AtanDown = N3.frac (128181599463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128181599463 : Int) * (128181599463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16430522440892961888369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P03AtanDown ^ 2) = (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) := pow_two q11EdgeS002G037082P03AtanDown
  have hBridge10 : (q11EdgeS002G037082P03AtanDown ^ 2) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4435617811217395866767277344960470590827056155284360379493154147409 : Int) * (16430522440892961888369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (72879517986431944164070857038047756464956658762983624990229112388027174748538344828585921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P03AtanP3 * (q11EdgeS002G037082P03AtanDown ^ 2)) = N3.frac (72879517986431944164070857038047756464956658762983624990229112388027174748538344828585921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72879517986431944164070857038047756464956658762983624990229112388027174748538344828585921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (72879517986431944164070857038047756464956658762983624990229112388027174748538344828585921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P03AtanP3 * (q11EdgeS002G037082P03AtanDown ^ 2)) = q11EdgeS002G037082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P03AtanDown ^ 2) 3 q11EdgeS002G037082P03AtanP3 q11EdgeS002G037082P03AtanP4 q11EdgeS002G037082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_713f1a6c62c1504d : q11EdgeS002G037082P03AtanP5 = N3.frac (1197448555757532306125180027694928278052140814126776617737238821200662409407632108936481681579307009628127052849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P03AtanP5_exact : (q11EdgeS002G037082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G037082P03AtanP5 = N3.frac (1197448555757532306125180027694928278052140814126776617737238821200662409407632108936481681579307009628127052849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_713f1a6c62c1504d
  have hBridge2 : q11EdgeS002G037082P03AtanP4 = N3.frac (72879517986431944164070857038047756464956658762983624990229112388027174748538344828585921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_928175e5f0287f82
  have hBridge3 : q11EdgeS002G037082P03AtanDown = N3.frac (128181599463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128181599463 : Int) * (128181599463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16430522440892961888369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P03AtanDown ^ 2) = (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) := pow_two q11EdgeS002G037082P03AtanDown
  have hBridge10 : (q11EdgeS002G037082P03AtanDown ^ 2) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72879517986431944164070857038047756464956658762983624990229112388027174748538344828585921 : Int) * (16430522440892961888369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1197448555757532306125180027694928278052140814126776617737238821200662409407632108936481681579307009628127052849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P03AtanP4 * (q11EdgeS002G037082P03AtanDown ^ 2)) = N3.frac (1197448555757532306125180027694928278052140814126776617737238821200662409407632108936481681579307009628127052849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1197448555757532306125180027694928278052140814126776617737238821200662409407632108936481681579307009628127052849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1197448555757532306125180027694928278052140814126776617737238821200662409407632108936481681579307009628127052849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P03AtanP4 * (q11EdgeS002G037082P03AtanDown ^ 2)) = q11EdgeS002G037082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P03AtanDown ^ 2) 4 q11EdgeS002G037082P03AtanP4 q11EdgeS002G037082P03AtanP5 q11EdgeS002G037082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3d895626516f3129 : q11EdgeS002G037082P03AtanP6 = N3.frac (19674705367189001678388697729454404689556806009963329381024747955718311098267845530123699362514497064002272146558491229128697701413281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P03AtanP6_exact : (q11EdgeS002G037082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G037082P03AtanP6 = N3.frac (19674705367189001678388697729454404689556806009963329381024747955718311098267845530123699362514497064002272146558491229128697701413281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3d895626516f3129
  have hBridge2 : q11EdgeS002G037082P03AtanP5 = N3.frac (1197448555757532306125180027694928278052140814126776617737238821200662409407632108936481681579307009628127052849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_713f1a6c62c1504d
  have hBridge3 : q11EdgeS002G037082P03AtanDown = N3.frac (128181599463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128181599463 : Int) * (128181599463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16430522440892961888369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P03AtanDown ^ 2) = (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanDown) := pow_two q11EdgeS002G037082P03AtanDown
  have hBridge10 : (q11EdgeS002G037082P03AtanDown ^ 2) = N3.frac (16430522440892961888369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1197448555757532306125180027694928278052140814126776617737238821200662409407632108936481681579307009628127052849 : Int) * (16430522440892961888369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19674705367189001678388697729454404689556806009963329381024747955718311098267845530123699362514497064002272146558491229128697701413281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P03AtanP5 * (q11EdgeS002G037082P03AtanDown ^ 2)) = N3.frac (19674705367189001678388697729454404689556806009963329381024747955718311098267845530123699362514497064002272146558491229128697701413281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19674705367189001678388697729454404689556806009963329381024747955718311098267845530123699362514497064002272146558491229128697701413281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19674705367189001678388697729454404689556806009963329381024747955718311098267845530123699362514497064002272146558491229128697701413281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P03AtanP5 * (q11EdgeS002G037082P03AtanDown ^ 2)) = q11EdgeS002G037082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P03AtanDown ^ 2) 5 q11EdgeS002G037082P03AtanP5 q11EdgeS002G037082P03AtanP6 q11EdgeS002G037082P03AtanP5_exact hBridge19
def q11EdgeS002G037082P03AtanSeries : QI := ⟨((1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553 : Rat) / (5005 * 2 ^ 520)), ((1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G037082P03AtanShifted : QI := ⟨((1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553 : Rat) / (5005 * 2 ^ 520)), ((1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G037082P03AtanPositive : QI := ⟨((476669328272101574556548923203144835357874255947719742091350666236420901645452759625323556511205516593055608360728662694406644014715388818693182014146832282196259884157281173 : Rat) / (95462799072265625 * 2 ^ 520)), ((476669328272436624027192597685415550125071384618968079521306665935481365723655675337648935756959142310525093535438112119663475435546794969237161249367090065626260809774357611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G037082P03AtanValue : QI := ⟨((799751621281 : Rat) / 549755813888), ((399875810641 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a979746f33d7d69e : q11EdgeS002G037082P03AtanSeries.lo = N3.frac (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40b34c7d5558be42 : q11EdgeS002G037082P03AtanSeries.hi = N3.frac (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P03AtanSeries_exact : atser q11EdgeS002G037082P03AtanRatio = q11EdgeS002G037082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082P03AtanRatio q11EdgeS002G037082P03AtanDown q11EdgeS002G037082P03AtanUp q11EdgeS002G037082P03AtanH0 q11EdgeS002G037082P03AtanP6 q11EdgeS002G037082P03AtanSeries
    q11EdgeS002G037082P03AtanDown_exact q11EdgeS002G037082P03AtanUp_exact q11EdgeS002G037082P03AtanH0_exact q11EdgeS002G037082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P03AtanDown = N3.frac (128181599463) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082P03AtanUp = N3.frac (16022699933) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G037082P03AtanH0 = N3.frac (989698670358315341892721958266803258378969501541186714834316589431485994191484658226934935745860114017594081495851119258957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8e9ef38ed7703892
  have hBridge7 : q11EdgeS002G037082P03AtanP6 = N3.frac (19674705367189001678388697729454404689556806009963329381024747955718311098267845530123699362514497064002272146558491229128697701413281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3d895626516f3129
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (128181599463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128181599463 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G037082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (128181599463 : Int) * (989698670358315341892721958266803258378969501541186714834316589431485994191484658226934935745860114017594081495851119258957 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (126861158552933247845940790369380376954956367309245156678589169473842956588347230986154421691937482295430756289220568065131871549140091 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanH0) = N3.frac (126861158552933247845940790369380376954956367309245156678589169473842956588347230986154421691937482295430756289220568065131871549140091) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (128181599463 : Int) * (19674705367189001678388697729454404689556806009963329381024747955718311098267845530123699362514497064002272146558491229128697701413281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2521935202929556955358054795583102039437879366954710674036453954950412613652996608834270932529661699188828724012081756633773287241365954170668103 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanP6) = N3.frac (2521935202929556955358054795583102039437879366954710674036453954950412613652996608834270932529661699188828724012081756633773287241365954170668103) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2521935202929556955358054795583102039437879366954710674036453954950412613652996608834270932529661699188828724012081756633773287241365954170668103 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2521935202929556955358054795583102039437879366954710674036453954950412613652996608834270932529661699188828724012081756633773287241365954170668103 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanP6) / (13 : Rat)) = N3.frac (2521935202929556955358054795583102039437879366954710674036453954950412613652996608834270932529661699188828724012081756633773287241365954170668103) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((126861158552933247845940790369380376954956367309245156678589169473842956588347230986154421691937482295430756289220568065131871549140091 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2521935202929556955358054795583102039437879366954710674036453954950412613652996608834270932529661699188828724012081756633773287241365954170668103 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanH0) - ((q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanP6) / (13 : Rat))) = N3.frac (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((126861158552933247845940790369380376954956367309245156678589169473842956588347230986154421691937482295430756289220568065131871549140091 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2521935202929556955358054795583102039437879366954710674036453954950412613652996608834270932529661699188828724012081756633773287241365954170668103 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1993754491052232203998982442862881886713119570520679254763332943828403756857269948476067382584780612347388498058623940342008646389147040777112110733460736945863 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanH0) + ((q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanP6) / (13 : Rat))) = N3.frac (1993754491052232203998982442862881886713119570520679254763332943828403756857269948476067382584780612347388498058623940342008646389147040777112110733460736945863) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16022699933 : Int) * 1099511627776 - (128181599463 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G037082P03AtanUp - q11EdgeS002G037082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1993754491052232203998982442862881886713119570520679254763332943828403756857269948476067382584780612347388498058623940342008646389147040777112110733460736945863 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanH0) + ((q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P03AtanUp - q11EdgeS002G037082P03AtanDown)) = N3.frac (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G037082P03AtanSeries.lo = N3.frac (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a979746f33d7d69e
  have hBridge52 : q11EdgeS002G037082P03AtanSeries.hi = N3.frac (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40b34c7d5558be42
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanH0) - ((q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanP6) / (13 : Rat))) = q11EdgeS002G037082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanH0) + ((q11EdgeS002G037082P03AtanDown * q11EdgeS002G037082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P03AtanUp - q11EdgeS002G037082P03AtanDown)) = q11EdgeS002G037082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aaeb383aff789620 : q11EdgeS002G037082P03AtanShifted.lo = N3.frac (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8bb92e2be6ecade : q11EdgeS002G037082P03AtanShifted.hi = N3.frac (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P03AtanShifted_exact : atanS q11EdgeS002G037082P03AtanReduced = q11EdgeS002G037082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082P03AtanReduced q11EdgeS002G037082P03AtanRatio q11EdgeS002G037082P03AtanIndex q11EdgeS002G037082P03AtanSeries q11EdgeS002G037082P03AtanShifted
    q11EdgeS002G037082P03AtanIndex_exact q11EdgeS002G037082P03AtanRatio_exact q11EdgeS002G037082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P03AtanSeries.lo = N3.frac (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a979746f33d7d69e
  have hBridge5 : q11EdgeS002G037082P03AtanSeries.hi = N3.frac (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40b34c7d5558be42
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G037082P03AtanSeries.lo) = N3.frac (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G037082P03AtanSeries.hi) = N3.frac (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G037082P03AtanShifted.lo = N3.frac (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaeb383aff789620
  have hBridge17 : q11EdgeS002G037082P03AtanShifted.hi = N3.frac (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8bb92e2be6ecade
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G037082P03AtanSeries.lo) = q11EdgeS002G037082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G037082P03AtanSeries.hi) = q11EdgeS002G037082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G037082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ff20c7ef665516a3 : q11EdgeS002G037082P03AtanPositive.lo = N3.frac (476669328272101574556548923203144835357874255947719742091350666236420901645452759625323556511205516593055608360728662694406644014715388818693182014146832282196259884157281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a07cf1fc63e3c8a0 : q11EdgeS002G037082P03AtanPositive.hi = N3.frac (476669328272436624027192597685415550125071384618968079521306665935481365723655675337648935756959142310525093535438112119663475435546794969237161249367090065626260809774357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P03AtanPositive_exact : atanP q11EdgeS002G037082P03AtanMagnitude = q11EdgeS002G037082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082P03AtanMagnitude q11EdgeS002G037082P03AtanReduced q11EdgeS002G037082P03AtanShifted q11EdgeS002G037082P03AtanPositive
    q11EdgeS002G037082P03AtanReduced_exact q11EdgeS002G037082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P03AtanMagnitude = N3.frac (2218837106032088397831) (258673107237500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (258673107237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258673107237499999999 rfl
  have hInt7 : (1 : Int) * 258673107237500000000 < (2218837106032088397831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1960163998794588397830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082P03AtanShifted.lo = N3.frac (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaeb383aff789620
  have hBridge24 : q11EdgeS002G037082P03AtanShifted.hi = N3.frac (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8bb92e2be6ecade
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1993754491067856555493313983980946780848234367880950988467371124438453837440194934028860309513482744393221275374278874132271286536738757895386948601418719276743 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (476669328272101574556548923203144835357874255947719742091350666236420901645452759625323556511205516593055608360728662694406644014715388818693182014146832282196259884157281173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P03AtanShifted.hi) = N3.frac (476669328272101574556548923203144835357874255947719742091350666236420901645452759625323556511205516593055608360728662694406644014715388818693182014146832282196259884157281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1993754491050290313892726684007256184520520581950312087650777816609395687311958130763554575195978223729340658550248542224519343436539035345936258948749322506553 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (476669328272436624027192597685415550125071384618968079521306665935481365723655675337648935756959142310525093535438112119663475435546794969237161249367090065626260809774357611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P03AtanShifted.lo) = N3.frac (476669328272436624027192597685415550125071384618968079521306665935481365723655675337648935756959142310525093535438112119663475435546794969237161249367090065626260809774357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082P03AtanPositive.lo = N3.frac (476669328272101574556548923203144835357874255947719742091350666236420901645452759625323556511205516593055608360728662694406644014715388818693182014146832282196259884157281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff20c7ef665516a3
  have hBridge46 : q11EdgeS002G037082P03AtanPositive.hi = N3.frac (476669328272436624027192597685415550125071384618968079521306665935481365723655675337648935756959142310525093535438112119663475435546794969237161249367090065626260809774357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a07cf1fc63e3c8a0
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (476669328272101574556548923203144835357874255947719742091350666236420901645452759625323556511205516593055608360728662694406644014715388818693182014146832282196259884157281173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (476669328272101574556548923203144835357874255947719742091350666236420901645452759625323556511205516593055608360728662694406644014715388818693182014146832282196259884157281173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P03AtanShifted.hi) = q11EdgeS002G037082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (476669328272436624027192597685415550125071384618968079521306665935481365723655675337648935756959142310525093535438112119663475435546794969237161249367090065626260809774357611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (476669328272436624027192597685415550125071384618968079521306665935481365723655675337648935756959142310525093535438112119663475435546794969237161249367090065626260809774357611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P03AtanShifted.lo) = q11EdgeS002G037082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082P03AtanValue_exact : atanI q11EdgeS002G037082P03AtanArgument = q11EdgeS002G037082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082P03AtanArgument q11EdgeS002G037082P03AtanMagnitude q11EdgeS002G037082P03AtanPositive q11EdgeS002G037082P03AtanValue
    q11EdgeS002G037082P03AtanMagnitude_exact q11EdgeS002G037082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P03AtanArgument = N3.frac (2218837106032088397831) (258673107237500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (258673107237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258673107237499999999 rfl
  have hInt7 : (0 : Int) * 258673107237500000000 ≤ (2218837106032088397831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218837106032088397831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P03AtanPositive.lo = N3.frac (476669328272101574556548923203144835357874255947719742091350666236420901645452759625323556511205516593055608360728662694406644014715388818693182014146832282196259884157281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff20c7ef665516a3
  have hBridge10 : q11EdgeS002G037082P03AtanPositive.hi = N3.frac (476669328272436624027192597685415550125071384618968079521306665935481365723655675337648935756959142310525093535438112119663475435546794969237161249367090065626260809774357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a07cf1fc63e3c8a0
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1599503242562 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (476669328272101574556548923203144835357874255947719742091350666236420901645452759625323556511205516593055608360728662694406644014715388818693182014146832282196259884157281173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13187963315041410275921523349318285432845132007350099051117723565644548331288627772887868990534763769121692557629650258667293982202241894604497323321358328901416527748661248 rfl
  have hInt13 : (476669328272101574556548923203144835357874255947719742091350666236420901645452759625323556511205516593055608360728662694406644014715388818693182014146832282196259884157281173 : Int) * 1099511627776 < ((1599503242562 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 314478436535362390912398765303124389704040736801560686376159742380778444688819295170927467251288242361682064523539112849355353398040885950033688288375179271098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G037082P03AtanPositive.lo) = N3.frac (1599503242562) 1099511627776 := root129_rdn_cert (1599503242562 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1599503242564 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (476669328272436624027192597685415550125071384618968079521306665935481365723655675337648935756959142310525093535438112119663475435546794969237161249367090065626260809774357611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53912352317551265566948881072791444693538720743068926795177254090084770999384985484168681217441281691804420889347249533006898449547830843335537061078819007319828135344603135 rfl
  have hInt17 : (476669328272436624027192597685415550125071384618968079521306665935481365723655675337648935756959142310525093535438112119663475435546794969237161249367090065626260809774357611 : Int) * 1099511627776 ≤ (1599503242564 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 273754047532852535621371407579651230443347148065841858632100211856338222020722937459646655024381724438999336191821513575015748930695297001302648550617718592680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G037082P03AtanPositive.hi) = N3.frac (1599503242564) 1099511627776 := root129_rup_cert (1599503242564 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082P03AtanValue.lo = N3.frac (799751621281) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G037082P03AtanValue.hi = N3.frac (399875810641) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1599503242562 : Int) * 549755813888 = (799751621281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082P03AtanPositive.lo) = q11EdgeS002G037082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1599503242564 : Int) * 274877906944 = (399875810641 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082P03AtanPositive.hi) = q11EdgeS002G037082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082P03 : EV := ⟨⟨((-499364132479 : Rat) / 1099511627776), ((-62420516559 : Rat) / 137438953472)⟩, ⟨((1258845248179 : Rat) / 2199023255552), ((629422624093 : Rat) / 1099511627776)⟩, ⟨((799751621281 : Rat) / 549755813888), ((399875810641 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G037082P03AtU_exact : edge q11EdgeS002G037082P03U q11EdgeS002G037082Y = q11EdgeS002G037082P03 := by
  refine q11Edge082_exact q11EdgeS002G037082P03U q11EdgeS002G037082Y q11EdgeS002G037082P03LogArgument q11EdgeS002G037082P03AtanArgument q11EdgeS002G037082P03LogValue q11EdgeS002G037082P03AtanValue q11EdgeS002G037082P03
    q11EdgeS002G037082P03LogArgument_exact q11EdgeS002G037082P03AtanArgument_exact q11EdgeS002G037082P03LogValue_exact q11EdgeS002G037082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P03U = N3.frac (2218837106032088397831) (1260207551558193501250) := rfl
  have hBridge5 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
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
  have hInt17 : 0 < (1260207551558193501250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260207551558193501249 rfl
  have hInt18 : (0 : Int) * 1260207551558193501250 ≤ (2218837106032088397831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218837106032088397831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082P03LogValue.lo = N3.frac (1258845248179) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G037082P03LogValue.hi = N3.frac (629422624093) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1258845248179 : Int) * (2199023255552 : Int) = (1258845248179 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P03LogValue.lo) = N3.frac (1258845248179) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (629422624093 : Int) * (1099511627776 : Int) = (629422624093 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P03LogValue.hi) = N3.frac (629422624093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082P03AtanValue.lo = N3.frac (799751621281) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G037082P03AtanValue.hi = N3.frac (399875810641) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1258845248179 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-940178007373 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P03LogValue.lo) - (1 : Rat)) = N3.frac (-940178007373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260207551558193501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2771225712698713563498744381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2218837106032088397831 : Int) * (-940178007373 : Int) * (2771225712698713563498744381440000 : Int) = (-2086101849034522788470541675207963 : Int) * 1260207551558193501250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2086101849034522788470541675207963) (2771225712698713563498744381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (799751621281 : Int) * (4330040176091739942966788096 : Int) = (1292963980593653750757734375 : Int) * 1008166041246554801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082P03AtanValue.lo) = N3.frac (1292963980593653750757734375) (4330040176091739942966788096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2771225712698713563498744381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2771225712698713563498744381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2086101849034522788470541675207963 : Int) * 4330040176091739942966788096 + (1292963980593653750757734375 : Int) * 2771225712698713563498744381440000) * (2771225712698713563498744381440000 : Int) = (-1258604901454584387985591675207963 : Int) * 2771225712698713563498744381440000 * 4330040176091739942966788096 := rfl
  have hBridge57 : ((q11EdgeS002G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P03AtanValue.lo)) = N3.frac (-1258604901454584387985591675207963) (2771225712698713563498744381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((629422624093 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-470089003683 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P03LogValue.hi) - (1 : Rat)) = N3.frac (-470089003683) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260207551558193501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (106585604334565906288413245440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2218837106032088397831 : Int) * (-470089003683 : Int) * (106585604334565906288413245440000 : Int) = (-80234686500730420335704502170121 : Int) * 1260207551558193501250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P03LogValue.hi) - (1 : Rat))) = N3.frac (-80234686500730420335704502170121) (106585604334565906288413245440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2165020088045869971483394048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (399875810641 : Int) * (2165020088045869971483394048 : Int) = (646481990297635228838984375 : Int) * 1008166041246554801 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082P03AtanValue.hi) = N3.frac (646481990297635228838984375) (2165020088045869971483394048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (106585604334565906288413245440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2165020088045869971483394048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1385612856349356781749372190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-80234686500730420335704502170121 : Int) * 2165020088045869971483394048 + (646481990297635228838984375 : Int) * 106585604334565906288413245440000) * (1385612856349356781749372190720000 : Int) = (-629302450719008917907208528211573 : Int) * 106585604334565906288413245440000 * 2165020088045869971483394048 := rfl
  have hBridge77 : ((q11EdgeS002G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P03AtanValue.hi)) = N3.frac (-629302450719008917907208528211573) (1385612856349356781749372190720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2771225712698713563498744381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-499364132479 : Int) * 2771225712698713563498744381440000 ≤ (-1258604901454584387985591675207963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109441964266527601178967342579712 rfl
  have hInt80 : (-1258604901454584387985591675207963 : Int) * 1099511627776 < ((-499364132479 : Int)+1) * 2771225712698713563498744381440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2661783748432185962319777038860287 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P03AtanValue.lo))) = N3.frac (-499364132479) 1099511627776 := root129_rdn_cert (-499364132479 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1385612856349356781749372190720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-499364132472 : Int)-1) * 1385612856349356781749372190720000 < (-629302450719008917907208528211573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 848602216219239153108453899108351 rfl
  have hInt84 : (-629302450719008917907208528211573 : Int) * 1099511627776 ≤ (-499364132472 : Int) * 1385612856349356781749372190720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 537010640130117628640918291611648 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P03AtanValue.hi))) = N3.frac (-499364132472) 1099511627776 := root129_rup_cert (-499364132472 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082P03.g.lo = N3.frac (-499364132479) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-499364132479 : Int) * 1099511627776 = (-499364132479 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P03AtanValue.lo))) = q11EdgeS002G037082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082P03.g.hi = N3.frac (-62420516559) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-499364132472 : Int) * 137438953472 = (-62420516559 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P03AtanValue.hi))) = q11EdgeS002G037082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082P03.l.lo = N3.frac (1258845248179) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1258845248179 : Int) * 2199023255552 = (1258845248179 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P03LogValue.lo) = q11EdgeS002G037082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082P03.l.hi = N3.frac (629422624093) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (629422624093 : Int) * 1099511627776 = (629422624093 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P03LogValue.hi) = q11EdgeS002G037082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082P03.a.lo = N3.frac (799751621281) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (799751621281 : Int) * 549755813888 = (799751621281 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G037082P03AtanValue.lo = q11EdgeS002G037082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082P03.a.hi = N3.frac (399875810641) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (399875810641 : Int) * 274877906944 = (399875810641 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G037082P03AtanValue.hi = q11EdgeS002G037082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082P03_exact : edge (q11EdgeS002G037082X - pinnedEdge 3) q11EdgeS002G037082Y = q11EdgeS002G037082P03 := by
  rw [q11EdgeS002G037082P03U_exact]
  exact q11EdgeS002G037082P03AtU_exact

end Li2Lean.P0.Q11Data
end
