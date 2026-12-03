/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G029.Coordinates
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
def q11EdgeS004G029082P06U : Rat := ((351182871389758761921 : Rat) / 389284149374231645000)
def q11EdgeS004G029082P06LogArgument : Rat := ((249161833449245896152212652876190759610241 : Rat) / 151542148954019096045439534119406025000000)
def q11EdgeS004G029082P06AtanArgument : Rat := ((117060957129919587307 : Rat) / 118242887637500000000)
theorem q11EdgeS004G029082P06U_exact : q11EdgeS004G029082X - pinnedEdge 6 = q11EdgeS004G029082P06U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740467020763990406921 : Int) * 32 - (32 : Int) * 389284149374231645000) * (389284149374231645000 : Int) = (351182871389758761921 : Int) * 389284149374231645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G029082X - pinnedEdge 6) = N3.frac (351182871389758761921) (389284149374231645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082P06U = N3.frac (351182871389758761921) (389284149374231645000) := rfl
  have hInt9 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (351182871389758761921 : Int) * 389284149374231645000 = (351182871389758761921 : Int) * 389284149374231645000 := rfl
  have hBridge12 : (q11EdgeS004G029082X - pinnedEdge 6) = q11EdgeS004G029082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G029082P06LogArgument_exact : q11EdgeS004G029082P06U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082P06LogArgument := by
  have hBridge1 : q11EdgeS004G029082P06U = N3.frac (351182871389758761921) (389284149374231645000) := rfl
  have hInt2 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (351182871389758761921 : Int) * (351182871389758761921 : Int) * (151542148954019096045439534119406025000000 : Int) = (123329409157555843169556402876190759610241 : Int) * 389284149374231645000 * 389284149374231645000 := rfl
  have hBridge6 : (q11EdgeS004G029082P06U * q11EdgeS004G029082P06U) = N3.frac (123329409157555843169556402876190759610241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P06U ^ 2) = (q11EdgeS004G029082P06U * q11EdgeS004G029082P06U) := pow_two q11EdgeS004G029082P06U
  have hBridge8 : (q11EdgeS004G029082P06U ^ 2) = N3.frac (123329409157555843169556402876190759610241) (151542148954019096045439534119406025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt10 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70945732582500000 : Int) * (70945732582500000 : Int) * (6061685958160763841817581364776241 : Int) = (5033296971667602119306250000000000 : Int) * 77856829874846329 * 77856829874846329 := rfl
  have hBridge14 : (q11EdgeS004G029082Y * q11EdgeS004G029082Y) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G029082Y ^ 2) = (q11EdgeS004G029082Y * q11EdgeS004G029082Y) := pow_two q11EdgeS004G029082Y
  have hBridge16 : (q11EdgeS004G029082Y ^ 2) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := hBridge15.trans hBridge14
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((123329409157555843169556402876190759610241 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 151542148954019096045439534119406025000000) * (151542148954019096045439534119406025000000 : Int) = (249161833449245896152212652876190759610241 : Int) * 151542148954019096045439534119406025000000 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082P06U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (249161833449245896152212652876190759610241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082P06LogArgument = N3.frac (249161833449245896152212652876190759610241) (151542148954019096045439534119406025000000) := rfl
  have hInt23 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249161833449245896152212652876190759610241 : Int) * 151542148954019096045439534119406025000000 = (249161833449245896152212652876190759610241 : Int) * 151542148954019096045439534119406025000000 := rfl
  have hBridge26 : ((q11EdgeS004G029082P06U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082P06AtanArgument_exact : q11EdgeS004G029082P06U / q11EdgeS004G029082Y = q11EdgeS004G029082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G029082P06U = N3.frac (351182871389758761921) (389284149374231645000) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (351182871389758761921 : Int) * 77856829874846329 * (118242887637500000000 : Int) = (117060957129919587307 : Int) * 389284149374231645000 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082P06U / q11EdgeS004G029082Y) = N3.frac (117060957129919587307) (118242887637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082P06AtanArgument = N3.frac (117060957129919587307) (118242887637500000000) := rfl
  have hInt10 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (117060957129919587307 : Int) * 118242887637500000000 = (117060957129919587307 : Int) * 118242887637500000000 := rfl
  have hBridge13 : (q11EdgeS004G029082P06U / q11EdgeS004G029082Y) = q11EdgeS004G029082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082P06LogK : Int := 1
def q11EdgeS004G029082P06LogDown : Rat := ((903894840367 : Rat) / 1099511627776)
def q11EdgeS004G029082P06LogUp : Rat := ((56493427523 : Rat) / 68719476736)
def q11EdgeS004G029082P06LogY : Rat := ((-195616787409 : Rat) / 2003406468143)
theorem q11EdgeS004G029082P06LogK_exact : logRed q11EdgeS004G029082P06LogArgument = q11EdgeS004G029082P06LogK := by
  have hBridge1 : q11EdgeS004G029082P06LogArgument = N3.frac (249161833449245896152212652876190759610241) (151542148954019096045439534119406025000000) := rfl
  have hInt2 : (151542148954019096045439534119406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (52095477824334886605578043618987407783361 : Int) * 249161833449245896152212652876190759610241 + (-85654089365357122061056728391510907667365 : Int) * 151542148954019096045439534119406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082P06LogArgument.num = (249161833449245896152212652876190759610241 : Int) ∧ q11EdgeS004G029082P06LogArgument.den = (151542148954019096045439534119406025000000 : Nat) := N3.canonical hInt2 (52095477824334886605578043618987407783361) (-85654089365357122061056728391510907667365) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 249161833449245896152212652876190759610241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (249161833449245896152212652876190759610241 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 249161833449245896152212652876190759610241 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 151542148954019096045439534119406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (151542148954019096045439534119406025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 151542148954019096045439534119406025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (303084297908038192090879068238812050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249161833449245896152212652876190759610241 : Int) * 1 * (303084297908038192090879068238812050000000 : Int) = (249161833449245896152212652876190759610241 : Int) * 151542148954019096045439534119406025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082P06LogArgument / pow2z (1 : Int)) = N3.frac (249161833449245896152212652876190759610241) (303084297908038192090879068238812050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (303084297908038192090879068238812050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303084297908038192090879068238812049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (249161833449245896152212652876190759610241 : Int) * 3 ≤ (4 : Int) * 303084297908038192090879068238812050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 464851691284415079906878314326675921169277 rfl
  have hBridge42 : (q11EdgeS004G029082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (303084297908038192090879068238812050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303084297908038192090879068238812049999999 rfl
  have hInt45 : (2 : Int) * 303084297908038192090879068238812050000000 ≤ (249161833449245896152212652876190759610241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141316904531661304274879822150948178830723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G029082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G029082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 249161833449245896152212652876190759610241 : Int) - (Nat.log2 151542148954019096045439534119406025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G029082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G029082P06LogDown_exact : rdn (q11EdgeS004G029082P06LogArgument / pow2z q11EdgeS004G029082P06LogK) = q11EdgeS004G029082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G029082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P06LogArgument = N3.frac (249161833449245896152212652876190759610241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (303084297908038192090879068238812050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (249161833449245896152212652876190759610241 : Int) * 1 * (303084297908038192090879068238812050000000 : Int) = (249161833449245896152212652876190759610241 : Int) * 151542148954019096045439534119406025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P06LogArgument / pow2z q11EdgeS004G029082P06LogK) = N3.frac (249161833449245896152212652876190759610241) (303084297908038192090879068238812050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (303084297908038192090879068238812050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (903894840367 : Int) * 303084297908038192090879068238812050000000 ≤ (249161833449245896152212652876190759610241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102506271882771685581032524879974879654016 rfl
  have hInt18 : (249161833449245896152212652876190759610241 : Int) * 1099511627776 < ((903894840367 : Int)+1) * 303084297908038192090879068238812050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200578026025266506509846543358837170345983 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082P06LogArgument / pow2z q11EdgeS004G029082P06LogK)) = N3.frac (903894840367) 1099511627776 := root129_rdn_cert (903894840367 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P06LogDown = N3.frac (903894840367) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (903894840367 : Int) * 1099511627776 = (903894840367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082P06LogArgument / pow2z q11EdgeS004G029082P06LogK)) = q11EdgeS004G029082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P06LogUp_exact : rup (q11EdgeS004G029082P06LogArgument / pow2z q11EdgeS004G029082P06LogK) = q11EdgeS004G029082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G029082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P06LogArgument = N3.frac (249161833449245896152212652876190759610241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (303084297908038192090879068238812050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (249161833449245896152212652876190759610241 : Int) * 1 * (303084297908038192090879068238812050000000 : Int) = (249161833449245896152212652876190759610241 : Int) * 151542148954019096045439534119406025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P06LogArgument / pow2z q11EdgeS004G029082P06LogK) = N3.frac (249161833449245896152212652876190759610241) (303084297908038192090879068238812050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (303084297908038192090879068238812050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((903894840368 : Int)-1) * 303084297908038192090879068238812050000000 < (249161833449245896152212652876190759610241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102506271882771685581032524879974879654015 rfl
  have hInt18 : (249161833449245896152212652876190759610241 : Int) * 1099511627776 ≤ (903894840368 : Int) * 303084297908038192090879068238812050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200578026025266506509846543358837170345984 rfl
  have hBridge19 : (rup (q11EdgeS004G029082P06LogArgument / pow2z q11EdgeS004G029082P06LogK)) = N3.frac (903894840368) 1099511627776 := root129_rup_cert (903894840368 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P06LogUp = N3.frac (56493427523) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (903894840368 : Int) * 68719476736 = (56493427523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082P06LogArgument / pow2z q11EdgeS004G029082P06LogK)) = q11EdgeS004G029082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P06LogY_exact : logCoordinate q11EdgeS004G029082P06LogDown = q11EdgeS004G029082P06LogY := by
  have hBridge1 : q11EdgeS004G029082P06LogDown = N3.frac (903894840367) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((903894840367 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-195616787409 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082P06LogDown - (1 : Rat)) = N3.frac (-195616787409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((903894840367 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2003406468143 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082P06LogDown + (1 : Rat)) = N3.frac (2003406468143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-195616787409 : Int) * 1099511627776 * (2003406468143 : Int) = (-195616787409 : Int) * 1099511627776 * (2003406468143 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082P06LogDown - (1 : Rat)) / (q11EdgeS004G029082P06LogDown + (1 : Rat))) = N3.frac (-195616787409) (2003406468143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082P06LogDown = ((q11EdgeS004G029082P06LogDown - (1 : Rat)) / (q11EdgeS004G029082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082P06LogDown = N3.frac (-195616787409) (2003406468143) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082P06LogY = N3.frac (-195616787409) (2003406468143) := rfl
  have hInt23 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-195616787409 : Int) * 2003406468143 = (-195616787409 : Int) * 2003406468143 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082P06LogDown = q11EdgeS004G029082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082P06LogH0 : Rat := ((402288266367199711050835150388880073480092501689253312193105520958481730912369688129996611914027463793750895468578276354242188 : Rat) / 401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865)
def q11EdgeS004G029082P06LogH1 : Rat := ((100486449875295496191282117845592517171781190974690201098168660253673643159915882047408597624732457249 : Rat) / 299732997538740762582622868683422764707117757565787801684618807480054515648679132256959348660188337155)
def q11EdgeS004G029082P06LogH2 : Rat := ((5012733547107967428366493956565184818392637923974131568129367065712595146848 : Rat) / 24892880775143030118047108844158611669992503691316529697064579018761511296865)
def q11EdgeS004G029082P06LogH3 : Rat := ((178526403495040265927355965372969364013362921211895 : Rat) / 1240415006103012248861888514253962465363920540251277)
def q11EdgeS004G029082P06LogH4 : Rat := ((44494405590215263120952468 : Rat) / 397350110183123718112976451)
def q11EdgeS004G029082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P06LogP1 : Rat := ((38265927516217900933281 : Rat) / 4013637476597209273868449)
def q11EdgeS004G029082P06LogP2 : Rat := ((1464281208676442292893246476936716730813424961 : Rat) / 16109285793545613621582967717583928121609357665601)
def q11EdgeS004G029082P06LogP3 : Rat := ((56032078594572679318566239102762946101357479094951299425285961027041 : Rat) / 64656833182189688618304178815996393948032477120302674537830075373406522849)
def q11EdgeS004G029082P06LogP4 : Rat := ((2144119458082942740017599708195952081456470326273082600473804377593165311798255227177851521 : Rat) / 259509088778130530374565254271361701045123599624058702757245720761951961600587993296068700138691201)
def q11EdgeS004G029082P06LogP5 : Rat := ((82046719769114292836474128180285771796403992437746368629482372842855602784947748184423534717585842358198345370401 : Rat) / 1041575404237496980402561622735383611033537333211052923647989671543693636721266539527145589296200506282909013887453107817249)
def q11EdgeS004G029082P06LogP6 : Rat := ((3139593831628369842010451707203932368975207375975536502239888139821132224557694912872531516815854635708563252107982799211836343533215681 : Rat) / 4180506077149505575824470704650668381665535489845356202776734113354845671950496196014469745334514402561807622335030297717737970166198656180759076801)
theorem q11EdgeS004G029082P06LogH6_exact : hsum (q11EdgeS004G029082P06LogY ^ 2) 6 0 = q11EdgeS004G029082P06LogH6 := by
  have hBridge1 : q11EdgeS004G029082P06LogY = N3.frac (-195616787409) (2003406468143) := rfl
  have hInt2 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-195616787409 : Int) * (-195616787409 : Int) * (4013637476597209273868449 : Int) = (38265927516217900933281 : Int) * 2003406468143 * 2003406468143 := rfl
  have hBridge6 : (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) = N3.frac (38265927516217900933281) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P06LogY ^ 2) = (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) := pow_two q11EdgeS004G029082P06LogY
  have hBridge8 : (q11EdgeS004G029082P06LogY ^ 2) = N3.frac (38265927516217900933281) (4013637476597209273868449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082P06LogH5_exact : hsum (q11EdgeS004G029082P06LogY ^ 2) 5 1 = q11EdgeS004G029082P06LogH5 := by
  have hBridge1 : q11EdgeS004G029082P06LogY = N3.frac (-195616787409) (2003406468143) := rfl
  have hInt2 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-195616787409 : Int) * (-195616787409 : Int) * (4013637476597209273868449 : Int) = (38265927516217900933281 : Int) * 2003406468143 * 2003406468143 := rfl
  have hBridge6 : (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) = N3.frac (38265927516217900933281) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P06LogY ^ 2) = (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) := pow_two q11EdgeS004G029082P06LogY
  have hBridge8 : (q11EdgeS004G029082P06LogY ^ 2) = N3.frac (38265927516217900933281) (4013637476597209273868449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38265927516217900933281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4013637476597209273868449 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH6)) = q11EdgeS004G029082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P06LogY ^ 2) 5 0 q11EdgeS004G029082P06LogH6 q11EdgeS004G029082P06LogH5 q11EdgeS004G029082P06LogH6_exact hBridge32
theorem q11EdgeS004G029082P06LogH4_exact : hsum (q11EdgeS004G029082P06LogY ^ 2) 4 2 = q11EdgeS004G029082P06LogH4 := by
  have hBridge1 : q11EdgeS004G029082P06LogY = N3.frac (-195616787409) (2003406468143) := rfl
  have hInt2 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-195616787409 : Int) * (-195616787409 : Int) * (4013637476597209273868449 : Int) = (38265927516217900933281 : Int) * 2003406468143 * 2003406468143 := rfl
  have hBridge6 : (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) = N3.frac (38265927516217900933281) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P06LogY ^ 2) = (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) := pow_two q11EdgeS004G029082P06LogY
  have hBridge8 : (q11EdgeS004G029082P06LogY ^ 2) = N3.frac (38265927516217900933281) (4013637476597209273868449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P06LogH4 = N3.frac (44494405590215263120952468) (397350110183123718112976451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44150012242569302012552939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38265927516217900933281 : Int) * (1 : Int) * (44150012242569302012552939 : Int) = (38265927516217900933281 : Int) * 4013637476597209273868449 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH5) = N3.frac (38265927516217900933281) (44150012242569302012552939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44150012242569302012552939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (397350110183123718112976451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44150012242569302012552939 + (38265927516217900933281 : Int) * 9) * (397350110183123718112976451 : Int) = (44494405590215263120952468 : Int) * 9 * 44150012242569302012552939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH5)) = N3.frac (44494405590215263120952468) (397350110183123718112976451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (397350110183123718112976451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (397350110183123718112976451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44494405590215263120952468 : Int) * 397350110183123718112976451 = (44494405590215263120952468 : Int) * 397350110183123718112976451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH5)) = q11EdgeS004G029082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P06LogY ^ 2) 4 1 q11EdgeS004G029082P06LogH5 q11EdgeS004G029082P06LogH4 q11EdgeS004G029082P06LogH5_exact hBridge32
theorem q11EdgeS004G029082P06LogH3_exact : hsum (q11EdgeS004G029082P06LogY ^ 2) 3 3 = q11EdgeS004G029082P06LogH3 := by
  have hBridge1 : q11EdgeS004G029082P06LogY = N3.frac (-195616787409) (2003406468143) := rfl
  have hInt2 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-195616787409 : Int) * (-195616787409 : Int) * (4013637476597209273868449 : Int) = (38265927516217900933281 : Int) * 2003406468143 * 2003406468143 := rfl
  have hBridge6 : (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) = N3.frac (38265927516217900933281) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P06LogY ^ 2) = (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) := pow_two q11EdgeS004G029082P06LogY
  have hBridge8 : (q11EdgeS004G029082P06LogY ^ 2) = N3.frac (38265927516217900933281) (4013637476597209273868449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P06LogH3 = N3.frac (178526403495040265927355965372969364013362921211895) (1240415006103012248861888514253962465363920540251277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P06LogH4 = N3.frac (44494405590215263120952468) (397350110183123718112976451) := rfl
  have hInt19 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (397350110183123718112976451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177202143729001749837412644893423209337702934321611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38265927516217900933281 : Int) * (44494405590215263120952468 : Int) * (177202143729001749837412644893423209337702934321611 : Int) = (189179966576930869991902925649450667951426698612 : Int) * 4013637476597209273868449 * 397350110183123718112976451 := rfl
  have hBridge23 : ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH4) = N3.frac (189179966576930869991902925649450667951426698612) (177202143729001749837412644893423209337702934321611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177202143729001749837412644893423209337702934321611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1240415006103012248861888514253962465363920540251277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177202143729001749837412644893423209337702934321611 + (189179966576930869991902925649450667951426698612 : Int) * 7) * (1240415006103012248861888514253962465363920540251277 : Int) = (178526403495040265927355965372969364013362921211895 : Int) * 7 * 177202143729001749837412644893423209337702934321611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH4)) = N3.frac (178526403495040265927355965372969364013362921211895) (1240415006103012248861888514253962465363920540251277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1240415006103012248861888514253962465363920540251277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1240415006103012248861888514253962465363920540251277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178526403495040265927355965372969364013362921211895 : Int) * 1240415006103012248861888514253962465363920540251277 = (178526403495040265927355965372969364013362921211895 : Int) * 1240415006103012248861888514253962465363920540251277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH4)) = q11EdgeS004G029082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P06LogY ^ 2) 3 2 q11EdgeS004G029082P06LogH4 q11EdgeS004G029082P06LogH3 q11EdgeS004G029082P06LogH4_exact hBridge32
theorem q11EdgeS004G029082P06LogH2_exact : hsum (q11EdgeS004G029082P06LogY ^ 2) 2 4 = q11EdgeS004G029082P06LogH2 := by
  have hBridge1 : q11EdgeS004G029082P06LogY = N3.frac (-195616787409) (2003406468143) := rfl
  have hInt2 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-195616787409 : Int) * (-195616787409 : Int) * (4013637476597209273868449 : Int) = (38265927516217900933281 : Int) * 2003406468143 * 2003406468143 := rfl
  have hBridge6 : (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) = N3.frac (38265927516217900933281) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P06LogY ^ 2) = (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) := pow_two q11EdgeS004G029082P06LogY
  have hBridge8 : (q11EdgeS004G029082P06LogY ^ 2) = N3.frac (38265927516217900933281) (4013637476597209273868449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P06LogH2 = N3.frac (5012733547107967428366493956565184818392637923974131568129367065712595146848) (24892880775143030118047108844158611669992503691316529697064579018761511296865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P06LogH3 = N3.frac (178526403495040265927355965372969364013362921211895) (1240415006103012248861888514253962465363920540251277) := rfl
  have hInt19 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1240415006103012248861888514253962465363920540251277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4978576155028606023609421768831722333998500738263305939412915803752302259373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38265927516217900933281 : Int) * (178526403495040265927355965372969364013362921211895 : Int) * (4978576155028606023609421768831722333998500738263305939412915803752302259373 : Int) = (6831478415872280951414437546692496878827437142165125743290252392058577495 : Int) * 4013637476597209273868449 * 1240415006103012248861888514253962465363920540251277 := rfl
  have hBridge23 : ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH3) = N3.frac (6831478415872280951414437546692496878827437142165125743290252392058577495) (4978576155028606023609421768831722333998500738263305939412915803752302259373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4978576155028606023609421768831722333998500738263305939412915803752302259373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24892880775143030118047108844158611669992503691316529697064579018761511296865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4978576155028606023609421768831722333998500738263305939412915803752302259373 + (6831478415872280951414437546692496878827437142165125743290252392058577495 : Int) * 5) * (24892880775143030118047108844158611669992503691316529697064579018761511296865 : Int) = (5012733547107967428366493956565184818392637923974131568129367065712595146848 : Int) * 5 * 4978576155028606023609421768831722333998500738263305939412915803752302259373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH3)) = N3.frac (5012733547107967428366493956565184818392637923974131568129367065712595146848) (24892880775143030118047108844158611669992503691316529697064579018761511296865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24892880775143030118047108844158611669992503691316529697064579018761511296865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24892880775143030118047108844158611669992503691316529697064579018761511296865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5012733547107967428366493956565184818392637923974131568129367065712595146848 : Int) * 24892880775143030118047108844158611669992503691316529697064579018761511296865 = (5012733547107967428366493956565184818392637923974131568129367065712595146848 : Int) * 24892880775143030118047108844158611669992503691316529697064579018761511296865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH3)) = q11EdgeS004G029082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P06LogY ^ 2) 2 3 q11EdgeS004G029082P06LogH3 q11EdgeS004G029082P06LogH2 q11EdgeS004G029082P06LogH3_exact hBridge32
theorem q11EdgeS004G029082P06LogH1_exact : hsum (q11EdgeS004G029082P06LogY ^ 2) 1 5 = q11EdgeS004G029082P06LogH1 := by
  have hBridge1 : q11EdgeS004G029082P06LogY = N3.frac (-195616787409) (2003406468143) := rfl
  have hInt2 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-195616787409 : Int) * (-195616787409 : Int) * (4013637476597209273868449 : Int) = (38265927516217900933281 : Int) * 2003406468143 * 2003406468143 := rfl
  have hBridge6 : (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) = N3.frac (38265927516217900933281) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P06LogY ^ 2) = (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) := pow_two q11EdgeS004G029082P06LogY
  have hBridge8 : (q11EdgeS004G029082P06LogY ^ 2) = N3.frac (38265927516217900933281) (4013637476597209273868449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P06LogH1 = N3.frac (100486449875295496191282117845592517171781190974690201098168660253673643159915882047408597624732457249) (299732997538740762582622868683422764707117757565787801684618807480054515648679132256959348660188337155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P06LogH2 = N3.frac (5012733547107967428366493956565184818392637923974131568129367065712595146848) (24892880775143030118047108844158611669992503691316529697064579018761511296865) := rfl
  have hInt19 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24892880775143030118047108844158611669992503691316529697064579018761511296865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99910999179580254194207622894474254902372585855262600561539602493351505216226377418986449553396112385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38265927516217900933281 : Int) * (5012733547107967428366493956565184818392637923974131568129367065712595146848 : Int) * (99910999179580254194207622894474254902372585855262600561539602493351505216226377418986449553396112385 : Int) = (191816898571747332358164983706087423136201706475866845543019253440712647896501542807382690445448288 : Int) * 4013637476597209273868449 * 24892880775143030118047108844158611669992503691316529697064579018761511296865 := rfl
  have hBridge23 : ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH2) = N3.frac (191816898571747332358164983706087423136201706475866845543019253440712647896501542807382690445448288) (99910999179580254194207622894474254902372585855262600561539602493351505216226377418986449553396112385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99910999179580254194207622894474254902372585855262600561539602493351505216226377418986449553396112385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (299732997538740762582622868683422764707117757565787801684618807480054515648679132256959348660188337155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99910999179580254194207622894474254902372585855262600561539602493351505216226377418986449553396112385 + (191816898571747332358164983706087423136201706475866845543019253440712647896501542807382690445448288 : Int) * 3) * (299732997538740762582622868683422764707117757565787801684618807480054515648679132256959348660188337155 : Int) = (100486449875295496191282117845592517171781190974690201098168660253673643159915882047408597624732457249 : Int) * 3 * 99910999179580254194207622894474254902372585855262600561539602493351505216226377418986449553396112385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH2)) = N3.frac (100486449875295496191282117845592517171781190974690201098168660253673643159915882047408597624732457249) (299732997538740762582622868683422764707117757565787801684618807480054515648679132256959348660188337155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (299732997538740762582622868683422764707117757565787801684618807480054515648679132256959348660188337155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299732997538740762582622868683422764707117757565787801684618807480054515648679132256959348660188337155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100486449875295496191282117845592517171781190974690201098168660253673643159915882047408597624732457249 : Int) * 299732997538740762582622868683422764707117757565787801684618807480054515648679132256959348660188337155 = (100486449875295496191282117845592517171781190974690201098168660253673643159915882047408597624732457249 : Int) * 299732997538740762582622868683422764707117757565787801684618807480054515648679132256959348660188337155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH2)) = q11EdgeS004G029082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P06LogY ^ 2) 1 4 q11EdgeS004G029082P06LogH2 q11EdgeS004G029082P06LogH1 q11EdgeS004G029082P06LogH2_exact hBridge32
theorem q11EdgeS004G029082P06LogH0_exact : hsum (q11EdgeS004G029082P06LogY ^ 2) 0 6 = q11EdgeS004G029082P06LogH0 := by
  have hBridge1 : q11EdgeS004G029082P06LogY = N3.frac (-195616787409) (2003406468143) := rfl
  have hInt2 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-195616787409 : Int) * (-195616787409 : Int) * (4013637476597209273868449 : Int) = (38265927516217900933281 : Int) * 2003406468143 * 2003406468143 := rfl
  have hBridge6 : (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) = N3.frac (38265927516217900933281) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P06LogY ^ 2) = (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) := pow_two q11EdgeS004G029082P06LogY
  have hBridge8 : (q11EdgeS004G029082P06LogY ^ 2) = N3.frac (38265927516217900933281) (4013637476597209273868449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P06LogH0 = N3.frac (402288266367199711050835150388880073480092501689253312193105520958481730912369688129996611914027463793750895468578276354242188) (401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P06LogH1 = N3.frac (100486449875295496191282117845592517171781190974690201098168660253673643159915882047408597624732457249) (299732997538740762582622868683422764707117757565787801684618807480054515648679132256959348660188337155) := rfl
  have hInt19 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (299732997538740762582622868683422764707117757565787801684618807480054515648679132256959348660188337155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38265927516217900933281 : Int) * (100486449875295496191282117845592517171781190974690201098168660253673643159915882047408597624732457249 : Int) * (401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865 : Int) = (1281735735763373595848925635757383232180628402997936588629497414159680774682070412045560034990268874830925121908829844601323 : Int) * 4013637476597209273868449 * 299732997538740762582622868683422764707117757565787801684618807480054515648679132256959348660188337155 := rfl
  have hBridge23 : ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH1) = N3.frac (1281735735763373595848925635757383232180628402997936588629497414159680774682070412045560034990268874830925121908829844601323) (401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865 + (1281735735763373595848925635757383232180628402997936588629497414159680774682070412045560034990268874830925121908829844601323 : Int) * 1) * (401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865 : Int) = (402288266367199711050835150388880073480092501689253312193105520958481730912369688129996611914027463793750895468578276354242188 : Int) * 1 * 401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH1)) = N3.frac (402288266367199711050835150388880073480092501689253312193105520958481730912369688129996611914027463793750895468578276354242188) (401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (402288266367199711050835150388880073480092501689253312193105520958481730912369688129996611914027463793750895468578276354242188 : Int) * 401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865 = (402288266367199711050835150388880073480092501689253312193105520958481730912369688129996611914027463793750895468578276354242188 : Int) * 401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P06LogY ^ 2) * q11EdgeS004G029082P06LogH1)) = q11EdgeS004G029082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P06LogY ^ 2) 0 5 q11EdgeS004G029082P06LogH1 q11EdgeS004G029082P06LogH0 q11EdgeS004G029082P06LogH1_exact hBridge32
theorem q11EdgeS004G029082P06LogP0_exact : (q11EdgeS004G029082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P06LogP0 := by
  have hBridge1 : q11EdgeS004G029082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082P06LogP1_exact : (q11EdgeS004G029082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P06LogP1 := by
  have hBridge1 : q11EdgeS004G029082P06LogP1 = N3.frac (38265927516217900933281) (4013637476597209273868449) := rfl
  have hBridge2 : q11EdgeS004G029082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P06LogY = N3.frac (-195616787409) (2003406468143) := rfl
  have hInt4 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-195616787409 : Int) * (-195616787409 : Int) * (4013637476597209273868449 : Int) = (38265927516217900933281 : Int) * 2003406468143 * 2003406468143 := rfl
  have hBridge8 : (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) = N3.frac (38265927516217900933281) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P06LogY ^ 2) = (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) := pow_two q11EdgeS004G029082P06LogY
  have hBridge10 : (q11EdgeS004G029082P06LogY ^ 2) = N3.frac (38265927516217900933281) (4013637476597209273868449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38265927516217900933281 : Int) * (4013637476597209273868449 : Int) = (38265927516217900933281 : Int) * 1 * 4013637476597209273868449 := rfl
  have hBridge15 : (q11EdgeS004G029082P06LogP0 * (q11EdgeS004G029082P06LogY ^ 2)) = N3.frac (38265927516217900933281) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38265927516217900933281 : Int) * 4013637476597209273868449 = (38265927516217900933281 : Int) * 4013637476597209273868449 := rfl
  have hBridge19 : (q11EdgeS004G029082P06LogP0 * (q11EdgeS004G029082P06LogY ^ 2)) = q11EdgeS004G029082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P06LogY ^ 2) 0 q11EdgeS004G029082P06LogP0 q11EdgeS004G029082P06LogP1 q11EdgeS004G029082P06LogP0_exact hBridge19
theorem q11EdgeS004G029082P06LogP2_exact : (q11EdgeS004G029082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P06LogP2 := by
  have hBridge1 : q11EdgeS004G029082P06LogP2 = N3.frac (1464281208676442292893246476936716730813424961) (16109285793545613621582967717583928121609357665601) := rfl
  have hBridge2 : q11EdgeS004G029082P06LogP1 = N3.frac (38265927516217900933281) (4013637476597209273868449) := rfl
  have hBridge3 : q11EdgeS004G029082P06LogY = N3.frac (-195616787409) (2003406468143) := rfl
  have hInt4 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-195616787409 : Int) * (-195616787409 : Int) * (4013637476597209273868449 : Int) = (38265927516217900933281 : Int) * 2003406468143 * 2003406468143 := rfl
  have hBridge8 : (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) = N3.frac (38265927516217900933281) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P06LogY ^ 2) = (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) := pow_two q11EdgeS004G029082P06LogY
  have hBridge10 : (q11EdgeS004G029082P06LogY ^ 2) = N3.frac (38265927516217900933281) (4013637476597209273868449) := hBridge9.trans hBridge8
  have hInt11 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16109285793545613621582967717583928121609357665601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38265927516217900933281 : Int) * (38265927516217900933281 : Int) * (16109285793545613621582967717583928121609357665601 : Int) = (1464281208676442292893246476936716730813424961 : Int) * 4013637476597209273868449 * 4013637476597209273868449 := rfl
  have hBridge15 : (q11EdgeS004G029082P06LogP1 * (q11EdgeS004G029082P06LogY ^ 2)) = N3.frac (1464281208676442292893246476936716730813424961) (16109285793545613621582967717583928121609357665601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16109285793545613621582967717583928121609357665601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16109285793545613621582967717583928121609357665601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1464281208676442292893246476936716730813424961 : Int) * 16109285793545613621582967717583928121609357665601 = (1464281208676442292893246476936716730813424961 : Int) * 16109285793545613621582967717583928121609357665601 := rfl
  have hBridge19 : (q11EdgeS004G029082P06LogP1 * (q11EdgeS004G029082P06LogY ^ 2)) = q11EdgeS004G029082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P06LogY ^ 2) 1 q11EdgeS004G029082P06LogP1 q11EdgeS004G029082P06LogP2 q11EdgeS004G029082P06LogP1_exact hBridge19
theorem q11EdgeS004G029082P06LogP3_exact : (q11EdgeS004G029082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P06LogP3 := by
  have hBridge1 : q11EdgeS004G029082P06LogP3 = N3.frac (56032078594572679318566239102762946101357479094951299425285961027041) (64656833182189688618304178815996393948032477120302674537830075373406522849) := rfl
  have hBridge2 : q11EdgeS004G029082P06LogP2 = N3.frac (1464281208676442292893246476936716730813424961) (16109285793545613621582967717583928121609357665601) := rfl
  have hBridge3 : q11EdgeS004G029082P06LogY = N3.frac (-195616787409) (2003406468143) := rfl
  have hInt4 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-195616787409 : Int) * (-195616787409 : Int) * (4013637476597209273868449 : Int) = (38265927516217900933281 : Int) * 2003406468143 * 2003406468143 := rfl
  have hBridge8 : (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) = N3.frac (38265927516217900933281) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P06LogY ^ 2) = (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) := pow_two q11EdgeS004G029082P06LogY
  have hBridge10 : (q11EdgeS004G029082P06LogY ^ 2) = N3.frac (38265927516217900933281) (4013637476597209273868449) := hBridge9.trans hBridge8
  have hInt11 : (16109285793545613621582967717583928121609357665601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64656833182189688618304178815996393948032477120302674537830075373406522849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1464281208676442292893246476936716730813424961 : Int) * (38265927516217900933281 : Int) * (64656833182189688618304178815996393948032477120302674537830075373406522849 : Int) = (56032078594572679318566239102762946101357479094951299425285961027041 : Int) * 16109285793545613621582967717583928121609357665601 * 4013637476597209273868449 := rfl
  have hBridge15 : (q11EdgeS004G029082P06LogP2 * (q11EdgeS004G029082P06LogY ^ 2)) = N3.frac (56032078594572679318566239102762946101357479094951299425285961027041) (64656833182189688618304178815996393948032477120302674537830075373406522849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64656833182189688618304178815996393948032477120302674537830075373406522849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64656833182189688618304178815996393948032477120302674537830075373406522849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56032078594572679318566239102762946101357479094951299425285961027041 : Int) * 64656833182189688618304178815996393948032477120302674537830075373406522849 = (56032078594572679318566239102762946101357479094951299425285961027041 : Int) * 64656833182189688618304178815996393948032477120302674537830075373406522849 := rfl
  have hBridge19 : (q11EdgeS004G029082P06LogP2 * (q11EdgeS004G029082P06LogY ^ 2)) = q11EdgeS004G029082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P06LogY ^ 2) 2 q11EdgeS004G029082P06LogP2 q11EdgeS004G029082P06LogP3 q11EdgeS004G029082P06LogP2_exact hBridge19
theorem q11EdgeS004G029082P06LogP4_exact : (q11EdgeS004G029082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P06LogP4 := by
  have hBridge1 : q11EdgeS004G029082P06LogP4 = N3.frac (2144119458082942740017599708195952081456470326273082600473804377593165311798255227177851521) (259509088778130530374565254271361701045123599624058702757245720761951961600587993296068700138691201) := rfl
  have hBridge2 : q11EdgeS004G029082P06LogP3 = N3.frac (56032078594572679318566239102762946101357479094951299425285961027041) (64656833182189688618304178815996393948032477120302674537830075373406522849) := rfl
  have hBridge3 : q11EdgeS004G029082P06LogY = N3.frac (-195616787409) (2003406468143) := rfl
  have hInt4 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-195616787409 : Int) * (-195616787409 : Int) * (4013637476597209273868449 : Int) = (38265927516217900933281 : Int) * 2003406468143 * 2003406468143 := rfl
  have hBridge8 : (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) = N3.frac (38265927516217900933281) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P06LogY ^ 2) = (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) := pow_two q11EdgeS004G029082P06LogY
  have hBridge10 : (q11EdgeS004G029082P06LogY ^ 2) = N3.frac (38265927516217900933281) (4013637476597209273868449) := hBridge9.trans hBridge8
  have hInt11 : (64656833182189688618304178815996393948032477120302674537830075373406522849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (259509088778130530374565254271361701045123599624058702757245720761951961600587993296068700138691201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56032078594572679318566239102762946101357479094951299425285961027041 : Int) * (38265927516217900933281 : Int) * (259509088778130530374565254271361701045123599624058702757245720761951961600587993296068700138691201 : Int) = (2144119458082942740017599708195952081456470326273082600473804377593165311798255227177851521 : Int) * 64656833182189688618304178815996393948032477120302674537830075373406522849 * 4013637476597209273868449 := rfl
  have hBridge15 : (q11EdgeS004G029082P06LogP3 * (q11EdgeS004G029082P06LogY ^ 2)) = N3.frac (2144119458082942740017599708195952081456470326273082600473804377593165311798255227177851521) (259509088778130530374565254271361701045123599624058702757245720761951961600587993296068700138691201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (259509088778130530374565254271361701045123599624058702757245720761951961600587993296068700138691201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (259509088778130530374565254271361701045123599624058702757245720761951961600587993296068700138691201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2144119458082942740017599708195952081456470326273082600473804377593165311798255227177851521 : Int) * 259509088778130530374565254271361701045123599624058702757245720761951961600587993296068700138691201 = (2144119458082942740017599708195952081456470326273082600473804377593165311798255227177851521 : Int) * 259509088778130530374565254271361701045123599624058702757245720761951961600587993296068700138691201 := rfl
  have hBridge19 : (q11EdgeS004G029082P06LogP3 * (q11EdgeS004G029082P06LogY ^ 2)) = q11EdgeS004G029082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P06LogY ^ 2) 3 q11EdgeS004G029082P06LogP3 q11EdgeS004G029082P06LogP4 q11EdgeS004G029082P06LogP3_exact hBridge19
theorem q11EdgeS004G029082P06LogP5_exact : (q11EdgeS004G029082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P06LogP5 := by
  have hBridge1 : q11EdgeS004G029082P06LogP5 = N3.frac (82046719769114292836474128180285771796403992437746368629482372842855602784947748184423534717585842358198345370401) (1041575404237496980402561622735383611033537333211052923647989671543693636721266539527145589296200506282909013887453107817249) := rfl
  have hBridge2 : q11EdgeS004G029082P06LogP4 = N3.frac (2144119458082942740017599708195952081456470326273082600473804377593165311798255227177851521) (259509088778130530374565254271361701045123599624058702757245720761951961600587993296068700138691201) := rfl
  have hBridge3 : q11EdgeS004G029082P06LogY = N3.frac (-195616787409) (2003406468143) := rfl
  have hInt4 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-195616787409 : Int) * (-195616787409 : Int) * (4013637476597209273868449 : Int) = (38265927516217900933281 : Int) * 2003406468143 * 2003406468143 := rfl
  have hBridge8 : (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) = N3.frac (38265927516217900933281) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P06LogY ^ 2) = (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) := pow_two q11EdgeS004G029082P06LogY
  have hBridge10 : (q11EdgeS004G029082P06LogY ^ 2) = N3.frac (38265927516217900933281) (4013637476597209273868449) := hBridge9.trans hBridge8
  have hInt11 : (259509088778130530374565254271361701045123599624058702757245720761951961600587993296068700138691201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1041575404237496980402561622735383611033537333211052923647989671543693636721266539527145589296200506282909013887453107817249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2144119458082942740017599708195952081456470326273082600473804377593165311798255227177851521 : Int) * (38265927516217900933281 : Int) * (1041575404237496980402561622735383611033537333211052923647989671543693636721266539527145589296200506282909013887453107817249 : Int) = (82046719769114292836474128180285771796403992437746368629482372842855602784947748184423534717585842358198345370401 : Int) * 259509088778130530374565254271361701045123599624058702757245720761951961600587993296068700138691201 * 4013637476597209273868449 := rfl
  have hBridge15 : (q11EdgeS004G029082P06LogP4 * (q11EdgeS004G029082P06LogY ^ 2)) = N3.frac (82046719769114292836474128180285771796403992437746368629482372842855602784947748184423534717585842358198345370401) (1041575404237496980402561622735383611033537333211052923647989671543693636721266539527145589296200506282909013887453107817249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1041575404237496980402561622735383611033537333211052923647989671543693636721266539527145589296200506282909013887453107817249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1041575404237496980402561622735383611033537333211052923647989671543693636721266539527145589296200506282909013887453107817249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82046719769114292836474128180285771796403992437746368629482372842855602784947748184423534717585842358198345370401 : Int) * 1041575404237496980402561622735383611033537333211052923647989671543693636721266539527145589296200506282909013887453107817249 = (82046719769114292836474128180285771796403992437746368629482372842855602784947748184423534717585842358198345370401 : Int) * 1041575404237496980402561622735383611033537333211052923647989671543693636721266539527145589296200506282909013887453107817249 := rfl
  have hBridge19 : (q11EdgeS004G029082P06LogP4 * (q11EdgeS004G029082P06LogY ^ 2)) = q11EdgeS004G029082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P06LogY ^ 2) 4 q11EdgeS004G029082P06LogP4 q11EdgeS004G029082P06LogP5 q11EdgeS004G029082P06LogP4_exact hBridge19
theorem q11EdgeS004G029082P06LogP6_exact : (q11EdgeS004G029082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P06LogP6 := by
  have hBridge1 : q11EdgeS004G029082P06LogP6 = N3.frac (3139593831628369842010451707203932368975207375975536502239888139821132224557694912872531516815854635708563252107982799211836343533215681) (4180506077149505575824470704650668381665535489845356202776734113354845671950496196014469745334514402561807622335030297717737970166198656180759076801) := rfl
  have hBridge2 : q11EdgeS004G029082P06LogP5 = N3.frac (82046719769114292836474128180285771796403992437746368629482372842855602784947748184423534717585842358198345370401) (1041575404237496980402561622735383611033537333211052923647989671543693636721266539527145589296200506282909013887453107817249) := rfl
  have hBridge3 : q11EdgeS004G029082P06LogY = N3.frac (-195616787409) (2003406468143) := rfl
  have hInt4 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-195616787409 : Int) * (-195616787409 : Int) * (4013637476597209273868449 : Int) = (38265927516217900933281 : Int) * 2003406468143 * 2003406468143 := rfl
  have hBridge8 : (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) = N3.frac (38265927516217900933281) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P06LogY ^ 2) = (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) := pow_two q11EdgeS004G029082P06LogY
  have hBridge10 : (q11EdgeS004G029082P06LogY ^ 2) = N3.frac (38265927516217900933281) (4013637476597209273868449) := hBridge9.trans hBridge8
  have hInt11 : (1041575404237496980402561622735383611033537333211052923647989671543693636721266539527145589296200506282909013887453107817249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4180506077149505575824470704650668381665535489845356202776734113354845671950496196014469745334514402561807622335030297717737970166198656180759076801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82046719769114292836474128180285771796403992437746368629482372842855602784947748184423534717585842358198345370401 : Int) * (38265927516217900933281 : Int) * (4180506077149505575824470704650668381665535489845356202776734113354845671950496196014469745334514402561807622335030297717737970166198656180759076801 : Int) = (3139593831628369842010451707203932368975207375975536502239888139821132224557694912872531516815854635708563252107982799211836343533215681 : Int) * 1041575404237496980402561622735383611033537333211052923647989671543693636721266539527145589296200506282909013887453107817249 * 4013637476597209273868449 := rfl
  have hBridge15 : (q11EdgeS004G029082P06LogP5 * (q11EdgeS004G029082P06LogY ^ 2)) = N3.frac (3139593831628369842010451707203932368975207375975536502239888139821132224557694912872531516815854635708563252107982799211836343533215681) (4180506077149505575824470704650668381665535489845356202776734113354845671950496196014469745334514402561807622335030297717737970166198656180759076801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4180506077149505575824470704650668381665535489845356202776734113354845671950496196014469745334514402561807622335030297717737970166198656180759076801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4180506077149505575824470704650668381665535489845356202776734113354845671950496196014469745334514402561807622335030297717737970166198656180759076801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3139593831628369842010451707203932368975207375975536502239888139821132224557694912872531516815854635708563252107982799211836343533215681 : Int) * 4180506077149505575824470704650668381665535489845356202776734113354845671950496196014469745334514402561807622335030297717737970166198656180759076801 = (3139593831628369842010451707203932368975207375975536502239888139821132224557694912872531516815854635708563252107982799211836343533215681 : Int) * 4180506077149505575824470704650668381665535489845356202776734113354845671950496196014469745334514402561807622335030297717737970166198656180759076801 := rfl
  have hBridge19 : (q11EdgeS004G029082P06LogP5 * (q11EdgeS004G029082P06LogY ^ 2)) = q11EdgeS004G029082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P06LogY ^ 2) 5 q11EdgeS004G029082P06LogP5 q11EdgeS004G029082P06LogP6 q11EdgeS004G029082P06LogP5_exact hBridge19
def q11EdgeS004G029082P06LogPositive : QI := ⟨((546719866247 : Rat) / 1099511627776), ((273359933125 : Rat) / 549755813888)⟩
theorem q11EdgeS004G029082P06LogPositive_exact : logPos q11EdgeS004G029082P06LogArgument q11EdgeS004G029082P06LogK = q11EdgeS004G029082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082P06LogArgument q11EdgeS004G029082P06LogK q11EdgeS004G029082P06LogDown q11EdgeS004G029082P06LogUp q11EdgeS004G029082P06LogY q11EdgeS004G029082P06LogH0 q11EdgeS004G029082P06LogP6 q11EdgeS004G029082P06LogPositive
    q11EdgeS004G029082P06LogDown_exact q11EdgeS004G029082P06LogUp_exact q11EdgeS004G029082P06LogY_exact q11EdgeS004G029082P06LogH0_exact q11EdgeS004G029082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P06LogDown = N3.frac (903894840367) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G029082P06LogUp = N3.frac (56493427523) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G029082P06LogY = N3.frac (-195616787409) (2003406468143) := rfl
  have hBridge7 : q11EdgeS004G029082P06LogH0 = N3.frac (402288266367199711050835150388880073480092501689253312193105520958481730912369688129996611914027463793750895468578276354242188) (401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865) := rfl
  have hBridge8 : q11EdgeS004G029082P06LogP6 = N3.frac (3139593831628369842010451707203932368975207375975536502239888139821132224557694912872531516815854635708563252107982799211836343533215681) (4180506077149505575824470704650668381665535489845356202776734113354845671950496196014469745334514402561807622335030297717737970166198656180759076801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (903894840367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 903894840366 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2003406468143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2003406468142 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-195616787409 : Int) * 1 < (0 : Int) * 2003406468143 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195616787408 rfl
  have hBridge16 : q11EdgeS004G029082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G029082P06LogY) = N3.frac (195616787409) (2003406468143) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-195616787409) (2003406468143))
  have hInt18 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (803379077234603616467845457777370730979923715141131832865711194031055151287701717069343866375533670331843323040291327154968264148993463695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-195616787409 : Int) * (402288266367199711050835150388880073480092501689253312193105520958481730912369688129996611914027463793750895468578276354242188 : Int) * (803379077234603616467845457777370730979923715141131832865711194031055151287701717069343866375533670331843323040291327154968264148993463695 : Int) = (-78694338279087670607277447605526097011551553696601638551227830248839514671295364891341177988676586969929613541580258125063445665295010892 : Int) * 2003406468143 * 401006530631436337454986224753122690247911873286255375604476023544322050137687617717951051879037194918919970346669446509640865 := rfl
  have hBridge22 : (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogH0) = N3.frac (-78694338279087670607277447605526097011551553696601638551227830248839514671295364891341177988676586969929613541580258125063445665295010892) (803379077234603616467845457777370730979923715141131832865711194031055151287701717069343866375533670331843323040291327154968264148993463695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (803379077234603616467845457777370730979923715141131832865711194031055151287701717069343866375533670331843323040291327154968264148993463695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (803379077234603616467845457777370730979923715141131832865711194031055151287701717069343866375533670331843323040291327154968264148993463695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78694338279087670607277447605526097011551553696601638551227830248839514671295364891341177988676586969929613541580258125063445665295010892 : Int) * (803379077234603616467845457777370730979923715141131832865711194031055151287701717069343866375533670331843323040291327154968264148993463695 : Int) = (-157388676558175341214554895211052194023103107393203277102455660497679029342590729782682355977353173939859227083160516250126891330590021784 : Int) * 1 * 803379077234603616467845457777370730979923715141131832865711194031055151287701717069343866375533670331843323040291327154968264148993463695 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogH0)) = N3.frac (-157388676558175341214554895211052194023103107393203277102455660497679029342590729782682355977353173939859227083160516250126891330590021784) (803379077234603616467845457777370730979923715141131832865711194031055151287701717069343866375533670331843323040291327154968264148993463695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4180506077149505575824470704650668381665535489845356202776734113354845671950496196014469745334514402561807622335030297717737970166198656180759076801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8375252915072438842641188339716566027116871991617906511454714619608415976537173185993705465423548151314316719924039451417591220333789952499207319446680696850543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (195616787409 : Int) * (3139593831628369842010451707203932368975207375975536502239888139821132224557694912872531516815854635708563252107982799211836343533215681 : Int) * (8375252915072438842641188339716566027116871991617906511454714619608415976537173185993705465423548151314316719924039451417591220333789952499207319446680696850543 : Int) = (614157259112254563677785448764172752030636888457895257943379650567330889656981854826466775240619344874049157768436942345250522769436943800322160529 : Int) * 2003406468143 * 4180506077149505575824470704650668381665535489845356202776734113354845671950496196014469745334514402561807622335030297717737970166198656180759076801 := rfl
  have hBridge32 : ((-q11EdgeS004G029082P06LogY) * q11EdgeS004G029082P06LogP6) = N3.frac (614157259112254563677785448764172752030636888457895257943379650567330889656981854826466775240619344874049157768436942345250522769436943800322160529) (8375252915072438842641188339716566027116871991617906511454714619608415976537173185993705465423548151314316719924039451417591220333789952499207319446680696850543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2003406468143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-195616787409 : Int) * (-195616787409 : Int) * (4013637476597209273868449 : Int) = (38265927516217900933281 : Int) * 2003406468143 * 2003406468143 := rfl
  have hBridge37 : (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) = N3.frac (38265927516217900933281) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G029082P06LogY ^ 2) = (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogY) := pow_two q11EdgeS004G029082P06LogY
  have hBridge39 : (q11EdgeS004G029082P06LogY ^ 2) = N3.frac (38265927516217900933281) (4013637476597209273868449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4013637476597209273868449 - (38265927516217900933281 : Int) * 1) * (4013637476597209273868449 : Int) = (3975371549080991372935168 : Int) * 1 * 4013637476597209273868449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G029082P06LogY ^ 2)) = N3.frac (3975371549080991372935168) (4013637476597209273868449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8375252915072438842641188339716566027116871991617906511454714619608415976537173185993705465423548151314316719924039451417591220333789952499207319446680696850543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4013637476597209273868449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8295403446143853479614024997013669538382548193443873158249927688362716587316142578820804101294996677804152309514382026187723672422727814864441995445132880510976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3975371549080991372935168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (614157259112254563677785448764172752030636888457895257943379650567330889656981854826466775240619344874049157768436942345250522769436943800322160529 : Int) * 4013637476597209273868449 * (8295403446143853479614024997013669538382548193443873158249927688362716587316142578820804101294996677804152309514382026187723672422727814864441995445132880510976 : Int) = (614157259112254563677785448764172752030636888457895257943379650567330889656981854826466775240619344874049157768436942345250522769436943800322160529 : Int) * 8375252915072438842641188339716566027116871991617906511454714619608415976537173185993705465423548151314316719924039451417591220333789952499207319446680696850543 * (3975371549080991372935168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G029082P06LogY) * q11EdgeS004G029082P06LogP6) / ((1 : Rat) - (q11EdgeS004G029082P06LogY ^ 2))) = N3.frac (614157259112254563677785448764172752030636888457895257943379650567330889656981854826466775240619344874049157768436942345250522769436943800322160529) (8295403446143853479614024997013669538382548193443873158249927688362716587316142578820804101294996677804152309514382026187723672422727814864441995445132880510976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8295403446143853479614024997013669538382548193443873158249927688362716587316142578820804101294996677804152309514382026187723672422727814864441995445132880510976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4147701723071926739807012498506834769191274096721936579124963844181358293658071289410402050647498338902076154757191013093861836211363907432220997722566440255488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (614157259112254563677785448764172752030636888457895257943379650567330889656981854826466775240619344874049157768436942345250522769436943800322160529 : Int) * (4147701723071926739807012498506834769191274096721936579124963844181358293658071289410402050647498338902076154757191013093861836211363907432220997722566440255488 : Int) = (614157259112254563677785448764172752030636888457895257943379650567330889656981854826466775240619344874049157768436942345250522769436943800322160529 : Int) * 1 * 8295403446143853479614024997013669538382548193443873158249927688362716587316142578820804101294996677804152309514382026187723672422727814864441995445132880510976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G029082P06LogY) * q11EdgeS004G029082P06LogP6) / ((1 : Rat) - (q11EdgeS004G029082P06LogY ^ 2)))) = N3.frac (614157259112254563677785448764172752030636888457895257943379650567330889656981854826466775240619344874049157768436942345250522769436943800322160529) (4147701723071926739807012498506834769191274096721936579124963844181358293658071289410402050647498338902076154757191013093861836211363907432220997722566440255488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G029082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G029082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G029082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G029082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((56493427523 : Int) * 1099511627776 - (903894840367 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G029082P06LogUp - q11EdgeS004G029082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (903894840367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (903894840367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (903894840367 : Int) = (1 : Int) * 1099511627776 * (903894840367 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G029082P06LogUp - q11EdgeS004G029082P06LogDown) / q11EdgeS004G029082P06LogDown) = N3.frac (1) (903894840367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (803379077234603616467845457777370730979923715141131832865711194031055151287701717069343866375533670331843323040291327154968264148993463695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4147701723071926739807012498506834769191274096721936579124963844181358293658071289410402050647498338902076154757191013093861836211363907432220997722566440255488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157388676558175341214554895211052194023103107393203277102455660497679029342590729782682355977353173939859227083160516250126891330590021784 : Int) * 4147701723071926739807012498506834769191274096721936579124963844181358293658071289410402050647498338902076154757191013093861836211363907432220997722566440255488 - (614157259112254563677785448764172752030636888457895257943379650567330889656981854826466775240619344874049157768436942345250522769436943800322160529 : Int) * 803379077234603616467845457777370730979923715141131832865711194031055151287701717069343866375533670331843323040291327154968264148993463695) * (1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880 : Int) = (-312839233468676760453060391857907901047206286922883016358107066873601993433815344216318225318354434431254806633826424203851654930639647324747173004183752601653521 : Int) * 803379077234603616467845457777370730979923715141131832865711194031055151287701717069343866375533670331843323040291327154968264148993463695 * 4147701723071926739807012498506834769191274096721936579124963844181358293658071289410402050647498338902076154757191013093861836211363907432220997722566440255488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P06LogY) * q11EdgeS004G029082P06LogP6) / ((1 : Rat) - (q11EdgeS004G029082P06LogY ^ 2))))) = N3.frac (-312839233468676760453060391857907901047206286922883016358107066873601993433815344216318225318354434431254806633826424203851654930639647324747173004183752601653521) (1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G029082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (152288929308194331629343014900696886648048451160234983726798160553915304475627655641842345189980207488756114919807294849504166311395178257122524654692466688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-312839233468676760453060391857907901047206286922883016358107066873601993433815344216318225318354434431254806633826424203851654930639647324747173004183752601653521 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880) * (152288929308194331629343014900696886648048451160234983726798160553915304475627655641842345189980207488756114919807294849504166311395178257122524654692466688000000000000000000000 : Int) = (75723967768138167948442615484290204158426273728903897128125846681370623516028122563742271831005600132245045122225361609552037492087877736738408859689185460518645020282287310271 : Int) * 1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P06LogY) * q11EdgeS004G029082P06LogP6) / ((1 : Rat) - (q11EdgeS004G029082P06LogY ^ 2))))) + ((q11EdgeS004G029082P06LogK : Rat) * L2.lo)) = N3.frac (75723967768138167948442615484290204158426273728903897128125846681370623516028122563742271831005600132245045122225361609552037492087877736738408859689185460518645020282287310271) (152288929308194331629343014900696886648048451160234983726798160553915304475627655641842345189980207488756114919807294849504166311395178257122524654692466688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (803379077234603616467845457777370730979923715141131832865711194031055151287701717069343866375533670331843323040291327154968264148993463695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4147701723071926739807012498506834769191274096721936579124963844181358293658071289410402050647498338902076154757191013093861836211363907432220997722566440255488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157388676558175341214554895211052194023103107393203277102455660497679029342590729782682355977353173939859227083160516250126891330590021784 : Int) * 4147701723071926739807012498506834769191274096721936579124963844181358293658071289410402050647498338902076154757191013093861836211363907432220997722566440255488 + (614157259112254563677785448764172752030636888457895257943379650567330889656981854826466775240619344874049157768436942345250522769436943800322160529 : Int) * 803379077234603616467845457777370730979923715141131832865711194031055151287701717069343866375533670331843323040291327154968264148993463695) * (1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880 : Int) = (-312839233468203859363543955843876006251657873903819425953994487524985591102878499431282349290138055014319529738273406352369958485033804422214706557457504538046191 : Int) * 803379077234603616467845457777370730979923715141131832865711194031055151287701717069343866375533670331843323040291327154968264148993463695 * 4147701723071926739807012498506834769191274096721936579124963844181358293658071289410402050647498338902076154757191013093861836211363907432220997722566440255488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P06LogY) * q11EdgeS004G029082P06LogP6) / ((1 : Rat) - (q11EdgeS004G029082P06LogY ^ 2))))) = N3.frac (-312839233468203859363543955843876006251657873903819425953994487524985591102878499431282349290138055014319529738273406352369958485033804422214706557457504538046191) (1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (903894840367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-312839233468203859363543955843876006251657873903819425953994487524985591102878499431282349290138055014319529738273406352369958485033804422214706557457504538046191 : Int) * 903894840367 + (1 : Int) * 1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880) * (1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880 : Int) = (-312839233466437210089681156149922611933969064360945116122772225126735214123348519382308007575288326056745840819938884731964703040326975407974544664138956918861551 : Int) * 1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880 * 903894840367 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P06LogY) * q11EdgeS004G029082P06LogP6) / ((1 : Rat) - (q11EdgeS004G029082P06LogY ^ 2))))) + ((q11EdgeS004G029082P06LogUp - q11EdgeS004G029082P06LogDown) / q11EdgeS004G029082P06LogDown)) = N3.frac (-312839233466437210089681156149922611933969064360945116122772225126735214123348519382308007575288326056745840819938884731964703040326975407974544664138956918861551) (1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G029082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (152288929308194331629343014900696886648048451160234983726798160553915304475627655641842345189980207488756114919807294849504166311395178257122524654692466688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-312839233466437210089681156149922611933969064360945116122772225126735214123348519382308007575288326056745840819938884731964703040326975407974544664138956918861551 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880) * (152288929308194331629343014900696886648048451160234983726798160553915304475627655641842345189980207488756114919807294849504166311395178257122524654692466688000000000000000000000 : Int) = (75723967768351748114780210553352244574005394591279445645493541752982478535924623715210552688675856348383119100972426803907453905384976893767919848590912258304725865554655558209 : Int) * 1596865163382691794825699811925131386138640527237945582963111080009822943058357446423004789499286860477299319581518540041136806941375104361405084123188079498362880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P06LogY) * q11EdgeS004G029082P06LogP6) / ((1 : Rat) - (q11EdgeS004G029082P06LogY ^ 2))))) + ((q11EdgeS004G029082P06LogUp - q11EdgeS004G029082P06LogDown) / q11EdgeS004G029082P06LogDown)) + ((q11EdgeS004G029082P06LogK : Rat) * L2.hi)) = N3.frac (75723967768351748114780210553352244574005394591279445645493541752982478535924623715210552688675856348383119100972426803907453905384976893767919848590912258304725865554655558209) (152288929308194331629343014900696886648048451160234983726798160553915304475627655641842345189980207488756114919807294849504166311395178257122524654692466688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (152288929308194331629343014900696886648048451160234983726798160553915304475627655641842345189980207488756114919807294849504166311395178257122524654692466688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (546719866247 : Int) * 152288929308194331629343014900696886648048451160234983726798160553915304475627655641842345189980207488756114919807294849504166311395178257122524654692466688000000000000000000000 ≤ (75723967768138167948442615484290204158426273728903897128125846681370623516028122563742271831005600132245045122225361609552037492087877736738408859689185460518645020282287310271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128111560388635908266055074892267032254087003410389389209815181774713102371277720122456545546459522288170847692970293067707962463769468112651046536544487512494255536575973687296 rfl
  have hInt115 : (75723967768138167948442615484290204158426273728903897128125846681370623516028122563742271831005600132245045122225361609552037492087877736738408859689185460518645020282287310271 : Int) * 1099511627776 < ((546719866247 : Int)+1) * 152288929308194331629343014900696886648048451160234983726798160553915304475627655641842345189980207488756114919807294849504166311395178257122524654692466688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24177368919558423363287940008429854393961447749845594516982978779202202104349935519385799643520685200585267226837001781796203847625710144471478118147979175505744463424026312703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P06LogY) * q11EdgeS004G029082P06LogP6) / ((1 : Rat) - (q11EdgeS004G029082P06LogY ^ 2))))) + ((q11EdgeS004G029082P06LogK : Rat) * L2.lo))) = N3.frac (546719866247) 1099511627776 := root129_rdn_cert (546719866247 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (152288929308194331629343014900696886648048451160234983726798160553915304475627655641842345189980207488756114919807294849504166311395178257122524654692466688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((546719866250 : Int)-1) * 152288929308194331629343014900696886648048451160234983726798160553915304475627655641842345189980207488756114919807294849504166311395178257122524654692466688000000000000000000000 < (75723967768351748114780210553352244574005394591279445645493541752982478535924623715210552688675856348383119100972426803907453905384976893767919848590912258304725865554655558209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58367578122765239736924239956171948067570325641737236661382461652201341517970227088136642431455308052353098681873411035300695085374171875023099158173297357449861901383509213183 rfl
  have hInt119 : (75723967768351748114780210553352244574005394591279445645493541752982478535924623715210552688675856348383119100972426803907453905384976893767919848590912258304725865554655558209 : Int) * 1099511627776 ≤ (546719866250 : Int) * 152288929308194331629343014900696886648048451160234983726798160553915304475627655641842345189980207488756114919807294849504166311395178257122524654692466688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93921351185429091892418774944524938580478125518497747065415698901713962957657428553705702758524899436403016237933883814203471226021006382099425496519169330550138098616490786816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P06LogY) * q11EdgeS004G029082P06LogP6) / ((1 : Rat) - (q11EdgeS004G029082P06LogY ^ 2))))) + ((q11EdgeS004G029082P06LogUp - q11EdgeS004G029082P06LogDown) / q11EdgeS004G029082P06LogDown)) + ((q11EdgeS004G029082P06LogK : Rat) * L2.hi))) = N3.frac (546719866250) 1099511627776 := root129_rup_cert (546719866250 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G029082P06LogPositive.lo = N3.frac (546719866247) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G029082P06LogPositive.hi = N3.frac (273359933125) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (546719866247 : Int) * 1099511627776 = (546719866247 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P06LogY) * q11EdgeS004G029082P06LogP6) / ((1 : Rat) - (q11EdgeS004G029082P06LogY ^ 2))))) + ((q11EdgeS004G029082P06LogK : Rat) * L2.lo))) = q11EdgeS004G029082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (546719866250 : Int) * 549755813888 = (273359933125 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G029082P06LogY * q11EdgeS004G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P06LogY) * q11EdgeS004G029082P06LogP6) / ((1 : Rat) - (q11EdgeS004G029082P06LogY ^ 2))))) + ((q11EdgeS004G029082P06LogUp - q11EdgeS004G029082P06LogDown) / q11EdgeS004G029082P06LogDown)) + ((q11EdgeS004G029082P06LogK : Rat) * L2.hi))) = q11EdgeS004G029082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G029082P06LogValue : QI := ⟨((546719866247 : Rat) / 1099511627776), ((273359933125 : Rat) / 549755813888)⟩
theorem q11EdgeS004G029082P06LogValue_exact : logI q11EdgeS004G029082P06LogArgument = q11EdgeS004G029082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082P06LogArgument q11EdgeS004G029082P06LogK q11EdgeS004G029082P06LogPositive q11EdgeS004G029082P06LogValue q11EdgeS004G029082P06LogK_exact q11EdgeS004G029082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P06LogArgument = N3.frac (249161833449245896152212652876190759610241) (151542148954019096045439534119406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt7 : (0 : Int) * 151542148954019096045439534119406025000000 < (249161833449245896152212652876190759610241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249161833449245896152212652876190759610240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P06LogPositive.lo = N3.frac (546719866247) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G029082P06LogPositive.hi = N3.frac (273359933125) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G029082P06LogValue.lo = N3.frac (546719866247) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G029082P06LogValue.hi = N3.frac (273359933125) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (546719866247 : Int) * 1099511627776 = (546719866247 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G029082P06LogPositive.lo = q11EdgeS004G029082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (273359933125 : Int) * 549755813888 = (273359933125 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G029082P06LogPositive.hi = q11EdgeS004G029082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082P06AtanMagnitude : Rat := ((117060957129919587307 : Rat) / 118242887637500000000)
def q11EdgeS004G029082P06AtanReduced : Rat := ((117060957129919587307 : Rat) / 118242887637500000000)
def q11EdgeS004G029082P06AtanRatio : Rat := ((113515165607178349228 : Rat) / 824154421939758761921)
def q11EdgeS004G029082P06AtanDown : Rat := ((151441575985 : Rat) / 1099511627776)
def q11EdgeS004G029082P06AtanUp : Rat := ((75720787993 : Rat) / 549755813888)
def q11EdgeS004G029082P06AtanIndex : Nat := 3
theorem q11EdgeS004G029082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082P06AtanArgument = q11EdgeS004G029082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082P06AtanArgument = N3.frac (117060957129919587307) (118242887637500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt5 : (0 : Int) * 118242887637500000000 ≤ (117060957129919587307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117060957129919587307 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G029082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082P06AtanMagnitude = N3.frac (117060957129919587307) (118242887637500000000) := rfl
  have hInt8 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (117060957129919587307 : Int) * 118242887637500000000 = (117060957129919587307 : Int) * 118242887637500000000 := rfl
  have hBridge11 : q11EdgeS004G029082P06AtanArgument = q11EdgeS004G029082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082P06AtanMagnitude = q11EdgeS004G029082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G029082P06AtanMagnitude = N3.frac (117060957129919587307) (118242887637500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (117060957129919587307 : Int) * 1 ≤ (1 : Int) * 118242887637500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1181930507580412693 rfl
  have hBridge6 : q11EdgeS004G029082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082P06AtanReduced = N3.frac (117060957129919587307) (118242887637500000000) := rfl
  have hInt8 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (117060957129919587307 : Int) * 118242887637500000000 = (117060957129919587307 : Int) * 118242887637500000000 := rfl
  have hBridge11 : q11EdgeS004G029082P06AtanMagnitude = q11EdgeS004G029082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082P06AtanIndex_exact : atIdx q11EdgeS004G029082P06AtanReduced = q11EdgeS004G029082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G029082P06AtanReduced = N3.frac (117060957129919587307) (118242887637500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt12 : (1 : Int) * 118242887637500000000 ≤ (117060957129919587307 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 818244769401856698456 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt24 : (3 : Int) * 118242887637500000000 ≤ (117060957129919587307 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581758994126856698456 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt36 : (5 : Int) * 118242887637500000000 ≤ (117060957129919587307 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345273218851856698456 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G029082P06AtanIndex]
theorem q11EdgeS004G029082P06AtanRatio_exact : (q11EdgeS004G029082P06AtanReduced - (q11EdgeS004G029082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082P06AtanReduced * ((q11EdgeS004G029082P06AtanIndex : Rat) / 4)) = q11EdgeS004G029082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G029082P06AtanReduced = N3.frac (117060957129919587307) (118242887637500000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G029082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G029082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G029082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((117060957129919587307 : Int) * 4 - (3 : Int) * 118242887637500000000) * (118242887637500000000 : Int) = (28378791401794587307 : Int) * 118242887637500000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G029082P06AtanReduced - ((q11EdgeS004G029082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (28378791401794587307) (118242887637500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472971550550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117060957129919587307 : Int) * (3 : Int) * (472971550550000000000 : Int) = (351182871389758761921 : Int) * 118242887637500000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G029082P06AtanReduced * ((q11EdgeS004G029082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (351182871389758761921) (472971550550000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (472971550550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (472971550550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 472971550550000000000 + (351182871389758761921 : Int) * 1) * (472971550550000000000 : Int) = (824154421939758761921 : Int) * 1 * 472971550550000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082P06AtanReduced * ((q11EdgeS004G029082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (824154421939758761921) (472971550550000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (472971550550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (824154421939758761921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (824154421939758761921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (28378791401794587307 : Int) * 472971550550000000000 * (824154421939758761921 : Int) = (113515165607178349228 : Int) * 118242887637500000000 * (824154421939758761921 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082P06AtanReduced - ((q11EdgeS004G029082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P06AtanReduced * ((q11EdgeS004G029082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (113515165607178349228) (824154421939758761921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082P06AtanRatio = N3.frac (113515165607178349228) (824154421939758761921) := rfl
  have hInt35 : (824154421939758761921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (824154421939758761921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (113515165607178349228 : Int) * 824154421939758761921 = (113515165607178349228 : Int) * 824154421939758761921 := rfl
  have hBridge38 : ((q11EdgeS004G029082P06AtanReduced - ((q11EdgeS004G029082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P06AtanReduced * ((q11EdgeS004G029082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082P06AtanDown_exact : rdn q11EdgeS004G029082P06AtanRatio = q11EdgeS004G029082P06AtanDown := by
  have hBridge1 : q11EdgeS004G029082P06AtanRatio = N3.frac (113515165607178349228) (824154421939758761921) := rfl
  have hInt2 : 0 < (824154421939758761921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (151441575985 : Int) * 824154421939758761921 ≤ (113515165607178349228 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 447150513994226889743 rfl
  have hInt4 : (113515165607178349228 : Int) * 1099511627776 < ((151441575985 : Int)+1) * 824154421939758761921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377003907945531872177 rfl
  have hBridge5 : (rdn q11EdgeS004G029082P06AtanRatio) = N3.frac (151441575985) 1099511627776 := root129_rdn_cert (151441575985 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P06AtanDown = N3.frac (151441575985) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (151441575985 : Int) * 1099511627776 = (151441575985 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082P06AtanRatio) = q11EdgeS004G029082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082P06AtanUp_exact : rup q11EdgeS004G029082P06AtanRatio = q11EdgeS004G029082P06AtanUp := by
  have hBridge1 : q11EdgeS004G029082P06AtanRatio = N3.frac (113515165607178349228) (824154421939758761921) := rfl
  have hInt2 : 0 < (824154421939758761921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((151441575986 : Int)-1) * 824154421939758761921 < (113515165607178349228 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447150513994226889742 rfl
  have hInt4 : (113515165607178349228 : Int) * 1099511627776 ≤ (151441575986 : Int) * 824154421939758761921 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377003907945531872178 rfl
  have hBridge5 : (rup q11EdgeS004G029082P06AtanRatio) = N3.frac (151441575986) 1099511627776 := root129_rup_cert (151441575986 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P06AtanUp = N3.frac (75720787993) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (151441575986 : Int) * 549755813888 = (75720787993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082P06AtanRatio) = q11EdgeS004G029082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082P06AtanH0 : Rat := ((254044292525102164529097883407455288327329709696988268923265944949788327268771418707728234711657122957232315514022315659799 : Rat) / (99 * 2 ^ 400))
def q11EdgeS004G029082P06AtanH1 : Rat := ((69695953930170220750597019258506667636035620116178110525830156018358470429499400740298393505884553 : Rat) / (99 * 2 ^ 320))
def q11EdgeS004G029082P06AtanH2 : Rat := ((172582026436998963915850414494954078749879436837139559763214687699681243699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G029082P06AtanH3 : Rat := ((142586884543503056804700408087138303157652099004799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G029082P06AtanH4 : Rat := ((13091773057329536163285911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G029082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P06AtanP1 : Rat := ((22934550936820528720225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G029082P06AtanP2 : Rat := ((525993626673615391553575579141914076324050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G029082P06AtanP3 : Rat := ((12063427623388993322200071353761245200465458661608221231719361390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G029082P06AtanP4 : Rat := ((276669295301262681119107680013687648862165990347796483885151387778282216153203807562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G029082P06AtanP5 : Rat := ((6345286045741049528041198243707922255499028285922185052507304828643139465042711317009322205212550820732900390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G029082P06AtanP6 : Rat := ((145526286024744615705533075607785069121455649428985537967325422989664277086484372263971630344192874928025038008847099529071933837890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G029082P06AtanH6_exact : hsum (-q11EdgeS004G029082P06AtanDown ^ 2) 6 0 = q11EdgeS004G029082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G029082P06AtanDown = N3.frac (151441575985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151441575985 : Int) * (151441575985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22934550936820528720225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P06AtanDown ^ 2) = (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) := pow_two q11EdgeS004G029082P06AtanDown
  have hBridge8 : (q11EdgeS004G029082P06AtanDown ^ 2) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P06AtanDown ^ 2)) = N3.frac (-22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082P06AtanH5_exact : hsum (-q11EdgeS004G029082P06AtanDown ^ 2) 5 1 = q11EdgeS004G029082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G029082P06AtanDown = N3.frac (151441575985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151441575985 : Int) * (151441575985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22934550936820528720225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P06AtanDown ^ 2) = (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) := pow_two q11EdgeS004G029082P06AtanDown
  have hBridge8 : (q11EdgeS004G029082P06AtanDown ^ 2) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P06AtanDown ^ 2)) = N3.frac (-22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-22934550936820528720225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH6)) = q11EdgeS004G029082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P06AtanDown ^ 2) 5 0 q11EdgeS004G029082P06AtanH6 q11EdgeS004G029082P06AtanH5 q11EdgeS004G029082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_330697a0ac8475c4 : q11EdgeS004G029082P06AtanH4 = N3.frac (13091773057329536163285911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P06AtanH4_exact : hsum (-q11EdgeS004G029082P06AtanDown ^ 2) 4 2 = q11EdgeS004G029082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G029082P06AtanDown = N3.frac (151441575985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151441575985 : Int) * (151441575985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22934550936820528720225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P06AtanDown ^ 2) = (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) := pow_two q11EdgeS004G029082P06AtanDown
  have hBridge8 : (q11EdgeS004G029082P06AtanDown ^ 2) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P06AtanDown ^ 2)) = N3.frac (-22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P06AtanH4 = N3.frac (13091773057329536163285911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_330697a0ac8475c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-22934550936820528720225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-22934550936820528720225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH5) = N3.frac (-22934550936820528720225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-22934550936820528720225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13091773057329536163285911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH5)) = N3.frac (13091773057329536163285911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13091773057329536163285911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13091773057329536163285911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH5)) = q11EdgeS004G029082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P06AtanDown ^ 2) 4 1 q11EdgeS004G029082P06AtanH5 q11EdgeS004G029082P06AtanH4 q11EdgeS004G029082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_35882606596d6f0b : q11EdgeS004G029082P06AtanH3 = N3.frac (142586884543503056804700408087138303157652099004799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P06AtanH3_exact : hsum (-q11EdgeS004G029082P06AtanDown ^ 2) 3 3 = q11EdgeS004G029082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G029082P06AtanDown = N3.frac (151441575985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151441575985 : Int) * (151441575985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22934550936820528720225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P06AtanDown ^ 2) = (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) := pow_two q11EdgeS004G029082P06AtanDown
  have hBridge8 : (q11EdgeS004G029082P06AtanDown ^ 2) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P06AtanDown ^ 2)) = N3.frac (-22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P06AtanH3 = N3.frac (142586884543503056804700408087138303157652099004799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_35882606596d6f0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P06AtanH4 = N3.frac (13091773057329536163285911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_330697a0ac8475c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-22934550936820528720225 : Int) * (13091773057329536163285911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-300253936036618871066341478824816541183603249975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH4) = N3.frac (-300253936036618871066341478824816541183603249975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-300253936036618871066341478824816541183603249975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142586884543503056804700408087138303157652099004799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH4)) = N3.frac (142586884543503056804700408087138303157652099004799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142586884543503056804700408087138303157652099004799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142586884543503056804700408087138303157652099004799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH4)) = q11EdgeS004G029082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P06AtanDown ^ 2) 3 2 q11EdgeS004G029082P06AtanH4 q11EdgeS004G029082P06AtanH3 q11EdgeS004G029082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f5f1b9192413fea3 : q11EdgeS004G029082P06AtanH2 = N3.frac (172582026436998963915850414494954078749879436837139559763214687699681243699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P06AtanH2_exact : hsum (-q11EdgeS004G029082P06AtanDown ^ 2) 2 4 = q11EdgeS004G029082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G029082P06AtanDown = N3.frac (151441575985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151441575985 : Int) * (151441575985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22934550936820528720225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P06AtanDown ^ 2) = (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) := pow_two q11EdgeS004G029082P06AtanDown
  have hBridge8 : (q11EdgeS004G029082P06AtanDown ^ 2) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P06AtanDown ^ 2)) = N3.frac (-22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P06AtanH2 = N3.frac (172582026436998963915850414494954078749879436837139559763214687699681243699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5f1b9192413fea3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P06AtanH3 = N3.frac (142586884543503056804700408087138303157652099004799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_35882606596d6f0b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-22934550936820528720225 : Int) * (142586884543503056804700408087138303157652099004799 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-467166595212216942579207615718970863408293790709343418164865245657622825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH3) = N3.frac (-467166595212216942579207615718970863408293790709343418164865245657622825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-467166595212216942579207615718970863408293790709343418164865245657622825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (172582026436998963915850414494954078749879436837139559763214687699681243699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH3)) = N3.frac (172582026436998963915850414494954078749879436837139559763214687699681243699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (172582026436998963915850414494954078749879436837139559763214687699681243699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (172582026436998963915850414494954078749879436837139559763214687699681243699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH3)) = q11EdgeS004G029082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P06AtanDown ^ 2) 2 3 q11EdgeS004G029082P06AtanH3 q11EdgeS004G029082P06AtanH2 q11EdgeS004G029082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_accc91bbb53bc1dc : q11EdgeS004G029082P06AtanH1 = N3.frac (69695953930170220750597019258506667636035620116178110525830156018358470429499400740298393505884553) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P06AtanH1_exact : hsum (-q11EdgeS004G029082P06AtanDown ^ 2) 1 5 = q11EdgeS004G029082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G029082P06AtanDown = N3.frac (151441575985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151441575985 : Int) * (151441575985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22934550936820528720225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P06AtanDown ^ 2) = (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) := pow_two q11EdgeS004G029082P06AtanDown
  have hBridge8 : (q11EdgeS004G029082P06AtanDown ^ 2) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P06AtanDown ^ 2)) = N3.frac (-22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P06AtanH1 = N3.frac (69695953930170220750597019258506667636035620116178110525830156018358470429499400740298393505884553) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_accc91bbb53bc1dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P06AtanH2 = N3.frac (172582026436998963915850414494954078749879436837139559763214687699681243699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5f1b9192413fea3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-22934550936820528720225 : Int) * (172582026436998963915850414494954078749879436837139559763214687699681243699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-791618255219811968438697045088552145853629121591430882422217039774780521261737410459355363022455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH2) = N3.frac (-791618255219811968438697045088552145853629121591430882422217039774780521261737410459355363022455) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-791618255219811968438697045088552145853629121591430882422217039774780521261737410459355363022455 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (69695953930170220750597019258506667636035620116178110525830156018358470429499400740298393505884553 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH2)) = N3.frac (69695953930170220750597019258506667636035620116178110525830156018358470429499400740298393505884553) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (69695953930170220750597019258506667636035620116178110525830156018358470429499400740298393505884553 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (69695953930170220750597019258506667636035620116178110525830156018358470429499400740298393505884553 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH2)) = q11EdgeS004G029082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P06AtanDown ^ 2) 1 4 q11EdgeS004G029082P06AtanH2 q11EdgeS004G029082P06AtanH1 q11EdgeS004G029082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_904dad3f67100ac0 : q11EdgeS004G029082P06AtanH0 = N3.frac (254044292525102164529097883407455288327329709696988268923265944949788327268771418707728234711657122957232315514022315659799) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P06AtanH0_exact : hsum (-q11EdgeS004G029082P06AtanDown ^ 2) 0 6 = q11EdgeS004G029082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G029082P06AtanDown = N3.frac (151441575985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151441575985 : Int) * (151441575985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22934550936820528720225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P06AtanDown ^ 2) = (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) := pow_two q11EdgeS004G029082P06AtanDown
  have hBridge8 : (q11EdgeS004G029082P06AtanDown ^ 2) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P06AtanDown ^ 2)) = N3.frac (-22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P06AtanH0 = N3.frac (254044292525102164529097883407455288327329709696988268923265944949788327268771418707728234711657122957232315514022315659799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_904dad3f67100ac0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P06AtanH1 = N3.frac (69695953930170220750597019258506667636035620116178110525830156018358470429499400740298393505884553) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_accc91bbb53bc1dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-22934550936820528720225 : Int) * (69695953930170220750597019258506667636035620116178110525830156018358470429499400740298393505884553 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-1598445405501785846838114620842887231311163793104858846969331347735787310895859560606655263076522354922098511279686184425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH1) = N3.frac (-1598445405501785846838114620842887231311163793104858846969331347735787310895859560606655263076522354922098511279686184425) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-1598445405501785846838114620842887231311163793104858846969331347735787310895859560606655263076522354922098511279686184425 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (254044292525102164529097883407455288327329709696988268923265944949788327268771418707728234711657122957232315514022315659799 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH1)) = N3.frac (254044292525102164529097883407455288327329709696988268923265944949788327268771418707728234711657122957232315514022315659799) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (254044292525102164529097883407455288327329709696988268923265944949788327268771418707728234711657122957232315514022315659799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (254044292525102164529097883407455288327329709696988268923265944949788327268771418707728234711657122957232315514022315659799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P06AtanDown ^ 2)) * q11EdgeS004G029082P06AtanH1)) = q11EdgeS004G029082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P06AtanDown ^ 2) 0 5 q11EdgeS004G029082P06AtanH1 q11EdgeS004G029082P06AtanH0 q11EdgeS004G029082P06AtanH1_exact hBridge33
theorem q11EdgeS004G029082P06AtanP0_exact : (q11EdgeS004G029082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G029082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3e30eafceeeb90ec : q11EdgeS004G029082P06AtanP1 = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P06AtanP1_exact : (q11EdgeS004G029082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G029082P06AtanP1 = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e30eafceeeb90ec
  have hBridge2 : q11EdgeS004G029082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P06AtanDown = N3.frac (151441575985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151441575985 : Int) * (151441575985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22934550936820528720225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P06AtanDown ^ 2) = (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) := pow_two q11EdgeS004G029082P06AtanDown
  have hBridge10 : (q11EdgeS004G029082P06AtanDown ^ 2) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (22934550936820528720225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22934550936820528720225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P06AtanP0 * (q11EdgeS004G029082P06AtanDown ^ 2)) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22934550936820528720225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (22934550936820528720225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P06AtanP0 * (q11EdgeS004G029082P06AtanDown ^ 2)) = q11EdgeS004G029082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P06AtanDown ^ 2) 0 q11EdgeS004G029082P06AtanP0 q11EdgeS004G029082P06AtanP1 q11EdgeS004G029082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f071e1ffe7643ced : q11EdgeS004G029082P06AtanP2 = N3.frac (525993626673615391553575579141914076324050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P06AtanP2_exact : (q11EdgeS004G029082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G029082P06AtanP2 = N3.frac (525993626673615391553575579141914076324050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f071e1ffe7643ced
  have hBridge2 : q11EdgeS004G029082P06AtanP1 = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e30eafceeeb90ec
  have hBridge3 : q11EdgeS004G029082P06AtanDown = N3.frac (151441575985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151441575985 : Int) * (151441575985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22934550936820528720225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P06AtanDown ^ 2) = (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) := pow_two q11EdgeS004G029082P06AtanDown
  have hBridge10 : (q11EdgeS004G029082P06AtanDown ^ 2) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22934550936820528720225 : Int) * (22934550936820528720225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (525993626673615391553575579141914076324050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P06AtanP1 * (q11EdgeS004G029082P06AtanDown ^ 2)) = N3.frac (525993626673615391553575579141914076324050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (525993626673615391553575579141914076324050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (525993626673615391553575579141914076324050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P06AtanP1 * (q11EdgeS004G029082P06AtanDown ^ 2)) = q11EdgeS004G029082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P06AtanDown ^ 2) 1 q11EdgeS004G029082P06AtanP1 q11EdgeS004G029082P06AtanP2 q11EdgeS004G029082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b30c1919eefc8262 : q11EdgeS004G029082P06AtanP3 = N3.frac (12063427623388993322200071353761245200465458661608221231719361390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P06AtanP3_exact : (q11EdgeS004G029082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G029082P06AtanP3 = N3.frac (12063427623388993322200071353761245200465458661608221231719361390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b30c1919eefc8262
  have hBridge2 : q11EdgeS004G029082P06AtanP2 = N3.frac (525993626673615391553575579141914076324050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f071e1ffe7643ced
  have hBridge3 : q11EdgeS004G029082P06AtanDown = N3.frac (151441575985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151441575985 : Int) * (151441575985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22934550936820528720225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P06AtanDown ^ 2) = (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) := pow_two q11EdgeS004G029082P06AtanDown
  have hBridge10 : (q11EdgeS004G029082P06AtanDown ^ 2) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (525993626673615391553575579141914076324050625 : Int) * (22934550936820528720225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (12063427623388993322200071353761245200465458661608221231719361390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P06AtanP2 * (q11EdgeS004G029082P06AtanDown ^ 2)) = N3.frac (12063427623388993322200071353761245200465458661608221231719361390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12063427623388993322200071353761245200465458661608221231719361390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (12063427623388993322200071353761245200465458661608221231719361390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P06AtanP2 * (q11EdgeS004G029082P06AtanDown ^ 2)) = q11EdgeS004G029082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P06AtanDown ^ 2) 2 q11EdgeS004G029082P06AtanP2 q11EdgeS004G029082P06AtanP3 q11EdgeS004G029082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e485041c7147b190 : q11EdgeS004G029082P06AtanP4 = N3.frac (276669295301262681119107680013687648862165990347796483885151387778282216153203807562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P06AtanP4_exact : (q11EdgeS004G029082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G029082P06AtanP4 = N3.frac (276669295301262681119107680013687648862165990347796483885151387778282216153203807562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e485041c7147b190
  have hBridge2 : q11EdgeS004G029082P06AtanP3 = N3.frac (12063427623388993322200071353761245200465458661608221231719361390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b30c1919eefc8262
  have hBridge3 : q11EdgeS004G029082P06AtanDown = N3.frac (151441575985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151441575985 : Int) * (151441575985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22934550936820528720225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P06AtanDown ^ 2) = (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) := pow_two q11EdgeS004G029082P06AtanDown
  have hBridge10 : (q11EdgeS004G029082P06AtanDown ^ 2) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12063427623388993322200071353761245200465458661608221231719361390625 : Int) * (22934550936820528720225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (276669295301262681119107680013687648862165990347796483885151387778282216153203807562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P06AtanP3 * (q11EdgeS004G029082P06AtanDown ^ 2)) = N3.frac (276669295301262681119107680013687648862165990347796483885151387778282216153203807562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (276669295301262681119107680013687648862165990347796483885151387778282216153203807562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (276669295301262681119107680013687648862165990347796483885151387778282216153203807562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P06AtanP3 * (q11EdgeS004G029082P06AtanDown ^ 2)) = q11EdgeS004G029082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P06AtanDown ^ 2) 3 q11EdgeS004G029082P06AtanP3 q11EdgeS004G029082P06AtanP4 q11EdgeS004G029082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3d8b4fe5f2ded4df : q11EdgeS004G029082P06AtanP5 = N3.frac (6345286045741049528041198243707922255499028285922185052507304828643139465042711317009322205212550820732900390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P06AtanP5_exact : (q11EdgeS004G029082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G029082P06AtanP5 = N3.frac (6345286045741049528041198243707922255499028285922185052507304828643139465042711317009322205212550820732900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d8b4fe5f2ded4df
  have hBridge2 : q11EdgeS004G029082P06AtanP4 = N3.frac (276669295301262681119107680013687648862165990347796483885151387778282216153203807562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e485041c7147b190
  have hBridge3 : q11EdgeS004G029082P06AtanDown = N3.frac (151441575985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151441575985 : Int) * (151441575985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22934550936820528720225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P06AtanDown ^ 2) = (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) := pow_two q11EdgeS004G029082P06AtanDown
  have hBridge10 : (q11EdgeS004G029082P06AtanDown ^ 2) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (276669295301262681119107680013687648862165990347796483885151387778282216153203807562890625 : Int) * (22934550936820528720225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6345286045741049528041198243707922255499028285922185052507304828643139465042711317009322205212550820732900390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P06AtanP4 * (q11EdgeS004G029082P06AtanDown ^ 2)) = N3.frac (6345286045741049528041198243707922255499028285922185052507304828643139465042711317009322205212550820732900390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6345286045741049528041198243707922255499028285922185052507304828643139465042711317009322205212550820732900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6345286045741049528041198243707922255499028285922185052507304828643139465042711317009322205212550820732900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P06AtanP4 * (q11EdgeS004G029082P06AtanDown ^ 2)) = q11EdgeS004G029082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P06AtanDown ^ 2) 4 q11EdgeS004G029082P06AtanP4 q11EdgeS004G029082P06AtanP5 q11EdgeS004G029082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5550c97614124850 : q11EdgeS004G029082P06AtanP6 = N3.frac (145526286024744615705533075607785069121455649428985537967325422989664277086484372263971630344192874928025038008847099529071933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P06AtanP6_exact : (q11EdgeS004G029082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G029082P06AtanP6 = N3.frac (145526286024744615705533075607785069121455649428985537967325422989664277086484372263971630344192874928025038008847099529071933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5550c97614124850
  have hBridge2 : q11EdgeS004G029082P06AtanP5 = N3.frac (6345286045741049528041198243707922255499028285922185052507304828643139465042711317009322205212550820732900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d8b4fe5f2ded4df
  have hBridge3 : q11EdgeS004G029082P06AtanDown = N3.frac (151441575985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151441575985 : Int) * (151441575985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22934550936820528720225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P06AtanDown ^ 2) = (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanDown) := pow_two q11EdgeS004G029082P06AtanDown
  have hBridge10 : (q11EdgeS004G029082P06AtanDown ^ 2) = N3.frac (22934550936820528720225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6345286045741049528041198243707922255499028285922185052507304828643139465042711317009322205212550820732900390625 : Int) * (22934550936820528720225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (145526286024744615705533075607785069121455649428985537967325422989664277086484372263971630344192874928025038008847099529071933837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P06AtanP5 * (q11EdgeS004G029082P06AtanDown ^ 2)) = N3.frac (145526286024744615705533075607785069121455649428985537967325422989664277086484372263971630344192874928025038008847099529071933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145526286024744615705533075607785069121455649428985537967325422989664277086484372263971630344192874928025038008847099529071933837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (145526286024744615705533075607785069121455649428985537967325422989664277086484372263971630344192874928025038008847099529071933837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P06AtanP5 * (q11EdgeS004G029082P06AtanDown ^ 2)) = q11EdgeS004G029082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P06AtanDown ^ 2) 5 q11EdgeS004G029082P06AtanP5 q11EdgeS004G029082P06AtanP6 q11EdgeS004G029082P06AtanP5_exact hBridge19
def q11EdgeS004G029082P06AtanSeries : QI := ⟨((604640965706964360268617067518574334617225022687658206686666027709310375528675454440035864279655604162113210315060415690919411478348396386582515734989798458445 : Rat) / (1287 * 2 ^ 520)), ((604640965715345719213234328171661094359577079978531922275783678151955984003309786548527420293538836771417499042380917780793329364879441318280437298274208758707 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS004G029082P06AtanShifted : QI := ⟨((1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337 : Rat) / (613689422607421875 * 2 ^ 520)), ((1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G029082P06AtanPositive : QI := ⟨((1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337 : Rat) / (613689422607421875 * 2 ^ 520)), ((1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G029082P06AtanValue : QI := ⟨((858031615921 : Rat) / 1099511627776), ((214507903981 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_78a50a09d1855c9d : q11EdgeS004G029082P06AtanSeries.lo = N3.frac (604640965706964360268617067518574334617225022687658206686666027709310375528675454440035864279655604162113210315060415690919411478348396386582515734989798458445) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_389f2cb67588da76 : q11EdgeS004G029082P06AtanSeries.hi = N3.frac (604640965715345719213234328171661094359577079978531922275783678151955984003309786548527420293538836771417499042380917780793329364879441318280437298274208758707) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P06AtanSeries_exact : atser q11EdgeS004G029082P06AtanRatio = q11EdgeS004G029082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082P06AtanRatio q11EdgeS004G029082P06AtanDown q11EdgeS004G029082P06AtanUp q11EdgeS004G029082P06AtanH0 q11EdgeS004G029082P06AtanP6 q11EdgeS004G029082P06AtanSeries
    q11EdgeS004G029082P06AtanDown_exact q11EdgeS004G029082P06AtanUp_exact q11EdgeS004G029082P06AtanH0_exact q11EdgeS004G029082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P06AtanDown = N3.frac (151441575985) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G029082P06AtanUp = N3.frac (75720787993) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G029082P06AtanH0 = N3.frac (254044292525102164529097883407455288327329709696988268923265944949788327268771418707728234711657122957232315514022315659799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_904dad3f67100ac0
  have hBridge7 : q11EdgeS004G029082P06AtanP6 = N3.frac (145526286024744615705533075607785069121455649428985537967325422989664277086484372263971630344192874928025038008847099529071933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5550c97614124850
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (151441575985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151441575985 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G029082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (151441575985 : Int) * (254044292525102164529097883407455288327329709696988268923265944949788327268771418707728234711657122957232315514022315659799 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (38472868029995826969421348853552810762713385783224440253796393736476195973739694323822675963815336751594185615214304849979105668327015 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanH0) = N3.frac (38472868029995826969421348853552810762713385783224440253796393736476195973739694323822675963815336751594185615214304849979105668327015) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (151441575985 : Int) * (145526286024744615705533075607785069121455649428985537967325422989664277086484372263971630344192874928025038008847099529071933837890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22038730102831205309589111654587132602905402926807235209544815492911508488032917478729286134654416971908105199599331125578804984841805758056640625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanP6) = N3.frac (22038730102831205309589111654587132602905402926807235209544815492911508488032917478729286134654416971908105199599331125578804984841805758056640625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (22038730102831205309589111654587132602905402926807235209544815492911508488032917478729286134654416971908105199599331125578804984841805758056640625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (22038730102831205309589111654587132602905402926807235209544815492911508488032917478729286134654416971908105199599331125578804984841805758056640625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanP6) / (13 : Rat)) = N3.frac (22038730102831205309589111654587132602905402926807235209544815492911508488032917478729286134654416971908105199599331125578804984841805758056640625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((38472868029995826969421348853552810762713385783224440253796393736476195973739694323822675963815336751594185615214304849979105668327015 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (22038730102831205309589111654587132602905402926807235209544815492911508488032917478729286134654416971908105199599331125578804984841805758056640625 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (604640965706964360268617067518574334617225022687658206686666027709310375528675454440035864279655604162113210315060415690919411478348396386582515734989798458445 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanH0) - ((q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanP6) / (13 : Rat))) = N3.frac (604640965706964360268617067518574334617225022687658206686666027709310375528675454440035864279655604162113210315060415690919411478348396386582515734989798458445) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((38472868029995826969421348853552810762713385783224440253796393736476195973739694323822675963815336751594185615214304849979105668327015 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (22038730102831205309589111654587132602905402926807235209544815492911508488032917478729286134654416971908105199599331125578804984841805758056640625 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (604640965711328028828977646169872978724833274943033476466173860280800248996271933120666381940444002816774784875498220520440079041212999773581193275085013302195 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanH0) + ((q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanP6) / (13 : Rat))) = N3.frac (604640965711328028828977646169872978724833274943033476466173860280800248996271933120666381940444002816774784875498220520440079041212999773581193275085013302195) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((75720787993 : Int) * 1099511627776 - (151441575985 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G029082P06AtanUp - q11EdgeS004G029082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((604640965711328028828977646169872978724833274943033476466173860280800248996271933120666381940444002816774784875498220520440079041212999773581193275085013302195 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (604640965715345719213234328171661094359577079978531922275783678151955984003309786548527420293538836771417499042380917780793329364879441318280437298274208758707 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanH0) + ((q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P06AtanUp - q11EdgeS004G029082P06AtanDown)) = N3.frac (604640965715345719213234328171661094359577079978531922275783678151955984003309786548527420293538836771417499042380917780793329364879441318280437298274208758707) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G029082P06AtanSeries.lo = N3.frac (604640965706964360268617067518574334617225022687658206686666027709310375528675454440035864279655604162113210315060415690919411478348396386582515734989798458445) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78a50a09d1855c9d
  have hBridge52 : q11EdgeS004G029082P06AtanSeries.hi = N3.frac (604640965715345719213234328171661094359577079978531922275783678151955984003309786548527420293538836771417499042380917780793329364879441318280437298274208758707) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_389f2cb67588da76
  have hInt53 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (604640965706964360268617067518574334617225022687658206686666027709310375528675454440035864279655604162113210315060415690919411478348396386582515734989798458445 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (604640965706964360268617067518574334617225022687658206686666027709310375528675454440035864279655604162113210315060415690919411478348396386582515734989798458445 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanH0) - ((q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanP6) / (13 : Rat))) = q11EdgeS004G029082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (604640965715345719213234328171661094359577079978531922275783678151955984003309786548527420293538836771417499042380917780793329364879441318280437298274208758707 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (604640965715345719213234328171661094359577079978531922275783678151955984003309786548527420293538836771417499042380917780793329364879441318280437298274208758707 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanH0) + ((q11EdgeS004G029082P06AtanDown * q11EdgeS004G029082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P06AtanUp - q11EdgeS004G029082P06AtanDown)) = q11EdgeS004G029082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b3092c55e03a0cf5 : q11EdgeS004G029082P06AtanShifted.lo = N3.frac (1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1dc6b058daa604e : q11EdgeS004G029082P06AtanShifted.hi = N3.frac (1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P06AtanShifted_exact : atanS q11EdgeS004G029082P06AtanReduced = q11EdgeS004G029082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082P06AtanReduced q11EdgeS004G029082P06AtanRatio q11EdgeS004G029082P06AtanIndex q11EdgeS004G029082P06AtanSeries q11EdgeS004G029082P06AtanShifted
    q11EdgeS004G029082P06AtanIndex_exact q11EdgeS004G029082P06AtanRatio_exact q11EdgeS004G029082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G029082P06AtanSeries.lo = N3.frac (604640965706964360268617067518574334617225022687658206686666027709310375528675454440035864279655604162113210315060415690919411478348396386582515734989798458445) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78a50a09d1855c9d
  have hBridge9 : q11EdgeS004G029082P06AtanSeries.hi = N3.frac (604640965715345719213234328171661094359577079978531922275783678151955984003309786548527420293538836771417499042380917780793329364879441318280437298274208758707) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_389f2cb67588da76
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (604640965706964360268617067518574334617225022687658206686666027709310375528675454440035864279655604162113210315060415690919411478348396386582515734989798458445 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G029082P06AtanSeries.lo) = N3.frac (1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (604640965715345719213234328171661094359577079978531922275783678151955984003309786548527420293538836771417499042380917780793329364879441318280437298274208758707 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G029082P06AtanSeries.hi) = N3.frac (1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G029082P06AtanShifted.lo = N3.frac (1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3092c55e03a0cf5
  have hBridge21 : q11EdgeS004G029082P06AtanShifted.hi = N3.frac (1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1dc6b058daa604e
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G029082P06AtanSeries.lo) = q11EdgeS004G029082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G029082P06AtanSeries.hi) = q11EdgeS004G029082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G029082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_182cba5fc446f49a : q11EdgeS004G029082P06AtanPositive.lo = N3.frac (1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfcaa130b08c2feb : q11EdgeS004G029082P06AtanPositive.hi = N3.frac (1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P06AtanPositive_exact : atanP q11EdgeS004G029082P06AtanMagnitude = q11EdgeS004G029082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082P06AtanMagnitude q11EdgeS004G029082P06AtanReduced q11EdgeS004G029082P06AtanShifted q11EdgeS004G029082P06AtanPositive
    q11EdgeS004G029082P06AtanReduced_exact q11EdgeS004G029082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P06AtanMagnitude = N3.frac (117060957129919587307) (118242887637500000000) := rfl
  have hInt5 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (117060957129919587307 : Int) * 1 ≤ (1 : Int) * 118242887637500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1181930507580412693 rfl
  have hBridge8 : q11EdgeS004G029082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P06AtanShifted.lo = N3.frac (1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3092c55e03a0cf5
  have hBridge10 : q11EdgeS004G029082P06AtanShifted.hi = N3.frac (1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1dc6b058daa604e
  have hBridge11 : q11EdgeS004G029082P06AtanPositive.lo = N3.frac (1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_182cba5fc446f49a
  have hBridge12 : q11EdgeS004G029082P06AtanPositive.hi = N3.frac (1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfcaa130b08c2feb
  have hInt13 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G029082P06AtanShifted.lo = q11EdgeS004G029082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt19 : (1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G029082P06AtanShifted.hi = q11EdgeS004G029082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G029082P06AtanValue_exact : atanI q11EdgeS004G029082P06AtanArgument = q11EdgeS004G029082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082P06AtanArgument q11EdgeS004G029082P06AtanMagnitude q11EdgeS004G029082P06AtanPositive q11EdgeS004G029082P06AtanValue
    q11EdgeS004G029082P06AtanMagnitude_exact q11EdgeS004G029082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P06AtanArgument = N3.frac (117060957129919587307) (118242887637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt7 : (0 : Int) * 118242887637500000000 ≤ (117060957129919587307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117060957129919587307 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G029082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P06AtanPositive.lo = N3.frac (1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_182cba5fc446f49a
  have hBridge10 : q11EdgeS004G029082P06AtanPositive.hi = N3.frac (1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfcaa130b08c2feb
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (858031615921 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1307188757397639583478702216219081616233569115730886725210113570403164790729109594045638636323053028926792657963326086041540673088838176334150986087616031907397055721622208512 rfl
  have hInt13 : (1643803297365435381472274841374299230617392303842191977192314155253012418660193476710766436728723183900546644045228232140755711054399562123786773665374584676751691411397948337 : Int) * 1099511627776 < ((858031615921 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 799238098783527709874785353689478438217840040897825466822384424966697307257298482021745668088666296199802923272758819652890631498439074095665921416147424092602944278377791487 rfl
  have hBridge14 : (rdn q11EdgeS004G029082P06AtanPositive.lo) = N3.frac (858031615921) 1099511627776 := root129_rdn_cert (858031615921 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((858031615924 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1488580965706840171488115666071102144005092862206897132920725038332794276033688347847364241406783452149295908447752220340403105873751191411142544063754159522506442074245562367 rfl
  have hInt17 : (1643803297369431924855412905733668893423876006718799200762389444053389227544613713939387658772904828473207641367351830285287823205980116544183964504456457598006512896538430543 : Int) * 1099511627776 ≤ (858031615924 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 617845890474327121865371903837457910446316294421815059111772957037067821952719728220020063004935872977299672788332685354028198713526059018674363440009296477493557925754437632 rfl
  have hBridge18 : (rup q11EdgeS004G029082P06AtanPositive.hi) = N3.frac (858031615924) 1099511627776 := root129_rup_cert (858031615924 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G029082P06AtanValue.lo = N3.frac (858031615921) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G029082P06AtanValue.hi = N3.frac (214507903981) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (858031615921 : Int) * 1099511627776 = (858031615921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G029082P06AtanPositive.lo) = q11EdgeS004G029082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (858031615924 : Int) * 274877906944 = (214507903981 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G029082P06AtanPositive.hi) = q11EdgeS004G029082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G029082P06 : EV := ⟨⟨((36575040477 : Rat) / 1099511627776), ((18287520241 : Rat) / 549755813888)⟩, ⟨((546719866247 : Rat) / 2199023255552), ((273359933125 : Rat) / 1099511627776)⟩, ⟨((858031615921 : Rat) / 1099511627776), ((214507903981 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G029082P06AtU_exact : edge q11EdgeS004G029082P06U q11EdgeS004G029082Y = q11EdgeS004G029082P06 := by
  refine q11Edge082_exact q11EdgeS004G029082P06U q11EdgeS004G029082Y q11EdgeS004G029082P06LogArgument q11EdgeS004G029082P06AtanArgument q11EdgeS004G029082P06LogValue q11EdgeS004G029082P06AtanValue q11EdgeS004G029082P06
    q11EdgeS004G029082P06LogArgument_exact q11EdgeS004G029082P06AtanArgument_exact q11EdgeS004G029082P06LogValue_exact q11EdgeS004G029082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P06U = N3.frac (351182871389758761921) (389284149374231645000) := rfl
  have hBridge5 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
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
  have hInt17 : 0 < (389284149374231645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389284149374231644999 rfl
  have hInt18 : (0 : Int) * 389284149374231645000 ≤ (351182871389758761921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351182871389758761921 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G029082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082P06LogValue.lo = N3.frac (546719866247) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G029082P06LogValue.hi = N3.frac (273359933125) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (546719866247 : Int) * (2199023255552 : Int) = (546719866247 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P06LogValue.lo) = N3.frac (546719866247) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (273359933125 : Int) * (1099511627776 : Int) = (273359933125 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P06LogValue.hi) = N3.frac (273359933125) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082P06AtanValue.lo = N3.frac (858031615921) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G029082P06AtanValue.hi = N3.frac (214507903981) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((546719866247 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1652303389305 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1652303389305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171208979498342787113296068608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (351182871389758761921 : Int) * (-1652303389305 : Int) * (171208979498342787113296068608000 : Int) = (-116052129732632063597677774530981 : Int) * 389284149374231645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P06LogValue.lo) - (1 : Rat))) = N3.frac (-116052129732632063597677774530981) (171208979498342787113296068608000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (858031615921 : Int) * (2675140304661606048645251072 : Int) = (1902302549076925482686953125 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082P06AtanValue.lo) = N3.frac (1902302549076925482686953125) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171208979498342787113296068608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171208979498342787113296068608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-116052129732632063597677774530981 : Int) * 2675140304661606048645251072 + (1902302549076925482686953125 : Int) * 171208979498342787113296068608000) * (171208979498342787113296068608000 : Int) = (5695233408291167294287225469019 : Int) * 171208979498342787113296068608000 * 2675140304661606048645251072 := rfl
  have hBridge57 : ((q11EdgeS004G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P06AtanValue.lo)) = N3.frac (5695233408291167294287225469019) (171208979498342787113296068608000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((273359933125 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-826151694651 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P06LogValue.hi) - (1 : Rat)) = N3.frac (-826151694651) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (351182871389758761921 : Int) * (-826151694651 : Int) * (428022448745856967783240171520000 : Int) = (-290130324331053384687109798184571 : Int) * 389284149374231645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P06LogValue.hi) - (1 : Rat))) = N3.frac (-290130324331053384687109798184571) (428022448745856967783240171520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (668785076165401512161312768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (214507903981 : Int) * (668785076165401512161312768 : Int) = (475575637270894161279140625 : Int) * 77856829874846329 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082P06AtanValue.hi) = N3.frac (475575637270894161279140625) (668785076165401512161312768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (668785076165401512161312768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-290130324331053384687109798184571 : Int) * 668785076165401512161312768 + (475575637270894161279140625 : Int) * 428022448745856967783240171520000) * (428022448745856967783240171520000 : Int) = (14238083522318878531540201815429 : Int) * 428022448745856967783240171520000 * 668785076165401512161312768 := rfl
  have hBridge77 : ((q11EdgeS004G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P06AtanValue.hi)) = N3.frac (14238083522318878531540201815429) (428022448745856967783240171520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171208979498342787113296068608000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (36575040477 : Int) * 171208979498342787113296068608000 ≤ (5695233408291167294287225469019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136727173215083206901236701855744 rfl
  have hInt80 : (5695233408291167294287225469019 : Int) * 1099511627776 < ((36575040477 : Int)+1) * 171208979498342787113296068608000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34481806283259580212059366752255 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P06AtanValue.lo))) = N3.frac (36575040477) 1099511627776 := root129_rdn_cert (36575040477 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (428022448745856967783240171520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((36575040482 : Int)-1) * 428022448745856967783240171520000 < (14238083522318878531540201815429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379007482640665747776506800635903 rfl
  have hInt84 : (14238083522318878531540201815429 : Int) * 1099511627776 ≤ (36575040482 : Int) * 428022448745856967783240171520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49014966105191220006733370884096 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P06AtanValue.hi))) = N3.frac (36575040482) 1099511627776 := root129_rup_cert (36575040482 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082P06.g.lo = N3.frac (36575040477) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (36575040477 : Int) * 1099511627776 = (36575040477 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P06AtanValue.lo))) = q11EdgeS004G029082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082P06.g.hi = N3.frac (18287520241) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36575040482 : Int) * 549755813888 = (18287520241 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P06AtanValue.hi))) = q11EdgeS004G029082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082P06.l.lo = N3.frac (546719866247) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (546719866247 : Int) * 2199023255552 = (546719866247 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P06LogValue.lo) = q11EdgeS004G029082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082P06.l.hi = N3.frac (273359933125) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (273359933125 : Int) * 1099511627776 = (273359933125 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P06LogValue.hi) = q11EdgeS004G029082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082P06.a.lo = N3.frac (858031615921) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (858031615921 : Int) * 1099511627776 = (858031615921 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G029082P06AtanValue.lo = q11EdgeS004G029082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082P06.a.hi = N3.frac (214507903981) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (214507903981 : Int) * 274877906944 = (214507903981 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G029082P06AtanValue.hi = q11EdgeS004G029082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082P06_exact : edge (q11EdgeS004G029082X - pinnedEdge 6) q11EdgeS004G029082Y = q11EdgeS004G029082P06 := by
  rw [q11EdgeS004G029082P06U_exact]
  exact q11EdgeS004G029082P06AtU_exact

end Li2Lean.P0.Q11Data
end
