/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G007.Coordinates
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
def q11EdgeS001G007082P06U : Rat := ((7024359973807670619009 : Rat) / 5006642345846226205000)
def q11EdgeS001G007082P06LogArgument : Rat := ((49515798670892273272924736882324381232142081 : Rat) / 25066467579220602928519400240028702025000000)
def q11EdgeS001G007082P06AtanArgument : Rat := ((7024359973807670619009 : Rat) / 417331557950000000000)
theorem q11EdgeS001G007082P06U_exact : q11EdgeS001G007082X - pinnedEdge 6 = q11EdgeS001G007082P06U := by
  have hBridge1 : q11EdgeS001G007082X = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031002319653896824009 : Int) * 32 - (32 : Int) * 5006642345846226205000) * (5006642345846226205000 : Int) = (7024359973807670619009 : Int) * 5006642345846226205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G007082X - pinnedEdge 6) = N3.frac (7024359973807670619009) (5006642345846226205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G007082P06U = N3.frac (7024359973807670619009) (5006642345846226205000) := rfl
  have hInt9 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7024359973807670619009 : Int) * 5006642345846226205000 = (7024359973807670619009 : Int) * 5006642345846226205000 := rfl
  have hBridge12 : (q11EdgeS001G007082X - pinnedEdge 6) = q11EdgeS001G007082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G007082P06LogArgument_exact : q11EdgeS001G007082P06U ^ 2 + q11EdgeS001G007082Y ^ 2 = q11EdgeS001G007082P06LogArgument := by
  have hBridge1 : q11EdgeS001G007082P06U = N3.frac (7024359973807670619009) (5006642345846226205000) := rfl
  have hInt2 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7024359973807670619009 : Int) * (7024359973807670619009 : Int) * (25066467579220602928519400240028702025000000 : Int) = (49341633041631299064722236882324381232142081 : Int) * 5006642345846226205000 * 5006642345846226205000 := rfl
  have hBridge6 : (q11EdgeS001G007082P06U * q11EdgeS001G007082P06U) = N3.frac (49341633041631299064722236882324381232142081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P06U ^ 2) = (q11EdgeS001G007082P06U * q11EdgeS001G007082P06U) := pow_two q11EdgeS001G007082P06U
  have hBridge8 : (q11EdgeS001G007082P06U ^ 2) = N3.frac (49341633041631299064722236882324381232142081) (25066467579220602928519400240028702025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt10 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002658703168824117140776009601148081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83466311590000000 : Int) * (83466311590000000 : Int) * (1002658703168824117140776009601148081 : Int) = (6966625170438968328100000000000000 : Int) * 1001328469169245241 * 1001328469169245241 := rfl
  have hBridge14 : (q11EdgeS001G007082Y * q11EdgeS001G007082Y) = N3.frac (6966625170438968328100000000000000) (1002658703168824117140776009601148081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G007082Y ^ 2) = (q11EdgeS001G007082Y * q11EdgeS001G007082Y) := pow_two q11EdgeS001G007082Y
  have hBridge16 : (q11EdgeS001G007082Y ^ 2) = N3.frac (6966625170438968328100000000000000) (1002658703168824117140776009601148081) := hBridge15.trans hBridge14
  have hInt17 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002658703168824117140776009601148081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49341633041631299064722236882324381232142081 : Int) * 1002658703168824117140776009601148081 + (6966625170438968328100000000000000 : Int) * 25066467579220602928519400240028702025000000) * (25066467579220602928519400240028702025000000 : Int) = (49515798670892273272924736882324381232142081 : Int) * 25066467579220602928519400240028702025000000 * 1002658703168824117140776009601148081 := rfl
  have hBridge21 : ((q11EdgeS001G007082P06U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = N3.frac (49515798670892273272924736882324381232142081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G007082P06LogArgument = N3.frac (49515798670892273272924736882324381232142081) (25066467579220602928519400240028702025000000) := rfl
  have hInt23 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49515798670892273272924736882324381232142081 : Int) * 25066467579220602928519400240028702025000000 = (49515798670892273272924736882324381232142081 : Int) * 25066467579220602928519400240028702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G007082P06U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = q11EdgeS001G007082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G007082P06AtanArgument_exact : q11EdgeS001G007082P06U / q11EdgeS001G007082Y = q11EdgeS001G007082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G007082P06U = N3.frac (7024359973807670619009) (5006642345846226205000) := rfl
  have hBridge2 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83466311590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7024359973807670619009 : Int) * 1001328469169245241 * (417331557950000000000 : Int) = (7024359973807670619009 : Int) * 5006642345846226205000 * (83466311590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G007082P06U / q11EdgeS001G007082Y) = N3.frac (7024359973807670619009) (417331557950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G007082P06AtanArgument = N3.frac (7024359973807670619009) (417331557950000000000) := rfl
  have hInt10 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7024359973807670619009 : Int) * 417331557950000000000 = (7024359973807670619009 : Int) * 417331557950000000000 := rfl
  have hBridge13 : (q11EdgeS001G007082P06U / q11EdgeS001G007082Y) = q11EdgeS001G007082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G007082P06LogK : Int := 1
def q11EdgeS001G007082P06LogDown : Rat := ((1085976638415 : Rat) / 1099511627776)
def q11EdgeS001G007082P06LogUp : Rat := ((67873539901 : Rat) / 68719476736)
def q11EdgeS001G007082P06LogY : Rat := ((-13534989361 : Rat) / 2185488266191)
theorem q11EdgeS001G007082P06LogK_exact : logRed q11EdgeS001G007082P06LogArgument = q11EdgeS001G007082P06LogK := by
  have hBridge1 : q11EdgeS001G007082P06LogArgument = N3.frac (49515798670892273272924736882324381232142081) (25066467579220602928519400240028702025000000) := rfl
  have hInt2 : (25066467579220602928519400240028702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4581508408261511754550317689073233016832321 : Int) * 49515798670892273272924736882324381232142081 + (-9050220069322222914857490218868737821392081 : Int) * 25066467579220602928519400240028702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G007082P06LogArgument.num = (49515798670892273272924736882324381232142081 : Int) ∧ q11EdgeS001G007082P06LogArgument.den = (25066467579220602928519400240028702025000000 : Nat) := N3.canonical hInt2 (4581508408261511754550317689073233016832321) (-9050220069322222914857490218868737821392081) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49515798670892273272924736882324381232142081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49515798670892273272924736882324381232142081 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49515798670892273272924736882324381232142081 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25066467579220602928519400240028702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25066467579220602928519400240028702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25066467579220602928519400240028702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50132935158441205857038800480057404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49515798670892273272924736882324381232142081 : Int) * 1 * (50132935158441205857038800480057404050000000 : Int) = (49515798670892273272924736882324381232142081 : Int) * 25066467579220602928519400240028702025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G007082P06LogArgument / pow2z (1 : Int)) = N3.frac (49515798670892273272924736882324381232142081) (50132935158441205857038800480057404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50132935158441205857038800480057404050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50132935158441205857038800480057404049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49515798670892273272924736882324381232142081 : Int) * 3 ≤ (4 : Int) * 50132935158441205857038800480057404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51984344621088003609380991273256472503573757 rfl
  have hBridge42 : (q11EdgeS001G007082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50132935158441205857038800480057404050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50132935158441205857038800480057404049999999 rfl
  have hInt45 : (2 : Int) * 50132935158441205857038800480057404050000000 ≤ (49515798670892273272924736882324381232142081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48281525695794408104696609686858335596426243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G007082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G007082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G007082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49515798670892273272924736882324381232142081 : Int) - (Nat.log2 25066467579220602928519400240028702025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G007082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G007082P06LogDown_exact : rdn (q11EdgeS001G007082P06LogArgument / pow2z q11EdgeS001G007082P06LogK) = q11EdgeS001G007082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G007082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P06LogArgument = N3.frac (49515798670892273272924736882324381232142081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50132935158441205857038800480057404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49515798670892273272924736882324381232142081 : Int) * 1 * (50132935158441205857038800480057404050000000 : Int) = (49515798670892273272924736882324381232142081 : Int) * 25066467579220602928519400240028702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P06LogArgument / pow2z q11EdgeS001G007082P06LogK) = N3.frac (49515798670892273272924736882324381232142081) (50132935158441205857038800480057404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50132935158441205857038800480057404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085976638415 : Int) * 50132935158441205857038800480057404050000000 ≤ (49515798670892273272924736882324381232142081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20314548608490946264355874554117430868041856 rfl
  have hInt18 : (49515798670892273272924736882324381232142081 : Int) * 1099511627776 < ((1085976638415 : Int)+1) * 50132935158441205857038800480057404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29818386549950259592682925925939973181958143 rfl
  have hBridge19 : (rdn (q11EdgeS001G007082P06LogArgument / pow2z q11EdgeS001G007082P06LogK)) = N3.frac (1085976638415) 1099511627776 := root129_rdn_cert (1085976638415 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P06LogDown = N3.frac (1085976638415) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085976638415 : Int) * 1099511627776 = (1085976638415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G007082P06LogArgument / pow2z q11EdgeS001G007082P06LogK)) = q11EdgeS001G007082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P06LogUp_exact : rup (q11EdgeS001G007082P06LogArgument / pow2z q11EdgeS001G007082P06LogK) = q11EdgeS001G007082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G007082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P06LogArgument = N3.frac (49515798670892273272924736882324381232142081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50132935158441205857038800480057404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49515798670892273272924736882324381232142081 : Int) * 1 * (50132935158441205857038800480057404050000000 : Int) = (49515798670892273272924736882324381232142081 : Int) * 25066467579220602928519400240028702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P06LogArgument / pow2z q11EdgeS001G007082P06LogK) = N3.frac (49515798670892273272924736882324381232142081) (50132935158441205857038800480057404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50132935158441205857038800480057404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085976638416 : Int)-1) * 50132935158441205857038800480057404050000000 < (49515798670892273272924736882324381232142081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20314548608490946264355874554117430868041855 rfl
  have hInt18 : (49515798670892273272924736882324381232142081 : Int) * 1099511627776 ≤ (1085976638416 : Int) * 50132935158441205857038800480057404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29818386549950259592682925925939973181958144 rfl
  have hBridge19 : (rup (q11EdgeS001G007082P06LogArgument / pow2z q11EdgeS001G007082P06LogK)) = N3.frac (1085976638416) 1099511627776 := root129_rup_cert (1085976638416 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P06LogUp = N3.frac (67873539901) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085976638416 : Int) * 68719476736 = (67873539901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G007082P06LogArgument / pow2z q11EdgeS001G007082P06LogK)) = q11EdgeS001G007082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P06LogY_exact : logCoordinate q11EdgeS001G007082P06LogDown = q11EdgeS001G007082P06LogY := by
  have hBridge1 : q11EdgeS001G007082P06LogDown = N3.frac (1085976638415) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1085976638415 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-13534989361 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G007082P06LogDown - (1 : Rat)) = N3.frac (-13534989361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1085976638415 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2185488266191 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G007082P06LogDown + (1 : Rat)) = N3.frac (2185488266191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13534989361 : Int) * 1099511627776 * (2185488266191 : Int) = (-13534989361 : Int) * 1099511627776 * (2185488266191 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G007082P06LogDown - (1 : Rat)) / (q11EdgeS001G007082P06LogDown + (1 : Rat))) = N3.frac (-13534989361) (2185488266191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G007082P06LogDown = ((q11EdgeS001G007082P06LogDown - (1 : Rat)) / (q11EdgeS001G007082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G007082P06LogDown = N3.frac (-13534989361) (2185488266191) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G007082P06LogY = N3.frac (-13534989361) (2185488266191) := rfl
  have hInt23 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13534989361 : Int) * 2185488266191 = (-13534989361 : Int) * 2185488266191 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G007082P06LogDown = q11EdgeS001G007082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G007082P06LogH0 : Rat := ((8613776175524984742580047819168196413249710034789423124176176062543865692173518685524607094048633672831441622249400769681440748 : Rat) / 8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465)
def q11EdgeS001G007082P06LogH1 : Rat := ((601145792399168989834572688799364703274924906418936484980580204818398893120169528742534416197935821923 : Rat) / 1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265)
def q11EdgeS001G007082P06LogH2 : Rat := ((75515483530936597612149938373320599914423953785567684894276471239715704992608 : Rat) / 377567073430763404268021482947729177095440241184396431931113167480392957841065)
def q11EdgeS001G007082P06LogH3 : Rat := ((2258614265981068160851333104100737893057836658929199 : Rat) / 15809828216916803214241455295890589109991007449901173)
def q11EdgeS001G007082P06LogH4 : Rat := ((52541597341676997458828180 : Rat) / 472859537204195784091199619)
def q11EdgeS001G007082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P06LogP1 : Rat := ((183195937002383188321 : Rat) / 4776358961658543273648481)
def q11EdgeS001G007082P06LogP2 : Rat := ((33560751334181149835031783140573350799041 : Rat) / 22813604930615877654028074020044140129857153607361)
def q11EdgeS001G007082P06LogP3 : Rat := ((6148193287169297462389648621603336539104433807285110529200161 : Rat) / 108965966358084676556427556406271046780790834396651206906526166661008068641)
def q11EdgeS001G007082P06LogP4 : Rat := ((1126324030114741828691426407197523626953872712114699495994228795076240953166519681 : Rat) / 520460569930221083868802712928898952207447055615165184798877032628284056105778172085749975353384321)
def q11EdgeS001G007082P06LogP5 : Rat := ((206337986065170589094450449549161475045917295922461655895322837757650980200941289733904454671975845601 : Rat) / 2485906507376124426174690351272545606091352059376367678314798680836674195429378887797409019829504503526476753145360650866401)
def q11EdgeS001G007082P06LogP6 : Rat := ((37800280696393611412569006898032448262617698393694205436689552720411904422348499499200192757007160970346649858230402425921 : Rat) / 11873581824351241509761999970178964956634336865568857201310383642670512706792103859835720256498325074984538736952651233468638849312787620504967586881)
theorem q11EdgeS001G007082P06LogH6_exact : hsum (q11EdgeS001G007082P06LogY ^ 2) 6 0 = q11EdgeS001G007082P06LogH6 := by
  have hBridge1 : q11EdgeS001G007082P06LogY = N3.frac (-13534989361) (2185488266191) := rfl
  have hInt2 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13534989361 : Int) * (-13534989361 : Int) * (4776358961658543273648481 : Int) = (183195937002383188321 : Int) * 2185488266191 * 2185488266191 := rfl
  have hBridge6 : (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) = N3.frac (183195937002383188321) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P06LogY ^ 2) = (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) := pow_two q11EdgeS001G007082P06LogY
  have hBridge8 : (q11EdgeS001G007082P06LogY ^ 2) = N3.frac (183195937002383188321) (4776358961658543273648481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G007082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G007082P06LogH5_exact : hsum (q11EdgeS001G007082P06LogY ^ 2) 5 1 = q11EdgeS001G007082P06LogH5 := by
  have hBridge1 : q11EdgeS001G007082P06LogY = N3.frac (-13534989361) (2185488266191) := rfl
  have hInt2 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13534989361 : Int) * (-13534989361 : Int) * (4776358961658543273648481 : Int) = (183195937002383188321 : Int) * 2185488266191 * 2185488266191 := rfl
  have hBridge6 : (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) = N3.frac (183195937002383188321) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P06LogY ^ 2) = (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) := pow_two q11EdgeS001G007082P06LogY
  have hBridge8 : (q11EdgeS001G007082P06LogY ^ 2) = N3.frac (183195937002383188321) (4776358961658543273648481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (183195937002383188321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4776358961658543273648481 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH6)) = q11EdgeS001G007082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P06LogY ^ 2) 5 0 q11EdgeS001G007082P06LogH6 q11EdgeS001G007082P06LogH5 q11EdgeS001G007082P06LogH6_exact hBridge32
theorem q11EdgeS001G007082P06LogH4_exact : hsum (q11EdgeS001G007082P06LogY ^ 2) 4 2 = q11EdgeS001G007082P06LogH4 := by
  have hBridge1 : q11EdgeS001G007082P06LogY = N3.frac (-13534989361) (2185488266191) := rfl
  have hInt2 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13534989361 : Int) * (-13534989361 : Int) * (4776358961658543273648481 : Int) = (183195937002383188321 : Int) * 2185488266191 * 2185488266191 := rfl
  have hBridge6 : (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) = N3.frac (183195937002383188321) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P06LogY ^ 2) = (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) := pow_two q11EdgeS001G007082P06LogY
  have hBridge8 : (q11EdgeS001G007082P06LogY ^ 2) = N3.frac (183195937002383188321) (4776358961658543273648481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P06LogH4 = N3.frac (52541597341676997458828180) (472859537204195784091199619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52539948578243976010133291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (183195937002383188321 : Int) * (1 : Int) * (52539948578243976010133291 : Int) = (183195937002383188321 : Int) * 4776358961658543273648481 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH5) = N3.frac (183195937002383188321) (52539948578243976010133291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52539948578243976010133291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472859537204195784091199619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52539948578243976010133291 + (183195937002383188321 : Int) * 9) * (472859537204195784091199619 : Int) = (52541597341676997458828180 : Int) * 9 * 52539948578243976010133291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH5)) = N3.frac (52541597341676997458828180) (472859537204195784091199619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472859537204195784091199619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472859537204195784091199619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52541597341676997458828180 : Int) * 472859537204195784091199619 = (52541597341676997458828180 : Int) * 472859537204195784091199619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH5)) = q11EdgeS001G007082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P06LogY ^ 2) 4 1 q11EdgeS001G007082P06LogH5 q11EdgeS001G007082P06LogH4 q11EdgeS001G007082P06LogH5_exact hBridge32
theorem q11EdgeS001G007082P06LogH3_exact : hsum (q11EdgeS001G007082P06LogY ^ 2) 3 3 = q11EdgeS001G007082P06LogH3 := by
  have hBridge1 : q11EdgeS001G007082P06LogY = N3.frac (-13534989361) (2185488266191) := rfl
  have hInt2 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13534989361 : Int) * (-13534989361 : Int) * (4776358961658543273648481 : Int) = (183195937002383188321 : Int) * 2185488266191 * 2185488266191 := rfl
  have hBridge6 : (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) = N3.frac (183195937002383188321) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P06LogY ^ 2) = (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) := pow_two q11EdgeS001G007082P06LogY
  have hBridge8 : (q11EdgeS001G007082P06LogY ^ 2) = N3.frac (183195937002383188321) (4776358961658543273648481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P06LogH3 = N3.frac (2258614265981068160851333104100737893057836658929199) (15809828216916803214241455295890589109991007449901173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P06LogH4 = N3.frac (52541597341676997458828180) (472859537204195784091199619) := rfl
  have hInt19 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472859537204195784091199619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2258546888130971887748779327984369872855858207128739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (183195937002383188321 : Int) * (52541597341676997458828180 : Int) * (2258546888130971887748779327984369872855858207128739 : Int) = (9625407156610443221968016624002885996921685780 : Int) * 4776358961658543273648481 * 472859537204195784091199619 := rfl
  have hBridge23 : ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH4) = N3.frac (9625407156610443221968016624002885996921685780) (2258546888130971887748779327984369872855858207128739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2258546888130971887748779327984369872855858207128739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15809828216916803214241455295890589109991007449901173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2258546888130971887748779327984369872855858207128739 + (9625407156610443221968016624002885996921685780 : Int) * 7) * (15809828216916803214241455295890589109991007449901173 : Int) = (2258614265981068160851333104100737893057836658929199 : Int) * 7 * 2258546888130971887748779327984369872855858207128739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH4)) = N3.frac (2258614265981068160851333104100737893057836658929199) (15809828216916803214241455295890589109991007449901173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15809828216916803214241455295890589109991007449901173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15809828216916803214241455295890589109991007449901173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2258614265981068160851333104100737893057836658929199 : Int) * 15809828216916803214241455295890589109991007449901173 = (2258614265981068160851333104100737893057836658929199 : Int) * 15809828216916803214241455295890589109991007449901173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH4)) = q11EdgeS001G007082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P06LogY ^ 2) 3 2 q11EdgeS001G007082P06LogH4 q11EdgeS001G007082P06LogH3 q11EdgeS001G007082P06LogH4_exact hBridge32
theorem q11EdgeS001G007082P06LogH2_exact : hsum (q11EdgeS001G007082P06LogY ^ 2) 2 4 = q11EdgeS001G007082P06LogH2 := by
  have hBridge1 : q11EdgeS001G007082P06LogY = N3.frac (-13534989361) (2185488266191) := rfl
  have hInt2 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13534989361 : Int) * (-13534989361 : Int) * (4776358961658543273648481 : Int) = (183195937002383188321 : Int) * 2185488266191 * 2185488266191 := rfl
  have hBridge6 : (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) = N3.frac (183195937002383188321) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P06LogY ^ 2) = (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) := pow_two q11EdgeS001G007082P06LogY
  have hBridge8 : (q11EdgeS001G007082P06LogY ^ 2) = N3.frac (183195937002383188321) (4776358961658543273648481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P06LogH2 = N3.frac (75515483530936597612149938373320599914423953785567684894276471239715704992608) (377567073430763404268021482947729177095440241184396431931113167480392957841065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P06LogH3 = N3.frac (2258614265981068160851333104100737893057836658929199) (15809828216916803214241455295890589109991007449901173) := rfl
  have hInt19 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15809828216916803214241455295890589109991007449901173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75513414686152680853604296589545835419088048236879286386222633496078591568213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (183195937002383188321 : Int) * (2258614265981068160851333104100737893057836658929199 : Int) * (75513414686152680853604296589545835419088048236879286386222633496078591568213 : Int) = (413768956783351709128356754952899067181109737679701610767548727422684879 : Int) * 4776358961658543273648481 * 15809828216916803214241455295890589109991007449901173 := rfl
  have hBridge23 : ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH3) = N3.frac (413768956783351709128356754952899067181109737679701610767548727422684879) (75513414686152680853604296589545835419088048236879286386222633496078591568213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75513414686152680853604296589545835419088048236879286386222633496078591568213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (377567073430763404268021482947729177095440241184396431931113167480392957841065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75513414686152680853604296589545835419088048236879286386222633496078591568213 + (413768956783351709128356754952899067181109737679701610767548727422684879 : Int) * 5) * (377567073430763404268021482947729177095440241184396431931113167480392957841065 : Int) = (75515483530936597612149938373320599914423953785567684894276471239715704992608 : Int) * 5 * 75513414686152680853604296589545835419088048236879286386222633496078591568213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH3)) = N3.frac (75515483530936597612149938373320599914423953785567684894276471239715704992608) (377567073430763404268021482947729177095440241184396431931113167480392957841065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (377567073430763404268021482947729177095440241184396431931113167480392957841065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (377567073430763404268021482947729177095440241184396431931113167480392957841065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75515483530936597612149938373320599914423953785567684894276471239715704992608 : Int) * 377567073430763404268021482947729177095440241184396431931113167480392957841065 = (75515483530936597612149938373320599914423953785567684894276471239715704992608 : Int) * 377567073430763404268021482947729177095440241184396431931113167480392957841065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH3)) = q11EdgeS001G007082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P06LogY ^ 2) 2 3 q11EdgeS001G007082P06LogH3 q11EdgeS001G007082P06LogH2 q11EdgeS001G007082P06LogH3_exact hBridge32
theorem q11EdgeS001G007082P06LogH1_exact : hsum (q11EdgeS001G007082P06LogY ^ 2) 1 5 = q11EdgeS001G007082P06LogH1 := by
  have hBridge1 : q11EdgeS001G007082P06LogY = N3.frac (-13534989361) (2185488266191) := rfl
  have hInt2 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13534989361 : Int) * (-13534989361 : Int) * (4776358961658543273648481 : Int) = (183195937002383188321 : Int) * 2185488266191 * 2185488266191 := rfl
  have hBridge6 : (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) = N3.frac (183195937002383188321) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P06LogY ^ 2) = (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) := pow_two q11EdgeS001G007082P06LogY
  have hBridge8 : (q11EdgeS001G007082P06LogY ^ 2) = N3.frac (183195937002383188321) (4776358961658543273648481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P06LogH1 = N3.frac (601145792399168989834572688799364703274924906418936484980580204818398893120169528742534416197935821923) (1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P06LogH2 = N3.frac (75515483530936597612149938373320599914423953785567684894276471239715704992608) (377567073430763404268021482947729177095440241184396431931113167480392957841065) := rfl
  have hInt19 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (377567073430763404268021482947729177095440241184396431931113167480392957841065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (183195937002383188321 : Int) * (75515483530936597612149938373320599914423953785567684894276471239715704992608 : Int) * (1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265 : Int) = (13834129763637966105555366486413475323557183420696537877232132730808317995739983493194664776931168 : Int) * 4776358961658543273648481 * 377567073430763404268021482947729177095440241184396431931113167480392957841065 := rfl
  have hBridge23 : ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH2) = N3.frac (13834129763637966105555366486413475323557183420696537877232132730808317995739983493194664776931168) (1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265 + (13834129763637966105555366486413475323557183420696537877232132730808317995739983493194664776931168 : Int) * 3) * (1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265 : Int) = (601145792399168989834572688799364703274924906418936484980580204818398893120169528742534416197935821923 : Int) * 3 * 1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH2)) = N3.frac (601145792399168989834572688799364703274924906418936484980580204818398893120169528742534416197935821923) (1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (601145792399168989834572688799364703274924906418936484980580204818398893120169528742534416197935821923 : Int) * 1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265 = (601145792399168989834572688799364703274924906418936484980580204818398893120169528742534416197935821923 : Int) * 1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH2)) = q11EdgeS001G007082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P06LogY ^ 2) 1 4 q11EdgeS001G007082P06LogH2 q11EdgeS001G007082P06LogH1 q11EdgeS001G007082P06LogH2_exact hBridge32
theorem q11EdgeS001G007082P06LogH0_exact : hsum (q11EdgeS001G007082P06LogY ^ 2) 0 6 = q11EdgeS001G007082P06LogH0 := by
  have hBridge1 : q11EdgeS001G007082P06LogY = N3.frac (-13534989361) (2185488266191) := rfl
  have hInt2 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13534989361 : Int) * (-13534989361 : Int) * (4776358961658543273648481 : Int) = (183195937002383188321 : Int) * 2185488266191 * 2185488266191 := rfl
  have hBridge6 : (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) = N3.frac (183195937002383188321) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P06LogY ^ 2) = (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) := pow_two q11EdgeS001G007082P06LogY
  have hBridge8 : (q11EdgeS001G007082P06LogY ^ 2) = N3.frac (183195937002383188321) (4776358961658543273648481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P06LogH0 = N3.frac (8613776175524984742580047819168196413249710034789423124176176062543865692173518685524607094048633672831441622249400769681440748) (8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P06LogH1 = N3.frac (601145792399168989834572688799364703274924906418936484980580204818398893120169528742534416197935821923) (1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265) := rfl
  have hInt19 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (183195937002383188321 : Int) * (601145792399168989834572688799364703274924906418936484980580204818398893120169528742534416197935821923 : Int) * (8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465 : Int) = (110127466713605884745752008825888143175149050309118815398633444789605010720839306584840339400568112199672600726114429361283 : Int) * 4776358961658543273648481 * 1803395874808216055605401400298634869398804047706547365328108918057004254406521366277123664599476672265 := rfl
  have hBridge23 : ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH1) = N3.frac (110127466713605884745752008825888143175149050309118815398633444789605010720839306584840339400568112199672600726114429361283) (8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465 + (110127466713605884745752008825888143175149050309118815398633444789605010720839306584840339400568112199672600726114429361283 : Int) * 1) * (8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465 : Int) = (8613776175524984742580047819168196413249710034789423124176176062543865692173518685524607094048633672831441622249400769681440748 : Int) * 1 * 8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH1)) = N3.frac (8613776175524984742580047819168196413249710034789423124176176062543865692173518685524607094048633672831441622249400769681440748) (8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8613776175524984742580047819168196413249710034789423124176176062543865692173518685524607094048633672831441622249400769681440748 : Int) * 8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465 = (8613776175524984742580047819168196413249710034789423124176176062543865692173518685524607094048633672831441622249400769681440748 : Int) * 8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P06LogY ^ 2) * q11EdgeS001G007082P06LogH1)) = q11EdgeS001G007082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P06LogY ^ 2) 0 5 q11EdgeS001G007082P06LogH1 q11EdgeS001G007082P06LogH0 q11EdgeS001G007082P06LogH1_exact hBridge32
theorem q11EdgeS001G007082P06LogP0_exact : (q11EdgeS001G007082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P06LogP0 := by
  have hBridge1 : q11EdgeS001G007082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G007082P06LogP1_exact : (q11EdgeS001G007082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P06LogP1 := by
  have hBridge1 : q11EdgeS001G007082P06LogP1 = N3.frac (183195937002383188321) (4776358961658543273648481) := rfl
  have hBridge2 : q11EdgeS001G007082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P06LogY = N3.frac (-13534989361) (2185488266191) := rfl
  have hInt4 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13534989361 : Int) * (-13534989361 : Int) * (4776358961658543273648481 : Int) = (183195937002383188321 : Int) * 2185488266191 * 2185488266191 := rfl
  have hBridge8 : (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) = N3.frac (183195937002383188321) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P06LogY ^ 2) = (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) := pow_two q11EdgeS001G007082P06LogY
  have hBridge10 : (q11EdgeS001G007082P06LogY ^ 2) = N3.frac (183195937002383188321) (4776358961658543273648481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (183195937002383188321 : Int) * (4776358961658543273648481 : Int) = (183195937002383188321 : Int) * 1 * 4776358961658543273648481 := rfl
  have hBridge15 : (q11EdgeS001G007082P06LogP0 * (q11EdgeS001G007082P06LogY ^ 2)) = N3.frac (183195937002383188321) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183195937002383188321 : Int) * 4776358961658543273648481 = (183195937002383188321 : Int) * 4776358961658543273648481 := rfl
  have hBridge19 : (q11EdgeS001G007082P06LogP0 * (q11EdgeS001G007082P06LogY ^ 2)) = q11EdgeS001G007082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P06LogY ^ 2) 0 q11EdgeS001G007082P06LogP0 q11EdgeS001G007082P06LogP1 q11EdgeS001G007082P06LogP0_exact hBridge19
theorem q11EdgeS001G007082P06LogP2_exact : (q11EdgeS001G007082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P06LogP2 := by
  have hBridge1 : q11EdgeS001G007082P06LogP2 = N3.frac (33560751334181149835031783140573350799041) (22813604930615877654028074020044140129857153607361) := rfl
  have hBridge2 : q11EdgeS001G007082P06LogP1 = N3.frac (183195937002383188321) (4776358961658543273648481) := rfl
  have hBridge3 : q11EdgeS001G007082P06LogY = N3.frac (-13534989361) (2185488266191) := rfl
  have hInt4 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13534989361 : Int) * (-13534989361 : Int) * (4776358961658543273648481 : Int) = (183195937002383188321 : Int) * 2185488266191 * 2185488266191 := rfl
  have hBridge8 : (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) = N3.frac (183195937002383188321) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P06LogY ^ 2) = (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) := pow_two q11EdgeS001G007082P06LogY
  have hBridge10 : (q11EdgeS001G007082P06LogY ^ 2) = N3.frac (183195937002383188321) (4776358961658543273648481) := hBridge9.trans hBridge8
  have hInt11 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22813604930615877654028074020044140129857153607361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (183195937002383188321 : Int) * (183195937002383188321 : Int) * (22813604930615877654028074020044140129857153607361 : Int) = (33560751334181149835031783140573350799041 : Int) * 4776358961658543273648481 * 4776358961658543273648481 := rfl
  have hBridge15 : (q11EdgeS001G007082P06LogP1 * (q11EdgeS001G007082P06LogY ^ 2)) = N3.frac (33560751334181149835031783140573350799041) (22813604930615877654028074020044140129857153607361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22813604930615877654028074020044140129857153607361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22813604930615877654028074020044140129857153607361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33560751334181149835031783140573350799041 : Int) * 22813604930615877654028074020044140129857153607361 = (33560751334181149835031783140573350799041 : Int) * 22813604930615877654028074020044140129857153607361 := rfl
  have hBridge19 : (q11EdgeS001G007082P06LogP1 * (q11EdgeS001G007082P06LogY ^ 2)) = q11EdgeS001G007082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P06LogY ^ 2) 1 q11EdgeS001G007082P06LogP1 q11EdgeS001G007082P06LogP2 q11EdgeS001G007082P06LogP1_exact hBridge19
theorem q11EdgeS001G007082P06LogP3_exact : (q11EdgeS001G007082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P06LogP3 := by
  have hBridge1 : q11EdgeS001G007082P06LogP3 = N3.frac (6148193287169297462389648621603336539104433807285110529200161) (108965966358084676556427556406271046780790834396651206906526166661008068641) := rfl
  have hBridge2 : q11EdgeS001G007082P06LogP2 = N3.frac (33560751334181149835031783140573350799041) (22813604930615877654028074020044140129857153607361) := rfl
  have hBridge3 : q11EdgeS001G007082P06LogY = N3.frac (-13534989361) (2185488266191) := rfl
  have hInt4 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13534989361 : Int) * (-13534989361 : Int) * (4776358961658543273648481 : Int) = (183195937002383188321 : Int) * 2185488266191 * 2185488266191 := rfl
  have hBridge8 : (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) = N3.frac (183195937002383188321) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P06LogY ^ 2) = (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) := pow_two q11EdgeS001G007082P06LogY
  have hBridge10 : (q11EdgeS001G007082P06LogY ^ 2) = N3.frac (183195937002383188321) (4776358961658543273648481) := hBridge9.trans hBridge8
  have hInt11 : (22813604930615877654028074020044140129857153607361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108965966358084676556427556406271046780790834396651206906526166661008068641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33560751334181149835031783140573350799041 : Int) * (183195937002383188321 : Int) * (108965966358084676556427556406271046780790834396651206906526166661008068641 : Int) = (6148193287169297462389648621603336539104433807285110529200161 : Int) * 22813604930615877654028074020044140129857153607361 * 4776358961658543273648481 := rfl
  have hBridge15 : (q11EdgeS001G007082P06LogP2 * (q11EdgeS001G007082P06LogY ^ 2)) = N3.frac (6148193287169297462389648621603336539104433807285110529200161) (108965966358084676556427556406271046780790834396651206906526166661008068641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108965966358084676556427556406271046780790834396651206906526166661008068641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108965966358084676556427556406271046780790834396651206906526166661008068641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6148193287169297462389648621603336539104433807285110529200161 : Int) * 108965966358084676556427556406271046780790834396651206906526166661008068641 = (6148193287169297462389648621603336539104433807285110529200161 : Int) * 108965966358084676556427556406271046780790834396651206906526166661008068641 := rfl
  have hBridge19 : (q11EdgeS001G007082P06LogP2 * (q11EdgeS001G007082P06LogY ^ 2)) = q11EdgeS001G007082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P06LogY ^ 2) 2 q11EdgeS001G007082P06LogP2 q11EdgeS001G007082P06LogP3 q11EdgeS001G007082P06LogP2_exact hBridge19
theorem q11EdgeS001G007082P06LogP4_exact : (q11EdgeS001G007082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P06LogP4 := by
  have hBridge1 : q11EdgeS001G007082P06LogP4 = N3.frac (1126324030114741828691426407197523626953872712114699495994228795076240953166519681) (520460569930221083868802712928898952207447055615165184798877032628284056105778172085749975353384321) := rfl
  have hBridge2 : q11EdgeS001G007082P06LogP3 = N3.frac (6148193287169297462389648621603336539104433807285110529200161) (108965966358084676556427556406271046780790834396651206906526166661008068641) := rfl
  have hBridge3 : q11EdgeS001G007082P06LogY = N3.frac (-13534989361) (2185488266191) := rfl
  have hInt4 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13534989361 : Int) * (-13534989361 : Int) * (4776358961658543273648481 : Int) = (183195937002383188321 : Int) * 2185488266191 * 2185488266191 := rfl
  have hBridge8 : (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) = N3.frac (183195937002383188321) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P06LogY ^ 2) = (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) := pow_two q11EdgeS001G007082P06LogY
  have hBridge10 : (q11EdgeS001G007082P06LogY ^ 2) = N3.frac (183195937002383188321) (4776358961658543273648481) := hBridge9.trans hBridge8
  have hInt11 : (108965966358084676556427556406271046780790834396651206906526166661008068641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (520460569930221083868802712928898952207447055615165184798877032628284056105778172085749975353384321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6148193287169297462389648621603336539104433807285110529200161 : Int) * (183195937002383188321 : Int) * (520460569930221083868802712928898952207447055615165184798877032628284056105778172085749975353384321 : Int) = (1126324030114741828691426407197523626953872712114699495994228795076240953166519681 : Int) * 108965966358084676556427556406271046780790834396651206906526166661008068641 * 4776358961658543273648481 := rfl
  have hBridge15 : (q11EdgeS001G007082P06LogP3 * (q11EdgeS001G007082P06LogY ^ 2)) = N3.frac (1126324030114741828691426407197523626953872712114699495994228795076240953166519681) (520460569930221083868802712928898952207447055615165184798877032628284056105778172085749975353384321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (520460569930221083868802712928898952207447055615165184798877032628284056105778172085749975353384321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (520460569930221083868802712928898952207447055615165184798877032628284056105778172085749975353384321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1126324030114741828691426407197523626953872712114699495994228795076240953166519681 : Int) * 520460569930221083868802712928898952207447055615165184798877032628284056105778172085749975353384321 = (1126324030114741828691426407197523626953872712114699495994228795076240953166519681 : Int) * 520460569930221083868802712928898952207447055615165184798877032628284056105778172085749975353384321 := rfl
  have hBridge19 : (q11EdgeS001G007082P06LogP3 * (q11EdgeS001G007082P06LogY ^ 2)) = q11EdgeS001G007082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P06LogY ^ 2) 3 q11EdgeS001G007082P06LogP3 q11EdgeS001G007082P06LogP4 q11EdgeS001G007082P06LogP3_exact hBridge19
theorem q11EdgeS001G007082P06LogP5_exact : (q11EdgeS001G007082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P06LogP5 := by
  have hBridge1 : q11EdgeS001G007082P06LogP5 = N3.frac (206337986065170589094450449549161475045917295922461655895322837757650980200941289733904454671975845601) (2485906507376124426174690351272545606091352059376367678314798680836674195429378887797409019829504503526476753145360650866401) := rfl
  have hBridge2 : q11EdgeS001G007082P06LogP4 = N3.frac (1126324030114741828691426407197523626953872712114699495994228795076240953166519681) (520460569930221083868802712928898952207447055615165184798877032628284056105778172085749975353384321) := rfl
  have hBridge3 : q11EdgeS001G007082P06LogY = N3.frac (-13534989361) (2185488266191) := rfl
  have hInt4 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13534989361 : Int) * (-13534989361 : Int) * (4776358961658543273648481 : Int) = (183195937002383188321 : Int) * 2185488266191 * 2185488266191 := rfl
  have hBridge8 : (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) = N3.frac (183195937002383188321) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P06LogY ^ 2) = (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) := pow_two q11EdgeS001G007082P06LogY
  have hBridge10 : (q11EdgeS001G007082P06LogY ^ 2) = N3.frac (183195937002383188321) (4776358961658543273648481) := hBridge9.trans hBridge8
  have hInt11 : (520460569930221083868802712928898952207447055615165184798877032628284056105778172085749975353384321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2485906507376124426174690351272545606091352059376367678314798680836674195429378887797409019829504503526476753145360650866401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1126324030114741828691426407197523626953872712114699495994228795076240953166519681 : Int) * (183195937002383188321 : Int) * (2485906507376124426174690351272545606091352059376367678314798680836674195429378887797409019829504503526476753145360650866401 : Int) = (206337986065170589094450449549161475045917295922461655895322837757650980200941289733904454671975845601 : Int) * 520460569930221083868802712928898952207447055615165184798877032628284056105778172085749975353384321 * 4776358961658543273648481 := rfl
  have hBridge15 : (q11EdgeS001G007082P06LogP4 * (q11EdgeS001G007082P06LogY ^ 2)) = N3.frac (206337986065170589094450449549161475045917295922461655895322837757650980200941289733904454671975845601) (2485906507376124426174690351272545606091352059376367678314798680836674195429378887797409019829504503526476753145360650866401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2485906507376124426174690351272545606091352059376367678314798680836674195429378887797409019829504503526476753145360650866401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2485906507376124426174690351272545606091352059376367678314798680836674195429378887797409019829504503526476753145360650866401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (206337986065170589094450449549161475045917295922461655895322837757650980200941289733904454671975845601 : Int) * 2485906507376124426174690351272545606091352059376367678314798680836674195429378887797409019829504503526476753145360650866401 = (206337986065170589094450449549161475045917295922461655895322837757650980200941289733904454671975845601 : Int) * 2485906507376124426174690351272545606091352059376367678314798680836674195429378887797409019829504503526476753145360650866401 := rfl
  have hBridge19 : (q11EdgeS001G007082P06LogP4 * (q11EdgeS001G007082P06LogY ^ 2)) = q11EdgeS001G007082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P06LogY ^ 2) 4 q11EdgeS001G007082P06LogP4 q11EdgeS001G007082P06LogP5 q11EdgeS001G007082P06LogP4_exact hBridge19
theorem q11EdgeS001G007082P06LogP6_exact : (q11EdgeS001G007082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P06LogP6 := by
  have hBridge1 : q11EdgeS001G007082P06LogP6 = N3.frac (37800280696393611412569006898032448262617698393694205436689552720411904422348499499200192757007160970346649858230402425921) (11873581824351241509761999970178964956634336865568857201310383642670512706792103859835720256498325074984538736952651233468638849312787620504967586881) := rfl
  have hBridge2 : q11EdgeS001G007082P06LogP5 = N3.frac (206337986065170589094450449549161475045917295922461655895322837757650980200941289733904454671975845601) (2485906507376124426174690351272545606091352059376367678314798680836674195429378887797409019829504503526476753145360650866401) := rfl
  have hBridge3 : q11EdgeS001G007082P06LogY = N3.frac (-13534989361) (2185488266191) := rfl
  have hInt4 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13534989361 : Int) * (-13534989361 : Int) * (4776358961658543273648481 : Int) = (183195937002383188321 : Int) * 2185488266191 * 2185488266191 := rfl
  have hBridge8 : (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) = N3.frac (183195937002383188321) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P06LogY ^ 2) = (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) := pow_two q11EdgeS001G007082P06LogY
  have hBridge10 : (q11EdgeS001G007082P06LogY ^ 2) = N3.frac (183195937002383188321) (4776358961658543273648481) := hBridge9.trans hBridge8
  have hInt11 : (2485906507376124426174690351272545606091352059376367678314798680836674195429378887797409019829504503526476753145360650866401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11873581824351241509761999970178964956634336865568857201310383642670512706792103859835720256498325074984538736952651233468638849312787620504967586881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (206337986065170589094450449549161475045917295922461655895322837757650980200941289733904454671975845601 : Int) * (183195937002383188321 : Int) * (11873581824351241509761999970178964956634336865568857201310383642670512706792103859835720256498325074984538736952651233468638849312787620504967586881 : Int) = (37800280696393611412569006898032448262617698393694205436689552720411904422348499499200192757007160970346649858230402425921 : Int) * 2485906507376124426174690351272545606091352059376367678314798680836674195429378887797409019829504503526476753145360650866401 * 4776358961658543273648481 := rfl
  have hBridge15 : (q11EdgeS001G007082P06LogP5 * (q11EdgeS001G007082P06LogY ^ 2)) = N3.frac (37800280696393611412569006898032448262617698393694205436689552720411904422348499499200192757007160970346649858230402425921) (11873581824351241509761999970178964956634336865568857201310383642670512706792103859835720256498325074984538736952651233468638849312787620504967586881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11873581824351241509761999970178964956634336865568857201310383642670512706792103859835720256498325074984538736952651233468638849312787620504967586881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11873581824351241509761999970178964956634336865568857201310383642670512706792103859835720256498325074984538736952651233468638849312787620504967586881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37800280696393611412569006898032448262617698393694205436689552720411904422348499499200192757007160970346649858230402425921 : Int) * 11873581824351241509761999970178964956634336865568857201310383642670512706792103859835720256498325074984538736952651233468638849312787620504967586881 = (37800280696393611412569006898032448262617698393694205436689552720411904422348499499200192757007160970346649858230402425921 : Int) * 11873581824351241509761999970178964956634336865568857201310383642670512706792103859835720256498325074984538736952651233468638849312787620504967586881 := rfl
  have hBridge19 : (q11EdgeS001G007082P06LogP5 * (q11EdgeS001G007082P06LogY ^ 2)) = q11EdgeS001G007082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P06LogY ^ 2) 5 q11EdgeS001G007082P06LogP5 q11EdgeS001G007082P06LogP6 q11EdgeS001G007082P06LogP5_exact hBridge19
def q11EdgeS001G007082P06LogPositive : QI := ⟨((374252198751 : Rat) / 549755813888), ((11695381211 : Rat) / 17179869184)⟩
theorem q11EdgeS001G007082P06LogPositive_exact : logPos q11EdgeS001G007082P06LogArgument q11EdgeS001G007082P06LogK = q11EdgeS001G007082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G007082P06LogArgument q11EdgeS001G007082P06LogK q11EdgeS001G007082P06LogDown q11EdgeS001G007082P06LogUp q11EdgeS001G007082P06LogY q11EdgeS001G007082P06LogH0 q11EdgeS001G007082P06LogP6 q11EdgeS001G007082P06LogPositive
    q11EdgeS001G007082P06LogDown_exact q11EdgeS001G007082P06LogUp_exact q11EdgeS001G007082P06LogY_exact q11EdgeS001G007082P06LogH0_exact q11EdgeS001G007082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P06LogDown = N3.frac (1085976638415) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082P06LogUp = N3.frac (67873539901) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G007082P06LogY = N3.frac (-13534989361) (2185488266191) := rfl
  have hBridge7 : q11EdgeS001G007082P06LogH0 = N3.frac (8613776175524984742580047819168196413249710034789423124176176062543865692173518685524607094048633672831441622249400769681440748) (8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465) := rfl
  have hBridge8 : q11EdgeS001G007082P06LogP6 = N3.frac (37800280696393611412569006898032448262617698393694205436689552720411904422348499499200192757007160970346649858230402425921) (11873581824351241509761999970178964956634336865568857201310383642670512706792103859835720256498325074984538736952651233468638849312787620504967586881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1085976638415 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085976638414 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G007082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2185488266191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185488266190 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13534989361 : Int) * 1 < (0 : Int) * 2185488266191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13534989360 rfl
  have hBridge16 : q11EdgeS001G007082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G007082P06LogY) = N3.frac (13534989361) (2185488266191) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13534989361) (2185488266191))
  have hInt18 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18825066076919153868673194472211150929394030162997832559128410942957586228893411457287654501836046176681116028373516493887911802010204867815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13534989361 : Int) * (8613776175524984742580047819168196413249710034789423124176176062543865692173518685524607094048633672831441622249400769681440748 : Int) * (18825066076919153868673194472211150929394030162997832559128410942957586228893411457287654501836046176681116028373516493887911802010204867815 : Int) = (-116587368893765937080508270923312790322893184757209781861051924896194092739381476374510261721653383178359917103438220306263511883331882028 : Int) * 2185488266191 * 8613666048058271136695302067159370525106534885739114005360777429099076087162797846218022253709233104719241949648674655252079465 := rfl
  have hBridge22 : (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogH0) = N3.frac (-116587368893765937080508270923312790322893184757209781861051924896194092739381476374510261721653383178359917103438220306263511883331882028) (18825066076919153868673194472211150929394030162997832559128410942957586228893411457287654501836046176681116028373516493887911802010204867815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18825066076919153868673194472211150929394030162997832559128410942957586228893411457287654501836046176681116028373516493887911802010204867815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18825066076919153868673194472211150929394030162997832559128410942957586228893411457287654501836046176681116028373516493887911802010204867815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-116587368893765937080508270923312790322893184757209781861051924896194092739381476374510261721653383178359917103438220306263511883331882028 : Int) * (18825066076919153868673194472211150929394030162997832559128410942957586228893411457287654501836046176681116028373516493887911802010204867815 : Int) = (-233174737787531874161016541846625580645786369514419563722103849792388185478762952749020523443306766356719834206876440612527023766663764056 : Int) * 1 * 18825066076919153868673194472211150929394030162997832559128410942957586228893411457287654501836046176681116028373516493887911802010204867815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogH0)) = N3.frac (-233174737787531874161016541846625580645786369514419563722103849792388185478762952749020523443306766356719834206876440612527023766663764056) (18825066076919153868673194472211150929394030162997832559128410942957586228893411457287654501836046176681116028373516493887911802010204867815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11873581824351241509761999970178964956634336865568857201310383642670512706792103859835720256498325074984538736952651233468638849312787620504967586881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25949573754778365510568062515883019827053724379109115169817095000465025700648109414121567145464222269023459630354526767094093069757349528582410091355209847440271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13534989361 : Int) * (37800280696393611412569006898032448262617698393694205436689552720411904422348499499200192757007160970346649858230402425921 : Int) * (25949573754778365510568062515883019827053724379109115169817095000465025700648109414121567145464222269023459630354526767094093069757349528582410091355209847440271 : Int) = (511626397068501201537489690043204799067313481768957860072941455130623733894235791355988436975241181934456342313140655121589325626481 : Int) * 2185488266191 * 11873581824351241509761999970178964956634336865568857201310383642670512706792103859835720256498325074984538736952651233468638849312787620504967586881 := rfl
  have hBridge32 : ((-q11EdgeS001G007082P06LogY) * q11EdgeS001G007082P06LogP6) = N3.frac (511626397068501201537489690043204799067313481768957860072941455130623733894235791355988436975241181934456342313140655121589325626481) (25949573754778365510568062515883019827053724379109115169817095000465025700648109414121567145464222269023459630354526767094093069757349528582410091355209847440271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2185488266191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13534989361 : Int) * (-13534989361 : Int) * (4776358961658543273648481 : Int) = (183195937002383188321 : Int) * 2185488266191 * 2185488266191 := rfl
  have hBridge37 : (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) = N3.frac (183195937002383188321) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G007082P06LogY ^ 2) = (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogY) := pow_two q11EdgeS001G007082P06LogY
  have hBridge39 : (q11EdgeS001G007082P06LogY ^ 2) = N3.frac (183195937002383188321) (4776358961658543273648481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4776358961658543273648481 - (183195937002383188321 : Int) * 1) * (4776358961658543273648481 : Int) = (4776175765721540890460160 : Int) * 1 * 4776358961658543273648481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G007082P06LogY ^ 2)) = N3.frac (4776175765721540890460160) (4776358961658543273648481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25949573754778365510568062515883019827053724379109115169817095000465025700648109414121567145464222269023459630354526767094093069757349528582410091355209847440271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4776358961658543273648481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25948578465999406496962338034548739605933611624254322225859539382771831069499088066328856208507242477326992495191661344849261088099434217614557000777368925634560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4776175765721540890460160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (511626397068501201537489690043204799067313481768957860072941455130623733894235791355988436975241181934456342313140655121589325626481 : Int) * 4776358961658543273648481 * (25948578465999406496962338034548739605933611624254322225859539382771831069499088066328856208507242477326992495191661344849261088099434217614557000777368925634560 : Int) = (511626397068501201537489690043204799067313481768957860072941455130623733894235791355988436975241181934456342313140655121589325626481 : Int) * 25949573754778365510568062515883019827053724379109115169817095000465025700648109414121567145464222269023459630354526767094093069757349528582410091355209847440271 * (4776175765721540890460160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G007082P06LogY) * q11EdgeS001G007082P06LogP6) / ((1 : Rat) - (q11EdgeS001G007082P06LogY ^ 2))) = N3.frac (511626397068501201537489690043204799067313481768957860072941455130623733894235791355988436975241181934456342313140655121589325626481) (25948578465999406496962338034548739605933611624254322225859539382771831069499088066328856208507242477326992495191661344849261088099434217614557000777368925634560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25948578465999406496962338034548739605933611624254322225859539382771831069499088066328856208507242477326992495191661344849261088099434217614557000777368925634560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12974289232999703248481169017274369802966805812127161112929769691385915534749544033164428104253621238663496247595830672424630544049717108807278500388684462817280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (511626397068501201537489690043204799067313481768957860072941455130623733894235791355988436975241181934456342313140655121589325626481 : Int) * (12974289232999703248481169017274369802966805812127161112929769691385915534749544033164428104253621238663496247595830672424630544049717108807278500388684462817280 : Int) = (511626397068501201537489690043204799067313481768957860072941455130623733894235791355988436975241181934456342313140655121589325626481 : Int) * 1 * 25948578465999406496962338034548739605933611624254322225859539382771831069499088066328856208507242477326992495191661344849261088099434217614557000777368925634560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G007082P06LogY) * q11EdgeS001G007082P06LogP6) / ((1 : Rat) - (q11EdgeS001G007082P06LogY ^ 2)))) = N3.frac (511626397068501201537489690043204799067313481768957860072941455130623733894235791355988436975241181934456342313140655121589325626481) (12974289232999703248481169017274369802966805812127161112929769691385915534749544033164428104253621238663496247595830672424630544049717108807278500388684462817280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G007082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G007082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G007082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G007082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((67873539901 : Int) * 1099511627776 - (1085976638415 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G007082P06LogUp - q11EdgeS001G007082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085976638415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1085976638415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1085976638415 : Int) = (1 : Int) * 1099511627776 * (1085976638415 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G007082P06LogUp - q11EdgeS001G007082P06LogDown) / q11EdgeS001G007082P06LogDown) = N3.frac (1) (1085976638415) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18825066076919153868673194472211150929394030162997832559128410942957586228893411457287654501836046176681116028373516493887911802010204867815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12974289232999703248481169017274369802966805812127161112929769691385915534749544033164428104253621238663496247595830672424630544049717108807278500388684462817280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (999020270940977150133050014330126474828444047533791405695592266236715496175714890553660964027528835377089211064878961776696551891828217378160444529928703636930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-233174737787531874161016541846625580645786369514419563722103849792388185478762952749020523443306766356719834206876440612527023766663764056 : Int) * 12974289232999703248481169017274369802966805812127161112929769691385915534749544033164428104253621238663496247595830672424630544049717108807278500388684462817280 - (511626397068501201537489690043204799067313481768957860072941455130623733894235791355988436975241181934456342313140655121589325626481 : Int) * 18825066076919153868673194472211150929394030162997832559128410942957586228893411457287654501836046176681116028373516493887911802010204867815) * (999020270940977150133050014330126474828444047533791405695592266236715496175714890553660964027528835377089211064878961776696551891828217378160444529928703636930560 : Int) = (-12374261464436495160765633168926121367964900788321997658778478615170011027876221127794369778535804225234170710426920538915833190177023264532446697075536378883581 : Int) * 18825066076919153868673194472211150929394030162997832559128410942957586228893411457287654501836046176681116028373516493887911802010204867815 * 12974289232999703248481169017274369802966805812127161112929769691385915534749544033164428104253621238663496247595830672424630544049717108807278500388684462817280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P06LogY) * q11EdgeS001G007082P06LogP6) / ((1 : Rat) - (q11EdgeS001G007082P06LogY ^ 2))))) = N3.frac (-12374261464436495160765633168926121367964900788321997658778478615170011027876221127794369778535804225234170710426920538915833190177023264532446697075536378883581) (999020270940977150133050014330126474828444047533791405695592266236715496175714890553660964027528835377089211064878961776696551891828217378160444529928703636930560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G007082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (999020270940977150133050014330126474828444047533791405695592266236715496175714890553660964027528835377089211064878961776696551891828217378160444529928703636930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (95273997396562304509453774865162513239712147477511540002402521728202390306064118438116165545227893388470574480522056749028830708678075540367168858521337856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12374261464436495160765633168926121367964900788321997658778478615170011027876221127794369778535804225234170710426920538915833190177023264532446697075536378883581 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 999020270940977150133050014330126474828444047533791405695592266236715496175714890553660964027528835377089211064878961776696551891828217378160444529928703636930560) * (95273997396562304509453774865162513239712147477511540002402521728202390306064118438116165545227893388470574480522056749028830708678075540367168858521337856000000000000000000000 : Int) = (64858801141789863359860919298032587689850905178076556596406738622853501819573520700015422888323901112517222669480572034880184343631118532634087267877250362271478042102010311827 : Int) * 999020270940977150133050014330126474828444047533791405695592266236715496175714890553660964027528835377089211064878961776696551891828217378160444529928703636930560 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P06LogY) * q11EdgeS001G007082P06LogP6) / ((1 : Rat) - (q11EdgeS001G007082P06LogY ^ 2))))) + ((q11EdgeS001G007082P06LogK : Rat) * L2.lo)) = N3.frac (64858801141789863359860919298032587689850905178076556596406738622853501819573520700015422888323901112517222669480572034880184343631118532634087267877250362271478042102010311827) (95273997396562304509453774865162513239712147477511540002402521728202390306064118438116165545227893388470574480522056749028830708678075540367168858521337856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18825066076919153868673194472211150929394030162997832559128410942957586228893411457287654501836046176681116028373516493887911802010204867815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12974289232999703248481169017274369802966805812127161112929769691385915534749544033164428104253621238663496247595830672424630544049717108807278500388684462817280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (333006756980325716711016671443375491609481349177930468565197422078905165391904963517886988009176278459029737021626320592232183963942739126053481509976234545643520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-233174737787531874161016541846625580645786369514419563722103849792388185478762952749020523443306766356719834206876440612527023766663764056 : Int) * 12974289232999703248481169017274369802966805812127161112929769691385915534749544033164428104253621238663496247595830672424630544049717108807278500388684462817280 + (511626397068501201537489690043204799067313481768957860072941455130623733894235791355988436975241181934456342313140655121589325626481 : Int) * 18825066076919153868673194472211150929394030162997832559128410942957586228893411457287654501836046176681116028373516493887911802010204867815) * (333006756980325716711016671443375491609481349177930468565197422078905165391904963517886988009176278459029737021626320592232183963942739126053481509976234545643520 : Int) = (-4124753821478831720255211030045218739805238583849528464041646519601244945152236892187128562806583068507286280534900414909563724090248849436261936116926744135169 : Int) * 18825066076919153868673194472211150929394030162997832559128410942957586228893411457287654501836046176681116028373516493887911802010204867815 * 12974289232999703248481169017274369802966805812127161112929769691385915534749544033164428104253621238663496247595830672424630544049717108807278500388684462817280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P06LogY) * q11EdgeS001G007082P06LogP6) / ((1 : Rat) - (q11EdgeS001G007082P06LogY ^ 2))))) = N3.frac (-4124753821478831720255211030045218739805238583849528464041646519601244945152236892187128562806583068507286280534900414909563724090248849436261936116926744135169) (333006756980325716711016671443375491609481349177930468565197422078905165391904963517886988009176278459029737021626320592232183963942739126053481509976234545643520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (333006756980325716711016671443375491609481349177930468565197422078905165391904963517886988009176278459029737021626320592232183963942739126053481509976234545643520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085976638415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (999020270940977150133050014330126474828444047533791405695592266236715496175714890553660964027528835377089211064878961776696551891828217378160444529928703636930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4124753821478831720255211030045218739805238583849528464041646519601244945152236892187128562806583068507286280534900414909563724090248849436261936116926744135169 : Int) * 1085976638415 + (1 : Int) * 333006756980325716711016671443375491609481349177930468565197422078905165391904963517886988009176278459029737021626320592232183963942739126053481509976234545643520) * (999020270940977150133050014330126474828444047533791405695592266236715496175714890553660964027528835377089211064878961776696551891828217378160444529928703636930560 : Int) = (-12374261463516567203200115877100213028859329629043854487688735581868305018403397489083231192659567992224843485498276570167033869074129558961329729098579807408643 : Int) * 333006756980325716711016671443375491609481349177930468565197422078905165391904963517886988009176278459029737021626320592232183963942739126053481509976234545643520 * 1085976638415 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P06LogY) * q11EdgeS001G007082P06LogP6) / ((1 : Rat) - (q11EdgeS001G007082P06LogY ^ 2))))) + ((q11EdgeS001G007082P06LogUp - q11EdgeS001G007082P06LogDown) / q11EdgeS001G007082P06LogDown)) = N3.frac (-12374261463516567203200115877100213028859329629043854487688735581868305018403397489083231192659567992224843485498276570167033869074129558961329729098579807408643) (999020270940977150133050014330126474828444047533791405695592266236715496175714890553660964027528835377089211064878961776696551891828217378160444529928703636930560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G007082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (999020270940977150133050014330126474828444047533791405695592266236715496175714890553660964027528835377089211064878961776696551891828217378160444529928703636930560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (95273997396562304509453774865162513239712147477511540002402521728202390306064118438116165545227893388470574480522056749028830708678075540367168858521337856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12374261463516567203200115877100213028859329629043854487688735581868305018403397489083231192659567992224843485498276570167033869074129558961329729098579807408643 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 999020270940977150133050014330126474828444047533791405695592266236715496175714890553660964027528835377089211064878961776696551891828217378160444529928703636930560) * (95273997396562304509453774865162513239712147477511540002402521728202390306064118438116165545227893388470574480522056749028830708678075540367168858521337856000000000000000000000 : Int) = (64858801141877594526563622541552073686978306641929273962236033502846511140325513488802106360199277921023519608277204115351784736179467213831045191753896860842215732505941805933 : Int) * 999020270940977150133050014330126474828444047533791405695592266236715496175714890553660964027528835377089211064878961776696551891828217378160444529928703636930560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P06LogY) * q11EdgeS001G007082P06LogP6) / ((1 : Rat) - (q11EdgeS001G007082P06LogY ^ 2))))) + ((q11EdgeS001G007082P06LogUp - q11EdgeS001G007082P06LogDown) / q11EdgeS001G007082P06LogDown)) + ((q11EdgeS001G007082P06LogK : Rat) * L2.hi)) = N3.frac (64858801141877594526563622541552073686978306641929273962236033502846511140325513488802106360199277921023519608277204115351784736179467213831045191753896860842215732505941805933) (95273997396562304509453774865162513239712147477511540002402521728202390306064118438116165545227893388470574480522056749028830708678075540367168858521337856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (95273997396562304509453774865162513239712147477511540002402521728202390306064118438116165545227893388470574480522056749028830708678075540367168858521337856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748504397502 : Int) * 95273997396562304509453774865162513239712147477511540002402521728202390306064118438116165545227893388470574480522056749028830708678075540367168858521337856000000000000000000000 ≤ (64858801141789863359860919298032587689850905178076556596406738622853501819573520700015422888323901112517222669480572034880184343631118532634087267877250362271478042102010311827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88275738083944419779563503354589139528637548309692297135428382064291254478278844928724304528412241356253073125058383566162661084735062578741031463934083177022818598842114506752 rfl
  have hInt115 : (64858801141789863359860919298032587689850905178076556596406738622853501819573520700015422888323901112517222669480572034880184343631118532634087267877250362271478042102010311827 : Int) * 1099511627776 < ((748504397502 : Int)+1) * 95273997396562304509453774865162513239712147477511540002402521728202390306064118438116165545227893388470574480522056749028830708678075540367168858521337856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6998259312617884729890271510573373711074599167819242866974139663911135827785273509391861016815652032217501355463673182866169623943012961626137394587254678977181401157885493247 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P06LogY) * q11EdgeS001G007082P06LogP6) / ((1 : Rat) - (q11EdgeS001G007082P06LogY ^ 2))))) + ((q11EdgeS001G007082P06LogK : Rat) * L2.lo))) = N3.frac (748504397502) 1099511627776 := root129_rdn_cert (748504397502 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (95273997396562304509453774865162513239712147477511540002402521728202390306064118438116165545227893388470574480522056749028830708678075540367168858521337856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748504397504 : Int)-1) * 95273997396562304509453774865162513239712147477511540002402521728202390306064118438116165545227893388470574480522056749028830708678075540367168858521337856000000000000000000000 < (64858801141877594526563622541552073686978306641929273962236033502846511140325513488802106360199277921023519608277204115351784736179467213831045191753896860842215732505941805933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89463178595358969211694700365814269862671896056011650780442114096852551766874830684778809117302738290073284070447096167769269619747077979366950481055400778164270633321924395007 rfl
  have hInt119 : (64858801141877594526563622541552073686978306641929273962236033502846511140325513488802106360199277921023519608277204115351784736179467213831045191753896860842215732505941805933 : Int) * 1099511627776 ≤ (748504397504 : Int) * 95273997396562304509453774865162513239712147477511540002402521728202390306064118438116165545227893388470574480522056749028830708678075540367168858521337856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5810818801203335297759074499348243377040251421499889221960407631349838539189287753337356427925155098397290410074960581259561088930997561000218377465937077835729366678075604992 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P06LogY) * q11EdgeS001G007082P06LogP6) / ((1 : Rat) - (q11EdgeS001G007082P06LogY ^ 2))))) + ((q11EdgeS001G007082P06LogUp - q11EdgeS001G007082P06LogDown) / q11EdgeS001G007082P06LogDown)) + ((q11EdgeS001G007082P06LogK : Rat) * L2.hi))) = N3.frac (748504397504) 1099511627776 := root129_rup_cert (748504397504 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G007082P06LogPositive.lo = N3.frac (374252198751) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G007082P06LogPositive.hi = N3.frac (11695381211) (17179869184) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748504397502 : Int) * 549755813888 = (374252198751 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P06LogY) * q11EdgeS001G007082P06LogP6) / ((1 : Rat) - (q11EdgeS001G007082P06LogY ^ 2))))) + ((q11EdgeS001G007082P06LogK : Rat) * L2.lo))) = q11EdgeS001G007082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748504397504 : Int) * 17179869184 = (11695381211 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G007082P06LogY * q11EdgeS001G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P06LogY) * q11EdgeS001G007082P06LogP6) / ((1 : Rat) - (q11EdgeS001G007082P06LogY ^ 2))))) + ((q11EdgeS001G007082P06LogUp - q11EdgeS001G007082P06LogDown) / q11EdgeS001G007082P06LogDown)) + ((q11EdgeS001G007082P06LogK : Rat) * L2.hi))) = q11EdgeS001G007082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G007082P06LogValue : QI := ⟨((374252198751 : Rat) / 549755813888), ((11695381211 : Rat) / 17179869184)⟩
theorem q11EdgeS001G007082P06LogValue_exact : logI q11EdgeS001G007082P06LogArgument = q11EdgeS001G007082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G007082P06LogArgument q11EdgeS001G007082P06LogK q11EdgeS001G007082P06LogPositive q11EdgeS001G007082P06LogValue q11EdgeS001G007082P06LogK_exact q11EdgeS001G007082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P06LogArgument = N3.frac (49515798670892273272924736882324381232142081) (25066467579220602928519400240028702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25066467579220602928519400240028702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25066467579220602928519400240028702024999999 rfl
  have hInt7 : (0 : Int) * 25066467579220602928519400240028702025000000 < (49515798670892273272924736882324381232142081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49515798670892273272924736882324381232142080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G007082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P06LogPositive.lo = N3.frac (374252198751) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G007082P06LogPositive.hi = N3.frac (11695381211) (17179869184) := rfl
  have hBridge11 : q11EdgeS001G007082P06LogValue.lo = N3.frac (374252198751) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G007082P06LogValue.hi = N3.frac (11695381211) (17179869184) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374252198751 : Int) * 549755813888 = (374252198751 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G007082P06LogPositive.lo = q11EdgeS001G007082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11695381211 : Int) * 17179869184 = (11695381211 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS001G007082P06LogPositive.hi = q11EdgeS001G007082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G007082P06AtanMagnitude : Rat := ((7024359973807670619009 : Rat) / 417331557950000000000)
def q11EdgeS001G007082P06AtanReduced : Rat := ((417331557950000000000 : Rat) / 7024359973807670619009)
def q11EdgeS001G007082P06AtanRatio : Rat := ((417331557950000000000 : Rat) / 7024359973807670619009)
def q11EdgeS001G007082P06AtanDown : Rat := ((16331057289 : Rat) / 274877906944)
def q11EdgeS001G007082P06AtanUp : Rat := ((65324229157 : Rat) / 1099511627776)
def q11EdgeS001G007082P06AtanIndex : Nat := 0
theorem q11EdgeS001G007082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G007082P06AtanArgument = q11EdgeS001G007082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G007082P06AtanArgument = N3.frac (7024359973807670619009) (417331557950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (0 : Int) * 417331557950000000000 ≤ (7024359973807670619009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7024359973807670619009 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G007082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G007082P06AtanMagnitude = N3.frac (7024359973807670619009) (417331557950000000000) := rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7024359973807670619009 : Int) * 417331557950000000000 = (7024359973807670619009 : Int) * 417331557950000000000 := rfl
  have hBridge11 : q11EdgeS001G007082P06AtanArgument = q11EdgeS001G007082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G007082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G007082P06AtanMagnitude = q11EdgeS001G007082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G007082P06AtanMagnitude = N3.frac (7024359973807670619009) (417331557950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (1 : Int) * 417331557950000000000 < (7024359973807670619009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6607028415857670619008 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G007082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7024359973807670619009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7024359973807670619009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 417331557950000000000 * (7024359973807670619009 : Int) = (417331557950000000000 : Int) * 1 * (7024359973807670619009 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G007082P06AtanMagnitude) = N3.frac (417331557950000000000) (7024359973807670619009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G007082P06AtanReduced = N3.frac (417331557950000000000) (7024359973807670619009) := rfl
  have hInt14 : (7024359973807670619009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7024359973807670619009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (417331557950000000000 : Int) * 7024359973807670619009 = (417331557950000000000 : Int) * 7024359973807670619009 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G007082P06AtanMagnitude) = q11EdgeS001G007082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G007082P06AtanIndex_exact : atIdx q11EdgeS001G007082P06AtanReduced = q11EdgeS001G007082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G007082P06AtanReduced = N3.frac (417331557950000000000) (7024359973807670619009) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7024359973807670619009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7024359973807670619008 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (417331557950000000000 : Int) * 8 < (1 : Int) * 7024359973807670619009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3685707510207670619008 rfl
  have hBridge13 : q11EdgeS001G007082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G007082P06AtanIndex]
theorem q11EdgeS001G007082P06AtanRatio_exact : (q11EdgeS001G007082P06AtanReduced - (q11EdgeS001G007082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G007082P06AtanReduced * ((q11EdgeS001G007082P06AtanIndex : Rat) / 4)) = q11EdgeS001G007082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G007082P06AtanReduced = N3.frac (417331557950000000000) (7024359973807670619009) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G007082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G007082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G007082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G007082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7024359973807670619009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7024359973807670619009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((417331557950000000000 : Int) * 1 - (0 : Int) * 7024359973807670619009) * (7024359973807670619009 : Int) = (417331557950000000000 : Int) * 7024359973807670619009 * 1 := rfl
  have hBridge16 : (q11EdgeS001G007082P06AtanReduced - ((q11EdgeS001G007082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (417331557950000000000) (7024359973807670619009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7024359973807670619009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (417331557950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7024359973807670619009 * 1 := rfl
  have hBridge22 : (q11EdgeS001G007082P06AtanReduced * ((q11EdgeS001G007082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G007082P06AtanReduced * ((q11EdgeS001G007082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7024359973807670619009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7024359973807670619009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (417331557950000000000 : Int) * 1 * (7024359973807670619009 : Int) = (417331557950000000000 : Int) * 7024359973807670619009 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P06AtanReduced - ((q11EdgeS001G007082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P06AtanReduced * ((q11EdgeS001G007082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (417331557950000000000) (7024359973807670619009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G007082P06AtanRatio = N3.frac (417331557950000000000) (7024359973807670619009) := rfl
  have hInt35 : (7024359973807670619009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7024359973807670619009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (417331557950000000000 : Int) * 7024359973807670619009 = (417331557950000000000 : Int) * 7024359973807670619009 := rfl
  have hBridge38 : ((q11EdgeS001G007082P06AtanReduced - ((q11EdgeS001G007082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P06AtanReduced * ((q11EdgeS001G007082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G007082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G007082P06AtanDown_exact : rdn q11EdgeS001G007082P06AtanRatio = q11EdgeS001G007082P06AtanDown := by
  have hBridge1 : q11EdgeS001G007082P06AtanRatio = N3.frac (417331557950000000000) (7024359973807670619009) := rfl
  have hInt2 : 0 < (7024359973807670619009 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65324229156 : Int) * 7024359973807670619009 ≤ (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 652140232487714373596 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 < ((65324229156 : Int)+1) * 7024359973807670619009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6372219741319956245412 rfl
  have hBridge5 : (rdn q11EdgeS001G007082P06AtanRatio) = N3.frac (65324229156) 1099511627776 := root129_rdn_cert (65324229156 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P06AtanDown = N3.frac (16331057289) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65324229156 : Int) * 274877906944 = (16331057289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G007082P06AtanRatio) = q11EdgeS001G007082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G007082P06AtanUp_exact : rup q11EdgeS001G007082P06AtanRatio = q11EdgeS001G007082P06AtanUp := by
  have hBridge1 : q11EdgeS001G007082P06AtanRatio = N3.frac (417331557950000000000) (7024359973807670619009) := rfl
  have hInt2 : 0 < (7024359973807670619009 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65324229157 : Int)-1) * 7024359973807670619009 < (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652140232487714373595 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 ≤ (65324229157 : Int) * 7024359973807670619009 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6372219741319956245413 rfl
  have hBridge5 : (rup q11EdgeS001G007082P06AtanRatio) = N3.frac (65324229157) 1099511627776 := root129_rup_cert (65324229157 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P06AtanUp = N3.frac (65324229157) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65324229157 : Int) * 1099511627776 = (65324229157 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G007082P06AtanRatio) = q11EdgeS001G007082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G007082P06AtanH0 : Rat := ((946997586597301474660247675091817332098301374008721361833333778347123126181448807630544923169744452647712394504922157 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G007082P06AtanH1 : Rat := ((12521633047866903301588401099112070140121691898315850868919636864610052951781036280008093666729 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G007082P06AtanH2 : Rat := ((33131140129682956673669835813333117077183383855122682393218799323860237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G007082P06AtanH3 : Rat := ((62626988760558516577542150064914316364815036775 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G007082P06AtanH4 : Rat := ((828736170095468157344807 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G007082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P06AtanP1 : Rat := ((266703432176600029521 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G007082P06AtanP2 : Rat := ((71130720734778291960291602570818071489441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G007082P06AtanP3 : Rat := ((18970807353160619606519631297994656687630137379667569039787761 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G007082P06AtanP4 : Rat := ((5059579432249018434910644537715807947544601504924570018786918687888576216174492481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G007082P06AtanP5 : Rat := ((1349407199950946572320958586569352462620770275880490770368635782960821475337060200475968641831792531601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G007082P06AtanP6 : Rat := ((359891531630733033833822974991690455673777226073595790049893052788727320335075333588484475130328075288519991229083925393121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G007082P06AtanH6_exact : hsum (-q11EdgeS001G007082P06AtanDown ^ 2) 6 0 = q11EdgeS001G007082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G007082P06AtanDown = N3.frac (16331057289) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16331057289 : Int) * (16331057289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (266703432176600029521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P06AtanDown ^ 2) = (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) := pow_two q11EdgeS001G007082P06AtanDown
  have hBridge8 : (q11EdgeS001G007082P06AtanDown ^ 2) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P06AtanDown ^ 2)) = N3.frac (-266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G007082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G007082P06AtanH5_exact : hsum (-q11EdgeS001G007082P06AtanDown ^ 2) 5 1 = q11EdgeS001G007082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G007082P06AtanDown = N3.frac (16331057289) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16331057289 : Int) * (16331057289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (266703432176600029521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P06AtanDown ^ 2) = (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) := pow_two q11EdgeS001G007082P06AtanDown
  have hBridge8 : (q11EdgeS001G007082P06AtanDown ^ 2) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P06AtanDown ^ 2)) = N3.frac (-266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-266703432176600029521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH6)) = q11EdgeS001G007082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P06AtanDown ^ 2) 5 0 q11EdgeS001G007082P06AtanH6 q11EdgeS001G007082P06AtanH5 q11EdgeS001G007082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_07c87ed55a8453de : q11EdgeS001G007082P06AtanH4 = N3.frac (828736170095468157344807) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P06AtanH4_exact : hsum (-q11EdgeS001G007082P06AtanDown ^ 2) 4 2 = q11EdgeS001G007082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G007082P06AtanDown = N3.frac (16331057289) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16331057289 : Int) * (16331057289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (266703432176600029521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P06AtanDown ^ 2) = (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) := pow_two q11EdgeS001G007082P06AtanDown
  have hBridge8 : (q11EdgeS001G007082P06AtanDown ^ 2) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P06AtanDown ^ 2)) = N3.frac (-266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P06AtanH4 = N3.frac (828736170095468157344807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_07c87ed55a8453de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-266703432176600029521 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-266703432176600029521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH5) = N3.frac (-266703432176600029521) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-266703432176600029521 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828736170095468157344807 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH5)) = N3.frac (828736170095468157344807) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828736170095468157344807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828736170095468157344807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH5)) = q11EdgeS001G007082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P06AtanDown ^ 2) 4 1 q11EdgeS001G007082P06AtanH5 q11EdgeS001G007082P06AtanH4 q11EdgeS001G007082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c0284a3db2721e85 : q11EdgeS001G007082P06AtanH3 = N3.frac (62626988760558516577542150064914316364815036775) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P06AtanH3_exact : hsum (-q11EdgeS001G007082P06AtanDown ^ 2) 3 3 = q11EdgeS001G007082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G007082P06AtanDown = N3.frac (16331057289) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16331057289 : Int) * (16331057289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (266703432176600029521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P06AtanDown ^ 2) = (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) := pow_two q11EdgeS001G007082P06AtanDown
  have hBridge8 : (q11EdgeS001G007082P06AtanDown ^ 2) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P06AtanDown ^ 2)) = N3.frac (-266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P06AtanH3 = N3.frac (62626988760558516577542150064914316364815036775) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c0284a3db2721e85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P06AtanH4 = N3.frac (828736170095468157344807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_07c87ed55a8453de
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-266703432176600029521 : Int) * (828736170095468157344807 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-24558531214816884146061798694781376575116383 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH4) = N3.frac (-24558531214816884146061798694781376575116383) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-24558531214816884146061798694781376575116383 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62626988760558516577542150064914316364815036775 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH4)) = N3.frac (62626988760558516577542150064914316364815036775) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62626988760558516577542150064914316364815036775 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62626988760558516577542150064914316364815036775 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH4)) = q11EdgeS001G007082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P06AtanDown ^ 2) 3 2 q11EdgeS001G007082P06AtanH4 q11EdgeS001G007082P06AtanH3 q11EdgeS001G007082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_185b8e203d289d02 : q11EdgeS001G007082P06AtanH2 = N3.frac (33131140129682956673669835813333117077183383855122682393218799323860237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P06AtanH2_exact : hsum (-q11EdgeS001G007082P06AtanDown ^ 2) 2 4 = q11EdgeS001G007082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G007082P06AtanDown = N3.frac (16331057289) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16331057289 : Int) * (16331057289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (266703432176600029521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P06AtanDown ^ 2) = (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) := pow_two q11EdgeS001G007082P06AtanDown
  have hBridge8 : (q11EdgeS001G007082P06AtanDown ^ 2) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P06AtanDown ^ 2)) = N3.frac (-266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P06AtanH2 = N3.frac (33131140129682956673669835813333117077183383855122682393218799323860237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_185b8e203d289d02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P06AtanH3 = N3.frac (62626988760558516577542150064914316364815036775) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c0284a3db2721e85
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-266703432176600029521 : Int) * (62626988760558516577542150064914316364815036775 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-16702832849326310671985354775013582547515614689460580700169700634775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH3) = N3.frac (-16702832849326310671985354775013582547515614689460580700169700634775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-16702832849326310671985354775013582547515614689460580700169700634775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33131140129682956673669835813333117077183383855122682393218799323860237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH3)) = N3.frac (33131140129682956673669835813333117077183383855122682393218799323860237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33131140129682956673669835813333117077183383855122682393218799323860237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33131140129682956673669835813333117077183383855122682393218799323860237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH3)) = q11EdgeS001G007082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P06AtanDown ^ 2) 2 3 q11EdgeS001G007082P06AtanH3 q11EdgeS001G007082P06AtanH2 q11EdgeS001G007082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9f0da86fc163b9b8 : q11EdgeS001G007082P06AtanH1 = N3.frac (12521633047866903301588401099112070140121691898315850868919636864610052951781036280008093666729) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P06AtanH1_exact : hsum (-q11EdgeS001G007082P06AtanDown ^ 2) 1 5 = q11EdgeS001G007082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G007082P06AtanDown = N3.frac (16331057289) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16331057289 : Int) * (16331057289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (266703432176600029521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P06AtanDown ^ 2) = (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) := pow_two q11EdgeS001G007082P06AtanDown
  have hBridge8 : (q11EdgeS001G007082P06AtanDown ^ 2) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P06AtanDown ^ 2)) = N3.frac (-266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P06AtanH1 = N3.frac (12521633047866903301588401099112070140121691898315850868919636864610052951781036280008093666729) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9f0da86fc163b9b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P06AtanH2 = N3.frac (33131140129682956673669835813333117077183383855122682393218799323860237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_185b8e203d289d02
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-266703432176600029521 : Int) * (33131140129682956673669835813333117077183383855122682393218799323860237 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-8836188784510329941741447163233110651784468888772144999662767804311951587039276693878056477 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH2) = N3.frac (-8836188784510329941741447163233110651784468888772144999662767804311951587039276693878056477) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-8836188784510329941741447163233110651784468888772144999662767804311951587039276693878056477 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12521633047866903301588401099112070140121691898315850868919636864610052951781036280008093666729 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH2)) = N3.frac (12521633047866903301588401099112070140121691898315850868919636864610052951781036280008093666729) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12521633047866903301588401099112070140121691898315850868919636864610052951781036280008093666729 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12521633047866903301588401099112070140121691898315850868919636864610052951781036280008093666729 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH2)) = q11EdgeS001G007082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P06AtanDown ^ 2) 1 4 q11EdgeS001G007082P06AtanH2 q11EdgeS001G007082P06AtanH1 q11EdgeS001G007082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cedafb0ddd902c74 : q11EdgeS001G007082P06AtanH0 = N3.frac (946997586597301474660247675091817332098301374008721361833333778347123126181448807630544923169744452647712394504922157) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P06AtanH0_exact : hsum (-q11EdgeS001G007082P06AtanDown ^ 2) 0 6 = q11EdgeS001G007082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G007082P06AtanDown = N3.frac (16331057289) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16331057289 : Int) * (16331057289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (266703432176600029521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P06AtanDown ^ 2) = (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) := pow_two q11EdgeS001G007082P06AtanDown
  have hBridge8 : (q11EdgeS001G007082P06AtanDown ^ 2) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P06AtanDown ^ 2)) = N3.frac (-266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P06AtanH0 = N3.frac (946997586597301474660247675091817332098301374008721361833333778347123126181448807630544923169744452647712394504922157) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cedafb0ddd902c74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P06AtanH1 = N3.frac (12521633047866903301588401099112070140121691898315850868919636864610052951781036280008093666729) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9f0da86fc163b9b8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-266703432176600029521 : Int) * (12521633047866903301588401099112070140121691898315850868919636864610052951781036280008093666729 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1113187503440681385216727317888375086429852186853448614172031692539553945202822706610858588423829959197091511835603 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH1) = N3.frac (-1113187503440681385216727317888375086429852186853448614172031692539553945202822706610858588423829959197091511835603) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1113187503440681385216727317888375086429852186853448614172031692539553945202822706610858588423829959197091511835603 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946997586597301474660247675091817332098301374008721361833333778347123126181448807630544923169744452647712394504922157 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH1)) = N3.frac (946997586597301474660247675091817332098301374008721361833333778347123126181448807630544923169744452647712394504922157) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946997586597301474660247675091817332098301374008721361833333778347123126181448807630544923169744452647712394504922157 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946997586597301474660247675091817332098301374008721361833333778347123126181448807630544923169744452647712394504922157 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P06AtanDown ^ 2)) * q11EdgeS001G007082P06AtanH1)) = q11EdgeS001G007082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P06AtanDown ^ 2) 0 5 q11EdgeS001G007082P06AtanH1 q11EdgeS001G007082P06AtanH0 q11EdgeS001G007082P06AtanH1_exact hBridge33
theorem q11EdgeS001G007082P06AtanP0_exact : (q11EdgeS001G007082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G007082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2fd4ef82079487f6 : q11EdgeS001G007082P06AtanP1 = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P06AtanP1_exact : (q11EdgeS001G007082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G007082P06AtanP1 = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2fd4ef82079487f6
  have hBridge2 : q11EdgeS001G007082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P06AtanDown = N3.frac (16331057289) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16331057289 : Int) * (16331057289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (266703432176600029521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P06AtanDown ^ 2) = (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) := pow_two q11EdgeS001G007082P06AtanDown
  have hBridge10 : (q11EdgeS001G007082P06AtanDown ^ 2) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (266703432176600029521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (266703432176600029521 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P06AtanP0 * (q11EdgeS001G007082P06AtanDown ^ 2)) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (266703432176600029521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (266703432176600029521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P06AtanP0 * (q11EdgeS001G007082P06AtanDown ^ 2)) = q11EdgeS001G007082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P06AtanDown ^ 2) 0 q11EdgeS001G007082P06AtanP0 q11EdgeS001G007082P06AtanP1 q11EdgeS001G007082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_792dd5cfab897b15 : q11EdgeS001G007082P06AtanP2 = N3.frac (71130720734778291960291602570818071489441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P06AtanP2_exact : (q11EdgeS001G007082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G007082P06AtanP2 = N3.frac (71130720734778291960291602570818071489441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_792dd5cfab897b15
  have hBridge2 : q11EdgeS001G007082P06AtanP1 = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2fd4ef82079487f6
  have hBridge3 : q11EdgeS001G007082P06AtanDown = N3.frac (16331057289) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16331057289 : Int) * (16331057289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (266703432176600029521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P06AtanDown ^ 2) = (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) := pow_two q11EdgeS001G007082P06AtanDown
  have hBridge10 : (q11EdgeS001G007082P06AtanDown ^ 2) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (266703432176600029521 : Int) * (266703432176600029521 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (71130720734778291960291602570818071489441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P06AtanP1 * (q11EdgeS001G007082P06AtanDown ^ 2)) = N3.frac (71130720734778291960291602570818071489441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71130720734778291960291602570818071489441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (71130720734778291960291602570818071489441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P06AtanP1 * (q11EdgeS001G007082P06AtanDown ^ 2)) = q11EdgeS001G007082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P06AtanDown ^ 2) 1 q11EdgeS001G007082P06AtanP1 q11EdgeS001G007082P06AtanP2 q11EdgeS001G007082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f3df53357c9e0b07 : q11EdgeS001G007082P06AtanP3 = N3.frac (18970807353160619606519631297994656687630137379667569039787761) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P06AtanP3_exact : (q11EdgeS001G007082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G007082P06AtanP3 = N3.frac (18970807353160619606519631297994656687630137379667569039787761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f3df53357c9e0b07
  have hBridge2 : q11EdgeS001G007082P06AtanP2 = N3.frac (71130720734778291960291602570818071489441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_792dd5cfab897b15
  have hBridge3 : q11EdgeS001G007082P06AtanDown = N3.frac (16331057289) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16331057289 : Int) * (16331057289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (266703432176600029521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P06AtanDown ^ 2) = (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) := pow_two q11EdgeS001G007082P06AtanDown
  have hBridge10 : (q11EdgeS001G007082P06AtanDown ^ 2) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71130720734778291960291602570818071489441 : Int) * (266703432176600029521 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (18970807353160619606519631297994656687630137379667569039787761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P06AtanP2 * (q11EdgeS001G007082P06AtanDown ^ 2)) = N3.frac (18970807353160619606519631297994656687630137379667569039787761) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18970807353160619606519631297994656687630137379667569039787761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (18970807353160619606519631297994656687630137379667569039787761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P06AtanP2 * (q11EdgeS001G007082P06AtanDown ^ 2)) = q11EdgeS001G007082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P06AtanDown ^ 2) 2 q11EdgeS001G007082P06AtanP2 q11EdgeS001G007082P06AtanP3 q11EdgeS001G007082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2d65202545c37215 : q11EdgeS001G007082P06AtanP4 = N3.frac (5059579432249018434910644537715807947544601504924570018786918687888576216174492481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P06AtanP4_exact : (q11EdgeS001G007082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G007082P06AtanP4 = N3.frac (5059579432249018434910644537715807947544601504924570018786918687888576216174492481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2d65202545c37215
  have hBridge2 : q11EdgeS001G007082P06AtanP3 = N3.frac (18970807353160619606519631297994656687630137379667569039787761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f3df53357c9e0b07
  have hBridge3 : q11EdgeS001G007082P06AtanDown = N3.frac (16331057289) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16331057289 : Int) * (16331057289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (266703432176600029521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P06AtanDown ^ 2) = (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) := pow_two q11EdgeS001G007082P06AtanDown
  have hBridge10 : (q11EdgeS001G007082P06AtanDown ^ 2) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18970807353160619606519631297994656687630137379667569039787761 : Int) * (266703432176600029521 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (5059579432249018434910644537715807947544601504924570018786918687888576216174492481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P06AtanP3 * (q11EdgeS001G007082P06AtanDown ^ 2)) = N3.frac (5059579432249018434910644537715807947544601504924570018786918687888576216174492481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5059579432249018434910644537715807947544601504924570018786918687888576216174492481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (5059579432249018434910644537715807947544601504924570018786918687888576216174492481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P06AtanP3 * (q11EdgeS001G007082P06AtanDown ^ 2)) = q11EdgeS001G007082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P06AtanDown ^ 2) 3 q11EdgeS001G007082P06AtanP3 q11EdgeS001G007082P06AtanP4 q11EdgeS001G007082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_47b1ba801703f4bc : q11EdgeS001G007082P06AtanP5 = N3.frac (1349407199950946572320958586569352462620770275880490770368635782960821475337060200475968641831792531601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P06AtanP5_exact : (q11EdgeS001G007082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G007082P06AtanP5 = N3.frac (1349407199950946572320958586569352462620770275880490770368635782960821475337060200475968641831792531601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_47b1ba801703f4bc
  have hBridge2 : q11EdgeS001G007082P06AtanP4 = N3.frac (5059579432249018434910644537715807947544601504924570018786918687888576216174492481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2d65202545c37215
  have hBridge3 : q11EdgeS001G007082P06AtanDown = N3.frac (16331057289) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16331057289 : Int) * (16331057289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (266703432176600029521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P06AtanDown ^ 2) = (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) := pow_two q11EdgeS001G007082P06AtanDown
  have hBridge10 : (q11EdgeS001G007082P06AtanDown ^ 2) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5059579432249018434910644537715807947544601504924570018786918687888576216174492481 : Int) * (266703432176600029521 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1349407199950946572320958586569352462620770275880490770368635782960821475337060200475968641831792531601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P06AtanP4 * (q11EdgeS001G007082P06AtanDown ^ 2)) = N3.frac (1349407199950946572320958586569352462620770275880490770368635782960821475337060200475968641831792531601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1349407199950946572320958586569352462620770275880490770368635782960821475337060200475968641831792531601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1349407199950946572320958586569352462620770275880490770368635782960821475337060200475968641831792531601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P06AtanP4 * (q11EdgeS001G007082P06AtanDown ^ 2)) = q11EdgeS001G007082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P06AtanDown ^ 2) 4 q11EdgeS001G007082P06AtanP4 q11EdgeS001G007082P06AtanP5 q11EdgeS001G007082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_19eee5124f3b2956 : q11EdgeS001G007082P06AtanP6 = N3.frac (359891531630733033833822974991690455673777226073595790049893052788727320335075333588484475130328075288519991229083925393121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P06AtanP6_exact : (q11EdgeS001G007082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G007082P06AtanP6 = N3.frac (359891531630733033833822974991690455673777226073595790049893052788727320335075333588484475130328075288519991229083925393121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_19eee5124f3b2956
  have hBridge2 : q11EdgeS001G007082P06AtanP5 = N3.frac (1349407199950946572320958586569352462620770275880490770368635782960821475337060200475968641831792531601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_47b1ba801703f4bc
  have hBridge3 : q11EdgeS001G007082P06AtanDown = N3.frac (16331057289) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16331057289 : Int) * (16331057289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (266703432176600029521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P06AtanDown ^ 2) = (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanDown) := pow_two q11EdgeS001G007082P06AtanDown
  have hBridge10 : (q11EdgeS001G007082P06AtanDown ^ 2) = N3.frac (266703432176600029521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1349407199950946572320958586569352462620770275880490770368635782960821475337060200475968641831792531601 : Int) * (266703432176600029521 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (359891531630733033833822974991690455673777226073595790049893052788727320335075333588484475130328075288519991229083925393121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P06AtanP5 * (q11EdgeS001G007082P06AtanDown ^ 2)) = N3.frac (359891531630733033833822974991690455673777226073595790049893052788727320335075333588484475130328075288519991229083925393121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (359891531630733033833822974991690455673777226073595790049893052788727320335075333588484475130328075288519991229083925393121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (359891531630733033833822974991690455673777226073595790049893052788727320335075333588484475130328075288519991229083925393121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P06AtanP5 * (q11EdgeS001G007082P06AtanDown ^ 2)) = q11EdgeS001G007082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P06AtanDown ^ 2) 5 q11EdgeS001G007082P06AtanP5 q11EdgeS001G007082P06AtanP6 q11EdgeS001G007082P06AtanP5_exact hBridge19
def q11EdgeS001G007082P06AtanSeries : QI := ⟨((15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399 : Rat) / (5005 * 2 ^ 494)), ((15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G007082P06AtanShifted : QI := ⟨((15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399 : Rat) / (5005 * 2 ^ 494)), ((15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G007082P06AtanPositive : QI := ⟨((7379840385184481429341425684316087154903225526855363261258537491970160390277476575708397657579078620072139534414931153915035191813094733617746403454364234124119056507 : Rat) / (95462799072265625 * 2 ^ 494)), ((7379840385188922223467009633537471414629503084319015550341951038537698754637750839248534975595006941794072235786836853131911423232720185548961353917566228412432310149 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS001G007082P06AtanValue : QI := ⟨((415465323733 : Rat) / 274877906944), ((830930647467 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ed3f1ffe45fbf0f6 : q11EdgeS001G007082P06AtanSeries.lo = N3.frac (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a864346942e5ef9 : q11EdgeS001G007082P06AtanSeries.hi = N3.frac (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P06AtanSeries_exact : atser q11EdgeS001G007082P06AtanRatio = q11EdgeS001G007082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G007082P06AtanRatio q11EdgeS001G007082P06AtanDown q11EdgeS001G007082P06AtanUp q11EdgeS001G007082P06AtanH0 q11EdgeS001G007082P06AtanP6 q11EdgeS001G007082P06AtanSeries
    q11EdgeS001G007082P06AtanDown_exact q11EdgeS001G007082P06AtanUp_exact q11EdgeS001G007082P06AtanH0_exact q11EdgeS001G007082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P06AtanDown = N3.frac (16331057289) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G007082P06AtanUp = N3.frac (65324229157) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G007082P06AtanH0 = N3.frac (946997586597301474660247675091817332098301374008721361833333778347123126181448807630544923169744452647712394504922157) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cedafb0ddd902c74
  have hBridge7 : q11EdgeS001G007082P06AtanP6 = N3.frac (359891531630733033833822974991690455673777226073595790049893052788727320335075333588484475130328075288519991229083925393121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_19eee5124f3b2956
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (16331057289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16331057289 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G007082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (16331057289 : Int) * (946997586597301474660247675091817332098301374008721361833333778347123126181448807630544923169744452647712394504922157 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (15465471839265268955480686592853527185620498318523844145738272004045695502006016286435169486573200127679738849455252538452452373 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanH0) = N3.frac (15465471839265268955480686592853527185620498318523844145738272004045695502006016286435169486573200127679738849455252538452452373) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16331057289 : Int) * (359891531630733033833822974991690455673777226073595790049893052788727320335075333588484475130328075288519991229083925393121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5877409220887456768604938310473711130562970974031397377534019613415807081791569948964325914040483538901925180783947108584060897508969 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanP6) = N3.frac (5877409220887456768604938310473711130562970974031397377534019613415807081791569948964325914040483538901925180783947108584060897508969) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5877409220887456768604938310473711130562970974031397377534019613415807081791569948964325914040483538901925180783947108584060897508969 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5877409220887456768604938310473711130562970974031397377534019613415807081791569948964325914040483538901925180783947108584060897508969 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanP6) / (13 : Rat)) = N3.frac (5877409220887456768604938310473711130562970974031397377534019613415807081791569948964325914040483538901925180783947108584060897508969) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((15465471839265268955480686592853527185620498318523844145738272004045695502006016286435169486573200127679738849455252538452452373 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5877409220887456768604938310473711130562970974031397377534019613415807081791569948964325914040483538901925180783947108584060897508969 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanH0) - ((q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanP6) / (13 : Rat))) = N3.frac (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((15465471839265268955480686592853527185620498318523844145738272004045695502006016286435169486573200127679738849455252538452452373 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5877409220887456768604938310473711130562970974031397377534019613415807081791569948964325914040483538901925180783947108584060897508969 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15190994177946221869208597627833360248114181349257319433024804324658424694214208532963819415085646067685317372986539177987185410640964571770437779479529 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanH0) + ((q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanP6) / (13 : Rat))) = N3.frac (15190994177946221869208597627833360248114181349257319433024804324658424694214208532963819415085646067685317372986539177987185410640964571770437779479529) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((65324229157 : Int) * 274877906944 - (16331057289 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G007082P06AtanUp - q11EdgeS001G007082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((15190994177946221869208597627833360248114181349257319433024804324658424694214208532963819415085646067685317372986539177987185410640964571770437779479529 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanH0) + ((q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P06AtanUp - q11EdgeS001G007082P06AtanDown)) = N3.frac (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G007082P06AtanSeries.lo = N3.frac (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed3f1ffe45fbf0f6
  have hBridge52 : q11EdgeS001G007082P06AtanSeries.hi = N3.frac (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a864346942e5ef9
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanH0) - ((q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanP6) / (13 : Rat))) = q11EdgeS001G007082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanH0) + ((q11EdgeS001G007082P06AtanDown * q11EdgeS001G007082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P06AtanUp - q11EdgeS001G007082P06AtanDown)) = q11EdgeS001G007082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_012f1ce546e3e7f5 : q11EdgeS001G007082P06AtanShifted.lo = N3.frac (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99178ff9f888ae46 : q11EdgeS001G007082P06AtanShifted.hi = N3.frac (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P06AtanShifted_exact : atanS q11EdgeS001G007082P06AtanReduced = q11EdgeS001G007082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G007082P06AtanReduced q11EdgeS001G007082P06AtanRatio q11EdgeS001G007082P06AtanIndex q11EdgeS001G007082P06AtanSeries q11EdgeS001G007082P06AtanShifted
    q11EdgeS001G007082P06AtanIndex_exact q11EdgeS001G007082P06AtanRatio_exact q11EdgeS001G007082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P06AtanSeries.lo = N3.frac (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ed3f1ffe45fbf0f6
  have hBridge5 : q11EdgeS001G007082P06AtanSeries.hi = N3.frac (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a864346942e5ef9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G007082P06AtanSeries.lo) = N3.frac (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G007082P06AtanSeries.hi) = N3.frac (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G007082P06AtanShifted.lo = N3.frac (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_012f1ce546e3e7f5
  have hBridge17 : q11EdgeS001G007082P06AtanShifted.hi = N3.frac (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_99178ff9f888ae46
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G007082P06AtanSeries.lo) = q11EdgeS001G007082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G007082P06AtanSeries.hi) = q11EdgeS001G007082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G007082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_63e959b923e398b7 : q11EdgeS001G007082P06AtanPositive.lo = N3.frac (7379840385184481429341425684316087154903225526855363261258537491970160390277476575708397657579078620072139534414931153915035191813094733617746403454364234124119056507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1f206be444ec8c4 : q11EdgeS001G007082P06AtanPositive.hi = N3.frac (7379840385188922223467009633537471414629503084319015550341951038537698754637750839248534975595006941794072235786836853131911423232720185548961353917566228412432310149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G007082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P06AtanPositive_exact : atanP q11EdgeS001G007082P06AtanMagnitude = q11EdgeS001G007082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G007082P06AtanMagnitude q11EdgeS001G007082P06AtanReduced q11EdgeS001G007082P06AtanShifted q11EdgeS001G007082P06AtanPositive
    q11EdgeS001G007082P06AtanReduced_exact q11EdgeS001G007082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P06AtanMagnitude = N3.frac (7024359973807670619009) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (1 : Int) * 417331557950000000000 < (7024359973807670619009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6607028415857670619008 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G007082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G007082P06AtanShifted.lo = N3.frac (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_012f1ce546e3e7f5
  have hBridge24 : q11EdgeS001G007082P06AtanShifted.hi = N3.frac (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_99178ff9f888ae46
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (15190994178179042849374966427014119650256866961701477833680166045727791634815750909732303037885491585049950118306962628908104592756634375364115626089449 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7379840385184481429341425684316087154903225526855363261258537491970160390277476575708397657579078620072139534414931153915035191813094733617746403454364234124119056507 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P06AtanShifted.hi) = N3.frac (7379840385184481429341425684316087154903225526855363261258537491970160390277476575708397657579078620072139534414931153915035191813094733617746403454364234124119056507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (15190994177946217343603497544491648422311682284499748899537154320482443993019106202792366435576785365154363561814214223504796207001690962043546697573399 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7379840385188922223467009633537471414629503084319015550341951038537698754637750839248534975595006941794072235786836853131911423232720185548961353917566228412432310149 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P06AtanShifted.lo) = N3.frac (7379840385188922223467009633537471414629503084319015550341951038537698754637750839248534975595006941794072235786836853131911423232720185548961353917566228412432310149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G007082P06AtanPositive.lo = N3.frac (7379840385184481429341425684316087154903225526855363261258537491970160390277476575708397657579078620072139534414931153915035191813094733617746403454364234124119056507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63e959b923e398b7
  have hBridge46 : q11EdgeS001G007082P06AtanPositive.hi = N3.frac (7379840385188922223467009633537471414629503084319015550341951038537698754637750839248534975595006941794072235786836853131911423232720185548961353917566228412432310149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1f206be444ec8c4
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7379840385184481429341425684316087154903225526855363261258537491970160390277476575708397657579078620072139534414931153915035191813094733617746403454364234124119056507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7379840385184481429341425684316087154903225526855363261258537491970160390277476575708397657579078620072139534414931153915035191813094733617746403454364234124119056507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P06AtanShifted.hi) = q11EdgeS001G007082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7379840385188922223467009633537471414629503084319015550341951038537698754637750839248534975595006941794072235786836853131911423232720185548961353917566228412432310149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7379840385188922223467009633537471414629503084319015550341951038537698754637750839248534975595006941794072235786836853131911423232720185548961353917566228412432310149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P06AtanShifted.lo) = q11EdgeS001G007082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G007082P06AtanValue_exact : atanI q11EdgeS001G007082P06AtanArgument = q11EdgeS001G007082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G007082P06AtanArgument q11EdgeS001G007082P06AtanMagnitude q11EdgeS001G007082P06AtanPositive q11EdgeS001G007082P06AtanValue
    q11EdgeS001G007082P06AtanMagnitude_exact q11EdgeS001G007082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P06AtanArgument = N3.frac (7024359973807670619009) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (0 : Int) * 417331557950000000000 ≤ (7024359973807670619009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7024359973807670619009 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G007082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P06AtanPositive.lo = N3.frac (7379840385184481429341425684316087154903225526855363261258537491970160390277476575708397657579078620072139534414931153915035191813094733617746403454364234124119056507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63e959b923e398b7
  have hBridge10 : q11EdgeS001G007082P06AtanPositive.hi = N3.frac (7379840385188922223467009633537471414629503084319015550341951038537698754637750839248534975595006941794072235786836853131911423232720185548961353917566228412432310149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1f206be444ec8c4
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1661861294932 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7379840385184481429341425684316087154903225526855363261258537491970160390277476575708397657579078620072139534414931153915035191813094733617746403454364234124119056507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2956954117594061396112790485743063538838266218687312763652486501961028134544933860942670708953260918878084821999772883973472713078161497186244924205709442032894738432 rfl
  have hInt13 : (7379840385184481429341425684316087154903225526855363261258537491970160390277476575708397657579078620072139534414931153915035191813094733617746403454364234124119056507 : Int) * 1099511627776 < ((1661861294932 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1925655724384545203282488931480310636246650563824618676988163680203029850702855804276745555369481992264081987457302162148938886382725336550624554194290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS001G007082P06AtanPositive.lo) = N3.frac (1661861294932) 1099511627776 := root129_rdn_cert (1661861294932 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1661861294934 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7379840385188922223467009633537471414629503084319015550341951038537698754637750839248534975595006941794072235786836853131911423232720185548961353917566228412432310149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2957049053254361371660246268143886771791055760347924952055120838890710564113135037979574156852561733884861713661731495967917078747067632591805374838469607343075098623 rfl
  have hInt17 : (7379840385188922223467009633537471414629503084319015550341951038537698754637750839248534975595006941794072235786836853131911423232720185548961353917566228412432310149 : Int) * 1099511627776 ≤ (1661861294934 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1925560788724245227735033149079487403293861022164006488585529343273347421134654627239842107470181177257305095795343550154494520713819201145064103561530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS001G007082P06AtanPositive.hi) = N3.frac (1661861294934) 1099511627776 := root129_rup_cert (1661861294934 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G007082P06AtanValue.lo = N3.frac (415465323733) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G007082P06AtanValue.hi = N3.frac (830930647467) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1661861294932 : Int) * 274877906944 = (415465323733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G007082P06AtanPositive.lo) = q11EdgeS001G007082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1661861294934 : Int) * 549755813888 = (830930647467 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G007082P06AtanPositive.hi) = q11EdgeS001G007082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G007082P06 : EV := ⟨⟨((-879019477837 : Rat) / 1099511627776), ((-439509738917 : Rat) / 549755813888)⟩, ⟨((374252198751 : Rat) / 1099511627776), ((11695381211 : Rat) / 34359738368)⟩, ⟨((415465323733 : Rat) / 274877906944), ((830930647467 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G007082P06AtU_exact : edge q11EdgeS001G007082P06U q11EdgeS001G007082Y = q11EdgeS001G007082P06 := by
  refine q11Edge082_exact q11EdgeS001G007082P06U q11EdgeS001G007082Y q11EdgeS001G007082P06LogArgument q11EdgeS001G007082P06AtanArgument q11EdgeS001G007082P06LogValue q11EdgeS001G007082P06AtanValue q11EdgeS001G007082P06
    q11EdgeS001G007082P06LogArgument_exact q11EdgeS001G007082P06AtanArgument_exact q11EdgeS001G007082P06LogValue_exact q11EdgeS001G007082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P06U = N3.frac (7024359973807670619009) (5006642345846226205000) := rfl
  have hBridge5 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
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
  have hInt17 : 0 < (5006642345846226205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006642345846226204999 rfl
  have hInt18 : (0 : Int) * 5006642345846226205000 ≤ (7024359973807670619009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7024359973807670619009 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G007082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001328469169245241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001328469169245240 rfl
  have hInt22 : (0 : Int) * 1001328469169245241 ≤ (83466311590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83466311590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G007082P06LogValue.lo = N3.frac (374252198751) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G007082P06LogValue.hi = N3.frac (11695381211) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374252198751 : Int) * (1099511627776 : Int) = (374252198751 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P06LogValue.lo) = N3.frac (374252198751) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (11695381211 : Int) * (34359738368 : Int) = (11695381211 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P06LogValue.hi) = N3.frac (11695381211) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G007082P06AtanValue.lo = N3.frac (415465323733) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G007082P06AtanValue.hi = N3.frac (830930647467) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374252198751 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-725259429025 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P06LogValue.lo) - (1 : Rat)) = N3.frac (-725259429025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220194459014945413073850282803200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7024359973807670619009 : Int) * (-725259429025 : Int) * (220194459014945413073850282803200 : Int) = (-203779332154792605932309426053449 : Int) * 5006642345846226205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P06LogValue.lo) - (1 : Rat))) = N3.frac (-203779332154792605932309426053449) (220194459014945413073850282803200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150336513817826299549319168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83466311590000000 : Int) * (415465323733 : Int) * (2150336513817826299549319168 : Int) = (270916860668271874730234375 : Int) * 1001328469169245241 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G007082Y * q11EdgeS001G007082P06AtanValue.lo) = N3.frac (270916860668271874730234375) (2150336513817826299549319168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220194459014945413073850282803200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150336513817826299549319168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220194459014945413073850282803200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-203779332154792605932309426053449 : Int) * 2150336513817826299549319168 + (270916860668271874730234375 : Int) * 220194459014945413073850282803200) * (220194459014945413073850282803200 : Int) = (-176037445622361565959933426053449 : Int) * 220194459014945413073850282803200 * 2150336513817826299549319168 := rfl
  have hBridge57 : ((q11EdgeS001G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P06AtanValue.lo)) = N3.frac (-176037445622361565959933426053449) (220194459014945413073850282803200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((11695381211 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-22664357157 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P06LogValue.hi) - (1 : Rat)) = N3.frac (-22664357157) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172026921105426103963945533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7024359973807670619009 : Int) * (-22664357157 : Int) * (172026921105426103963945533440000 : Int) = (-159202603245712212135435249397413 : Int) * 5006642345846226205000 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS001G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P06LogValue.hi) - (1 : Rat))) = N3.frac (-159202603245712212135435249397413) (172026921105426103963945533440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (83466311590000000 : Int) * (830930647467 : Int) * (4300673027635652599098638336 : Int) = (541833721337195830019765625 : Int) * 1001328469169245241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G007082Y * q11EdgeS001G007082P06AtanValue.hi) = N3.frac (541833721337195830019765625) (4300673027635652599098638336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172026921105426103963945533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172026921105426103963945533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-159202603245712212135435249397413 : Int) * 4300673027635652599098638336 + (541833721337195830019765625 : Int) * 172026921105426103963945533440000) * (172026921105426103963945533440000 : Int) = (-137529254392224378934644624397413 : Int) * 172026921105426103963945533440000 * 4300673027635652599098638336 := rfl
  have hBridge77 : ((q11EdgeS001G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P06AtanValue.hi)) = N3.frac (-137529254392224378934644624397413) (172026921105426103963945533440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220194459014945413073850282803200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-879019477837 : Int) * 220194459014945413073850282803200 ≤ (-176037445622361565959933426053449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146163605407355432163407063678976 rfl
  have hInt80 : (-176037445622361565959933426053449 : Int) * 1099511627776 < ((-879019477837 : Int)+1) * 220194459014945413073850282803200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74030853607589980910443219124223 rfl
  have hBridge81 : (rdn ((q11EdgeS001G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P06AtanValue.lo))) = N3.frac (-879019477837) 1099511627776 := root129_rdn_cert (-879019477837 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172026921105426103963945533440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-879019477834 : Int)-1) * 172026921105426103963945533440000 < (-137529254392224378934644624397413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40170451704070779521640549056511 rfl
  have hInt84 : (-137529254392224378934644624397413 : Int) * 1099511627776 ≤ (-879019477834 : Int) * 172026921105426103963945533440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131856469401355324442304984383488 rfl
  have hBridge85 : (rup ((q11EdgeS001G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P06AtanValue.hi))) = N3.frac (-879019477834) 1099511627776 := root129_rup_cert (-879019477834 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G007082P06.g.lo = N3.frac (-879019477837) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-879019477837 : Int) * 1099511627776 = (-879019477837 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P06AtanValue.lo))) = q11EdgeS001G007082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G007082P06.g.hi = N3.frac (-439509738917) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-879019477834 : Int) * 549755813888 = (-439509738917 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P06AtanValue.hi))) = q11EdgeS001G007082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G007082P06.l.lo = N3.frac (374252198751) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374252198751 : Int) * 1099511627776 = (374252198751 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P06LogValue.lo) = q11EdgeS001G007082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G007082P06.l.hi = N3.frac (11695381211) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (11695381211 : Int) * 34359738368 = (11695381211 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P06LogValue.hi) = q11EdgeS001G007082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G007082P06.a.lo = N3.frac (415465323733) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (415465323733 : Int) * 274877906944 = (415465323733 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G007082P06AtanValue.lo = q11EdgeS001G007082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G007082P06.a.hi = N3.frac (830930647467) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (830930647467 : Int) * 549755813888 = (830930647467 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G007082P06AtanValue.hi = q11EdgeS001G007082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G007082P06_exact : edge (q11EdgeS001G007082X - pinnedEdge 6) q11EdgeS001G007082Y = q11EdgeS001G007082P06 := by
  rw [q11EdgeS001G007082P06U_exact]
  exact q11EdgeS001G007082P06AtU_exact

end Li2Lean.P0.Q11Data
end
