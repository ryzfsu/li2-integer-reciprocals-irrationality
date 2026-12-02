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
def q11EdgeS001G007082P04U : Rat := ((8276020560269227170259 : Rat) / 5006642345846226205000)
def q11EdgeS001G007082P04LogArgument : Rat := ((68666681943259947001023192319285668574127081 : Rat) / 25066467579220602928519400240028702025000000)
def q11EdgeS001G007082P04AtanArgument : Rat := ((8276020560269227170259 : Rat) / 417331557950000000000)
theorem q11EdgeS001G007082P04U_exact : q11EdgeS001G007082X - pinnedEdge 4 = q11EdgeS001G007082P04U := by
  have hBridge1 : q11EdgeS001G007082X = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031002319653896824009 : Int) * 32 - (24 : Int) * 5006642345846226205000) * (5006642345846226205000 : Int) = (8276020560269227170259 : Int) * 5006642345846226205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G007082X - pinnedEdge 4) = N3.frac (8276020560269227170259) (5006642345846226205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G007082P04U = N3.frac (8276020560269227170259) (5006642345846226205000) := rfl
  have hInt9 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8276020560269227170259 : Int) * 5006642345846226205000 = (8276020560269227170259 : Int) * 5006642345846226205000 := rfl
  have hBridge12 : (q11EdgeS001G007082X - pinnedEdge 4) = q11EdgeS001G007082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G007082P04LogArgument_exact : q11EdgeS001G007082P04U ^ 2 + q11EdgeS001G007082Y ^ 2 = q11EdgeS001G007082P04LogArgument := by
  have hBridge1 : q11EdgeS001G007082P04U = N3.frac (8276020560269227170259) (5006642345846226205000) := rfl
  have hInt2 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8276020560269227170259 : Int) * (8276020560269227170259 : Int) * (25066467579220602928519400240028702025000000 : Int) = (68492516313998972792820692319285668574127081 : Int) * 5006642345846226205000 * 5006642345846226205000 := rfl
  have hBridge6 : (q11EdgeS001G007082P04U * q11EdgeS001G007082P04U) = N3.frac (68492516313998972792820692319285668574127081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P04U ^ 2) = (q11EdgeS001G007082P04U * q11EdgeS001G007082P04U) := pow_two q11EdgeS001G007082P04U
  have hBridge8 : (q11EdgeS001G007082P04U ^ 2) = N3.frac (68492516313998972792820692319285668574127081) (25066467579220602928519400240028702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68492516313998972792820692319285668574127081 : Int) * 1002658703168824117140776009601148081 + (6966625170438968328100000000000000 : Int) * 25066467579220602928519400240028702025000000) * (25066467579220602928519400240028702025000000 : Int) = (68666681943259947001023192319285668574127081 : Int) * 25066467579220602928519400240028702025000000 * 1002658703168824117140776009601148081 := rfl
  have hBridge21 : ((q11EdgeS001G007082P04U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = N3.frac (68666681943259947001023192319285668574127081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G007082P04LogArgument = N3.frac (68666681943259947001023192319285668574127081) (25066467579220602928519400240028702025000000) := rfl
  have hInt23 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68666681943259947001023192319285668574127081 : Int) * 25066467579220602928519400240028702025000000 = (68666681943259947001023192319285668574127081 : Int) * 25066467579220602928519400240028702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G007082P04U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = q11EdgeS001G007082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G007082P04AtanArgument_exact : q11EdgeS001G007082P04U / q11EdgeS001G007082Y = q11EdgeS001G007082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G007082P04U = N3.frac (8276020560269227170259) (5006642345846226205000) := rfl
  have hBridge2 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83466311590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8276020560269227170259 : Int) * 1001328469169245241 * (417331557950000000000 : Int) = (8276020560269227170259 : Int) * 5006642345846226205000 * (83466311590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G007082P04U / q11EdgeS001G007082Y) = N3.frac (8276020560269227170259) (417331557950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G007082P04AtanArgument = N3.frac (8276020560269227170259) (417331557950000000000) := rfl
  have hInt10 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8276020560269227170259 : Int) * 417331557950000000000 = (8276020560269227170259 : Int) * 417331557950000000000 := rfl
  have hBridge13 : (q11EdgeS001G007082P04U / q11EdgeS001G007082Y) = q11EdgeS001G007082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G007082P04LogK : Int := 2
def q11EdgeS001G007082P04LogDown : Rat := ((752996159099 : Rat) / 1099511627776)
def q11EdgeS001G007082P04LogUp : Rat := ((188249039775 : Rat) / 274877906944)
def q11EdgeS001G007082P04LogY : Rat := ((-346515468677 : Rat) / 1852507786875)
theorem q11EdgeS001G007082P04LogK_exact : logRed q11EdgeS001G007082P04LogArgument = q11EdgeS001G007082P04LogK := by
  have hBridge1 : q11EdgeS001G007082P04LogArgument = N3.frac (68666681943259947001023192319285668574127081) (25066467579220602928519400240028702025000000) := rfl
  have hInt2 : (25066467579220602928519400240028702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10638993894472006804771302246731628025447321 : Int) * 68666681943259947001023192319285668574127081 + (-29144290380731370140269959869133237862480885 : Int) * 25066467579220602928519400240028702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G007082P04LogArgument.num = (68666681943259947001023192319285668574127081 : Int) ∧ q11EdgeS001G007082P04LogArgument.den = (25066467579220602928519400240028702025000000 : Nat) := N3.canonical hInt2 (10638993894472006804771302246731628025447321) (-29144290380731370140269959869133237862480885) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68666681943259947001023192319285668574127081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68666681943259947001023192319285668574127081 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68666681943259947001023192319285668574127081 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (68666681943259947001023192319285668574127081 : Int) * 1 * (50132935158441205857038800480057404050000000 : Int) = (68666681943259947001023192319285668574127081 : Int) * 25066467579220602928519400240028702025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G007082P04LogArgument / pow2z (1 : Int)) = N3.frac (68666681943259947001023192319285668574127081) (50132935158441205857038800480057404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50132935158441205857038800480057404050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50132935158441205857038800480057404049999999 rfl
  have hInt41 : (4 : Int) * 50132935158441205857038800480057404050000000 < (68666681943259947001023192319285668574127081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5468305196015017574914375037627389522381242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G007082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G007082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G007082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68666681943259947001023192319285668574127081 : Int) - (Nat.log2 25066467579220602928519400240028702025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G007082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G007082P04LogDown_exact : rdn (q11EdgeS001G007082P04LogArgument / pow2z q11EdgeS001G007082P04LogK) = q11EdgeS001G007082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G007082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P04LogArgument = N3.frac (68666681943259947001023192319285668574127081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100265870316882411714077600960114808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68666681943259947001023192319285668574127081 : Int) * 1 * (100265870316882411714077600960114808100000000 : Int) = (68666681943259947001023192319285668574127081 : Int) * 25066467579220602928519400240028702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P04LogArgument / pow2z q11EdgeS001G007082P04LogK) = N3.frac (68666681943259947001023192319285668574127081) (100265870316882411714077600960114808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100265870316882411714077600960114808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752996159099 : Int) * 100265870316882411714077600960114808100000000 ≤ (68666681943259947001023192319285668574127081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79721162270101213910840978113461846693401856 rfl
  have hInt18 : (68666681943259947001023192319285668574127081 : Int) * 1099511627776 < ((752996159099 : Int)+1) * 100265870316882411714077600960114808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20544708046781197803236622846652961406598143 rfl
  have hBridge19 : (rdn (q11EdgeS001G007082P04LogArgument / pow2z q11EdgeS001G007082P04LogK)) = N3.frac (752996159099) 1099511627776 := root129_rdn_cert (752996159099 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P04LogDown = N3.frac (752996159099) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752996159099 : Int) * 1099511627776 = (752996159099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G007082P04LogArgument / pow2z q11EdgeS001G007082P04LogK)) = q11EdgeS001G007082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P04LogUp_exact : rup (q11EdgeS001G007082P04LogArgument / pow2z q11EdgeS001G007082P04LogK) = q11EdgeS001G007082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G007082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P04LogArgument = N3.frac (68666681943259947001023192319285668574127081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100265870316882411714077600960114808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68666681943259947001023192319285668574127081 : Int) * 1 * (100265870316882411714077600960114808100000000 : Int) = (68666681943259947001023192319285668574127081 : Int) * 25066467579220602928519400240028702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P04LogArgument / pow2z q11EdgeS001G007082P04LogK) = N3.frac (68666681943259947001023192319285668574127081) (100265870316882411714077600960114808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100265870316882411714077600960114808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752996159100 : Int)-1) * 100265870316882411714077600960114808100000000 < (68666681943259947001023192319285668574127081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79721162270101213910840978113461846693401855 rfl
  have hInt18 : (68666681943259947001023192319285668574127081 : Int) * 1099511627776 ≤ (752996159100 : Int) * 100265870316882411714077600960114808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20544708046781197803236622846652961406598144 rfl
  have hBridge19 : (rup (q11EdgeS001G007082P04LogArgument / pow2z q11EdgeS001G007082P04LogK)) = N3.frac (752996159100) 1099511627776 := root129_rup_cert (752996159100 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P04LogUp = N3.frac (188249039775) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752996159100 : Int) * 274877906944 = (188249039775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G007082P04LogArgument / pow2z q11EdgeS001G007082P04LogK)) = q11EdgeS001G007082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P04LogY_exact : logCoordinate q11EdgeS001G007082P04LogDown = q11EdgeS001G007082P04LogY := by
  have hBridge1 : q11EdgeS001G007082P04LogDown = N3.frac (752996159099) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((752996159099 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-346515468677 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G007082P04LogDown - (1 : Rat)) = N3.frac (-346515468677) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((752996159099 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1852507786875 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G007082P04LogDown + (1 : Rat)) = N3.frac (1852507786875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-346515468677 : Int) * 1099511627776 * (1852507786875 : Int) = (-346515468677 : Int) * 1099511627776 * (1852507786875 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G007082P04LogDown - (1 : Rat)) / (q11EdgeS001G007082P04LogDown + (1 : Rat))) = N3.frac (-346515468677) (1852507786875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G007082P04LogDown = ((q11EdgeS001G007082P04LogDown - (1 : Rat)) / (q11EdgeS001G007082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G007082P04LogDown = N3.frac (-346515468677) (1852507786875) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G007082P04LogY = N3.frac (-346515468677) (1852507786875) := rfl
  have hInt23 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-346515468677 : Int) * 1852507786875 = (-346515468677 : Int) * 1852507786875 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G007082P04LogDown = q11EdgeS001G007082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G007082P04LogH0 : Rat := ((1766100602940028093586017308987735477713567343744439754117452554065955865101091951330222090702134166618390072702300157826508 : Rat) / 1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625)
def q11EdgeS001G007082P04LogH1 : Rat := ((173173993875201746175838669017791700481983342729110693460784954845524212097530325155476221380423027 : Rat) / 508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625)
def q11EdgeS001G007082P04LogH2 : Rat := ((30400335315089428172945091438709561119552607010825161209243090632403361888 : Rat) / 148194362726184388069964763504290101754627722000722936225950717926025390625)
def q11EdgeS001G007082P04LogH3 : Rat := ((44391667729446062961562932233522341673550975429229 : Rat) / 302280157039131441571396521160080323974456787109375)
def q11EdgeS001G007082P04LogH4 : Rat := ((1438158993890725309559068 : Rat) / 12583212034919204881640625)
def q11EdgeS001G007082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P04LogP1 : Rat := ((120072970032440968130329 : Rat) / 3431785100432510422265625)
def q11EdgeS001G007082P04LogP2 : Rat := ((14417518132411466787220316627493021853929648241 : Rat) / 11777148975550575645638825499743389245758056640625)
def q11EdgeS001G007082P04LogP3 : Rat := ((1731154222655216325449902339359801943850244723283316208038334413601289 : Rat) / 40416644379868469473626753682988209569443924182015346243441104888916015625)
def q11EdgeS001G007082P04LogP4 : Rat := ((207864829098413429155098706628308873883728916484663141948562147473959433620696266997994394081 : Rat) / 138701237992311973426693647450584048385946465482318326329765161060393790926807560026645660400390625)
def q11EdgeS001G007082P04LogP5 : Rat := ((24958947395132259022735206565577680551499981085134415628041579712038731753583009183882961700409206554142721794182649 : Rat) / 475992841953559875970143002309707247013606960657819858263108728979120858237606131973398589956568685011006891727447509765625)
def q11EdgeS001G007082P04LogP6 : Rat := ((2996894942616986300681157401676868164371192856606518900653259647448715321180748808114969500755156926493865581892205174050378691078262461521 : Rat) / 1633505142928753539380933885197747467047203555932621761855688829212575915652810431095371059752928506069121271110876847387771704234182834625244140625)
theorem q11EdgeS001G007082P04LogH6_exact : hsum (q11EdgeS001G007082P04LogY ^ 2) 6 0 = q11EdgeS001G007082P04LogH6 := by
  have hBridge1 : q11EdgeS001G007082P04LogY = N3.frac (-346515468677) (1852507786875) := rfl
  have hInt2 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346515468677 : Int) * (-346515468677 : Int) * (3431785100432510422265625 : Int) = (120072970032440968130329 : Int) * 1852507786875 * 1852507786875 := rfl
  have hBridge6 : (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) = N3.frac (120072970032440968130329) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P04LogY ^ 2) = (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) := pow_two q11EdgeS001G007082P04LogY
  have hBridge8 : (q11EdgeS001G007082P04LogY ^ 2) = N3.frac (120072970032440968130329) (3431785100432510422265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G007082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G007082P04LogH5_exact : hsum (q11EdgeS001G007082P04LogY ^ 2) 5 1 = q11EdgeS001G007082P04LogH5 := by
  have hBridge1 : q11EdgeS001G007082P04LogY = N3.frac (-346515468677) (1852507786875) := rfl
  have hInt2 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346515468677 : Int) * (-346515468677 : Int) * (3431785100432510422265625 : Int) = (120072970032440968130329 : Int) * 1852507786875 * 1852507786875 := rfl
  have hBridge6 : (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) = N3.frac (120072970032440968130329) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P04LogY ^ 2) = (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) := pow_two q11EdgeS001G007082P04LogY
  have hBridge8 : (q11EdgeS001G007082P04LogY ^ 2) = N3.frac (120072970032440968130329) (3431785100432510422265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120072970032440968130329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3431785100432510422265625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH6)) = q11EdgeS001G007082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P04LogY ^ 2) 5 0 q11EdgeS001G007082P04LogH6 q11EdgeS001G007082P04LogH5 q11EdgeS001G007082P04LogH6_exact hBridge32
theorem q11EdgeS001G007082P04LogH4_exact : hsum (q11EdgeS001G007082P04LogY ^ 2) 4 2 = q11EdgeS001G007082P04LogH4 := by
  have hBridge1 : q11EdgeS001G007082P04LogY = N3.frac (-346515468677) (1852507786875) := rfl
  have hInt2 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346515468677 : Int) * (-346515468677 : Int) * (3431785100432510422265625 : Int) = (120072970032440968130329 : Int) * 1852507786875 * 1852507786875 := rfl
  have hBridge6 : (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) = N3.frac (120072970032440968130329) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P04LogY ^ 2) = (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) := pow_two q11EdgeS001G007082P04LogY
  have hBridge8 : (q11EdgeS001G007082P04LogY ^ 2) = N3.frac (120072970032440968130329) (3431785100432510422265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P04LogH4 = N3.frac (1438158993890725309559068) (12583212034919204881640625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37749636104757614644921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120072970032440968130329 : Int) * (1 : Int) * (37749636104757614644921875 : Int) = (120072970032440968130329 : Int) * 3431785100432510422265625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH5) = N3.frac (120072970032440968130329) (37749636104757614644921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37749636104757614644921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12583212034919204881640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37749636104757614644921875 + (120072970032440968130329 : Int) * 9) * (12583212034919204881640625 : Int) = (1438158993890725309559068 : Int) * 9 * 37749636104757614644921875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH5)) = N3.frac (1438158993890725309559068) (12583212034919204881640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12583212034919204881640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12583212034919204881640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1438158993890725309559068 : Int) * 12583212034919204881640625 = (1438158993890725309559068 : Int) * 12583212034919204881640625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH5)) = q11EdgeS001G007082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P04LogY ^ 2) 4 1 q11EdgeS001G007082P04LogH5 q11EdgeS001G007082P04LogH4 q11EdgeS001G007082P04LogH5_exact hBridge32
theorem q11EdgeS001G007082P04LogH3_exact : hsum (q11EdgeS001G007082P04LogY ^ 2) 3 3 = q11EdgeS001G007082P04LogH3 := by
  have hBridge1 : q11EdgeS001G007082P04LogY = N3.frac (-346515468677) (1852507786875) := rfl
  have hInt2 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346515468677 : Int) * (-346515468677 : Int) * (3431785100432510422265625 : Int) = (120072970032440968130329 : Int) * 1852507786875 * 1852507786875 := rfl
  have hBridge6 : (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) = N3.frac (120072970032440968130329) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P04LogY ^ 2) = (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) := pow_two q11EdgeS001G007082P04LogY
  have hBridge8 : (q11EdgeS001G007082P04LogY ^ 2) = N3.frac (120072970032440968130329) (3431785100432510422265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P04LogH3 = N3.frac (44391667729446062961562932233522341673550975429229) (302280157039131441571396521160080323974456787109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P04LogH4 = N3.frac (1438158993890725309559068) (12583212034919204881640625) := rfl
  have hInt19 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12583212034919204881640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43182879577018777367342360165725760567779541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120072970032440968130329 : Int) * (1438158993890725309559068 : Int) * (43182879577018777367342360165725760567779541015625 : Int) = (172684021775326513460081723970940157967347773372 : Int) * 3431785100432510422265625 * 12583212034919204881640625 := rfl
  have hBridge23 : ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH4) = N3.frac (172684021775326513460081723970940157967347773372) (43182879577018777367342360165725760567779541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43182879577018777367342360165725760567779541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (302280157039131441571396521160080323974456787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43182879577018777367342360165725760567779541015625 + (172684021775326513460081723970940157967347773372 : Int) * 7) * (302280157039131441571396521160080323974456787109375 : Int) = (44391667729446062961562932233522341673550975429229 : Int) * 7 * 43182879577018777367342360165725760567779541015625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH4)) = N3.frac (44391667729446062961562932233522341673550975429229) (302280157039131441571396521160080323974456787109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (302280157039131441571396521160080323974456787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (302280157039131441571396521160080323974456787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44391667729446062961562932233522341673550975429229 : Int) * 302280157039131441571396521160080323974456787109375 = (44391667729446062961562932233522341673550975429229 : Int) * 302280157039131441571396521160080323974456787109375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH4)) = q11EdgeS001G007082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P04LogY ^ 2) 3 2 q11EdgeS001G007082P04LogH4 q11EdgeS001G007082P04LogH3 q11EdgeS001G007082P04LogH4_exact hBridge32
theorem q11EdgeS001G007082P04LogH2_exact : hsum (q11EdgeS001G007082P04LogY ^ 2) 2 4 = q11EdgeS001G007082P04LogH2 := by
  have hBridge1 : q11EdgeS001G007082P04LogY = N3.frac (-346515468677) (1852507786875) := rfl
  have hInt2 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346515468677 : Int) * (-346515468677 : Int) * (3431785100432510422265625 : Int) = (120072970032440968130329 : Int) * 1852507786875 * 1852507786875 := rfl
  have hBridge6 : (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) = N3.frac (120072970032440968130329) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P04LogY ^ 2) = (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) := pow_two q11EdgeS001G007082P04LogY
  have hBridge8 : (q11EdgeS001G007082P04LogY ^ 2) = N3.frac (120072970032440968130329) (3431785100432510422265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P04LogH2 = N3.frac (30400335315089428172945091438709561119552607010825161209243090632403361888) (148194362726184388069964763504290101754627722000722936225950717926025390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P04LogH3 = N3.frac (44391667729446062961562932233522341673550975429229) (302280157039131441571396521160080323974456787109375) := rfl
  have hInt19 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (302280157039131441571396521160080323974456787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148194362726184388069964763504290101754627722000722936225950717926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120072970032440968130329 : Int) * (44391667729446062961562932233522341673550975429229 : Int) * (148194362726184388069964763504290101754627722000722936225950717926025390625 : Int) = (761462769852550558952138737851540768627062610680573964052947047198283763 : Int) * 3431785100432510422265625 * 302280157039131441571396521160080323974456787109375 := rfl
  have hBridge23 : ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH3) = N3.frac (761462769852550558952138737851540768627062610680573964052947047198283763) (148194362726184388069964763504290101754627722000722936225950717926025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148194362726184388069964763504290101754627722000722936225950717926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (148194362726184388069964763504290101754627722000722936225950717926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148194362726184388069964763504290101754627722000722936225950717926025390625 + (761462769852550558952138737851540768627062610680573964052947047198283763 : Int) * 5) * (148194362726184388069964763504290101754627722000722936225950717926025390625 : Int) = (30400335315089428172945091438709561119552607010825161209243090632403361888 : Int) * 5 * 148194362726184388069964763504290101754627722000722936225950717926025390625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH3)) = N3.frac (30400335315089428172945091438709561119552607010825161209243090632403361888) (148194362726184388069964763504290101754627722000722936225950717926025390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148194362726184388069964763504290101754627722000722936225950717926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148194362726184388069964763504290101754627722000722936225950717926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30400335315089428172945091438709561119552607010825161209243090632403361888 : Int) * 148194362726184388069964763504290101754627722000722936225950717926025390625 = (30400335315089428172945091438709561119552607010825161209243090632403361888 : Int) * 148194362726184388069964763504290101754627722000722936225950717926025390625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH3)) = q11EdgeS001G007082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P04LogY ^ 2) 2 3 q11EdgeS001G007082P04LogH3 q11EdgeS001G007082P04LogH2 q11EdgeS001G007082P04LogH3_exact hBridge32
theorem q11EdgeS001G007082P04LogH1_exact : hsum (q11EdgeS001G007082P04LogY ^ 2) 1 5 = q11EdgeS001G007082P04LogH1 := by
  have hBridge1 : q11EdgeS001G007082P04LogY = N3.frac (-346515468677) (1852507786875) := rfl
  have hInt2 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346515468677 : Int) * (-346515468677 : Int) * (3431785100432510422265625 : Int) = (120072970032440968130329 : Int) * 1852507786875 * 1852507786875 := rfl
  have hBridge6 : (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) = N3.frac (120072970032440968130329) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P04LogY ^ 2) = (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) := pow_two q11EdgeS001G007082P04LogY
  have hBridge8 : (q11EdgeS001G007082P04LogY ^ 2) = N3.frac (120072970032440968130329) (3431785100432510422265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P04LogH1 = N3.frac (173173993875201746175838669017791700481983342729110693460784954845524212097530325155476221380423027) (508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P04LogH2 = N3.frac (30400335315089428172945091438709561119552607010825161209243090632403361888) (148194362726184388069964763504290101754627722000722936225950717926025390625) := rfl
  have hInt19 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148194362726184388069964763504290101754627722000722936225950717926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120072970032440968130329 : Int) * (30400335315089428172945091438709561119552607010825161209243090632403361888 : Int) * (508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625 : Int) = (3650258551264889765435322133744530232493218250721627946627535771709578742543307345131525335501152 : Int) * 3431785100432510422265625 * 148194362726184388069964763504290101754627722000722936225950717926025390625 := rfl
  have hBridge23 : ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH2) = N3.frac (3650258551264889765435322133744530232493218250721627946627535771709578742543307345131525335501152) (508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625 + (3650258551264889765435322133744530232493218250721627946627535771709578742543307345131525335501152 : Int) * 3) * (508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625 : Int) = (173173993875201746175838669017791700481983342729110693460784954845524212097530325155476221380423027 : Int) * 3 * 508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH2)) = N3.frac (173173993875201746175838669017791700481983342729110693460784954845524212097530325155476221380423027) (508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173173993875201746175838669017791700481983342729110693460784954845524212097530325155476221380423027 : Int) * 508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625 = (173173993875201746175838669017791700481983342729110693460784954845524212097530325155476221380423027 : Int) * 508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH2)) = q11EdgeS001G007082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P04LogY ^ 2) 1 4 q11EdgeS001G007082P04LogH2 q11EdgeS001G007082P04LogH1 q11EdgeS001G007082P04LogH2_exact hBridge32
theorem q11EdgeS001G007082P04LogH0_exact : hsum (q11EdgeS001G007082P04LogY ^ 2) 0 6 = q11EdgeS001G007082P04LogH0 := by
  have hBridge1 : q11EdgeS001G007082P04LogY = N3.frac (-346515468677) (1852507786875) := rfl
  have hInt2 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346515468677 : Int) * (-346515468677 : Int) * (3431785100432510422265625 : Int) = (120072970032440968130329 : Int) * 1852507786875 * 1852507786875 := rfl
  have hBridge6 : (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) = N3.frac (120072970032440968130329) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P04LogY ^ 2) = (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) := pow_two q11EdgeS001G007082P04LogY
  have hBridge8 : (q11EdgeS001G007082P04LogY ^ 2) = N3.frac (120072970032440968130329) (3431785100432510422265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P04LogH0 = N3.frac (1766100602940028093586017308987735477713567343744439754117452554065955865101091951330222090702134166618390072702300157826508) (1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P04LogH1 = N3.frac (173173993875201746175838669017791700481983342729110693460784954845524212097530325155476221380423027) (508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625) := rfl
  have hInt19 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120072970032440968130329 : Int) * (173173993875201746175838669017791700481983342729110693460784954845524212097530325155476221380423027 : Int) * (1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625 : Int) = (20793515776975215028826300518808905330341821332433607152720547809179384896536134094427260861382321578031469701659288685883 : Int) * 3431785100432510422265625 * 508571205971810569231210040652141510748470373435167196542472257221443900064961053431034088134765625 := rfl
  have hBridge23 : ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH1) = N3.frac (20793515776975215028826300518808905330341821332433607152720547809179384896536134094427260861382321578031469701659288685883) (1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625 + (20793515776975215028826300518808905330341821332433607152720547809179384896536134094427260861382321578031469701659288685883 : Int) * 1) * (1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625 : Int) = (1766100602940028093586017308987735477713567343744439754117452554065955865101091951330222090702134166618390072702300157826508 : Int) * 1 * 1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH1)) = N3.frac (1766100602940028093586017308987735477713567343744439754117452554065955865101091951330222090702134166618390072702300157826508) (1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1766100602940028093586017308987735477713567343744439754117452554065955865101091951330222090702134166618390072702300157826508 : Int) * 1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625 = (1766100602940028093586017308987735477713567343744439754117452554065955865101091951330222090702134166618390072702300157826508 : Int) * 1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P04LogY ^ 2) * q11EdgeS001G007082P04LogH1)) = q11EdgeS001G007082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P04LogY ^ 2) 0 5 q11EdgeS001G007082P04LogH1 q11EdgeS001G007082P04LogH0 q11EdgeS001G007082P04LogH1_exact hBridge32
theorem q11EdgeS001G007082P04LogP0_exact : (q11EdgeS001G007082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P04LogP0 := by
  have hBridge1 : q11EdgeS001G007082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G007082P04LogP1_exact : (q11EdgeS001G007082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P04LogP1 := by
  have hBridge1 : q11EdgeS001G007082P04LogP1 = N3.frac (120072970032440968130329) (3431785100432510422265625) := rfl
  have hBridge2 : q11EdgeS001G007082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P04LogY = N3.frac (-346515468677) (1852507786875) := rfl
  have hInt4 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346515468677 : Int) * (-346515468677 : Int) * (3431785100432510422265625 : Int) = (120072970032440968130329 : Int) * 1852507786875 * 1852507786875 := rfl
  have hBridge8 : (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) = N3.frac (120072970032440968130329) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P04LogY ^ 2) = (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) := pow_two q11EdgeS001G007082P04LogY
  have hBridge10 : (q11EdgeS001G007082P04LogY ^ 2) = N3.frac (120072970032440968130329) (3431785100432510422265625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120072970032440968130329 : Int) * (3431785100432510422265625 : Int) = (120072970032440968130329 : Int) * 1 * 3431785100432510422265625 := rfl
  have hBridge15 : (q11EdgeS001G007082P04LogP0 * (q11EdgeS001G007082P04LogY ^ 2)) = N3.frac (120072970032440968130329) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120072970032440968130329 : Int) * 3431785100432510422265625 = (120072970032440968130329 : Int) * 3431785100432510422265625 := rfl
  have hBridge19 : (q11EdgeS001G007082P04LogP0 * (q11EdgeS001G007082P04LogY ^ 2)) = q11EdgeS001G007082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P04LogY ^ 2) 0 q11EdgeS001G007082P04LogP0 q11EdgeS001G007082P04LogP1 q11EdgeS001G007082P04LogP0_exact hBridge19
theorem q11EdgeS001G007082P04LogP2_exact : (q11EdgeS001G007082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P04LogP2 := by
  have hBridge1 : q11EdgeS001G007082P04LogP2 = N3.frac (14417518132411466787220316627493021853929648241) (11777148975550575645638825499743389245758056640625) := rfl
  have hBridge2 : q11EdgeS001G007082P04LogP1 = N3.frac (120072970032440968130329) (3431785100432510422265625) := rfl
  have hBridge3 : q11EdgeS001G007082P04LogY = N3.frac (-346515468677) (1852507786875) := rfl
  have hInt4 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346515468677 : Int) * (-346515468677 : Int) * (3431785100432510422265625 : Int) = (120072970032440968130329 : Int) * 1852507786875 * 1852507786875 := rfl
  have hBridge8 : (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) = N3.frac (120072970032440968130329) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P04LogY ^ 2) = (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) := pow_two q11EdgeS001G007082P04LogY
  have hBridge10 : (q11EdgeS001G007082P04LogY ^ 2) = N3.frac (120072970032440968130329) (3431785100432510422265625) := hBridge9.trans hBridge8
  have hInt11 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11777148975550575645638825499743389245758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120072970032440968130329 : Int) * (120072970032440968130329 : Int) * (11777148975550575645638825499743389245758056640625 : Int) = (14417518132411466787220316627493021853929648241 : Int) * 3431785100432510422265625 * 3431785100432510422265625 := rfl
  have hBridge15 : (q11EdgeS001G007082P04LogP1 * (q11EdgeS001G007082P04LogY ^ 2)) = N3.frac (14417518132411466787220316627493021853929648241) (11777148975550575645638825499743389245758056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11777148975550575645638825499743389245758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11777148975550575645638825499743389245758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14417518132411466787220316627493021853929648241 : Int) * 11777148975550575645638825499743389245758056640625 = (14417518132411466787220316627493021853929648241 : Int) * 11777148975550575645638825499743389245758056640625 := rfl
  have hBridge19 : (q11EdgeS001G007082P04LogP1 * (q11EdgeS001G007082P04LogY ^ 2)) = q11EdgeS001G007082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P04LogY ^ 2) 1 q11EdgeS001G007082P04LogP1 q11EdgeS001G007082P04LogP2 q11EdgeS001G007082P04LogP1_exact hBridge19
theorem q11EdgeS001G007082P04LogP3_exact : (q11EdgeS001G007082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P04LogP3 := by
  have hBridge1 : q11EdgeS001G007082P04LogP3 = N3.frac (1731154222655216325449902339359801943850244723283316208038334413601289) (40416644379868469473626753682988209569443924182015346243441104888916015625) := rfl
  have hBridge2 : q11EdgeS001G007082P04LogP2 = N3.frac (14417518132411466787220316627493021853929648241) (11777148975550575645638825499743389245758056640625) := rfl
  have hBridge3 : q11EdgeS001G007082P04LogY = N3.frac (-346515468677) (1852507786875) := rfl
  have hInt4 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346515468677 : Int) * (-346515468677 : Int) * (3431785100432510422265625 : Int) = (120072970032440968130329 : Int) * 1852507786875 * 1852507786875 := rfl
  have hBridge8 : (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) = N3.frac (120072970032440968130329) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P04LogY ^ 2) = (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) := pow_two q11EdgeS001G007082P04LogY
  have hBridge10 : (q11EdgeS001G007082P04LogY ^ 2) = N3.frac (120072970032440968130329) (3431785100432510422265625) := hBridge9.trans hBridge8
  have hInt11 : (11777148975550575645638825499743389245758056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40416644379868469473626753682988209569443924182015346243441104888916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14417518132411466787220316627493021853929648241 : Int) * (120072970032440968130329 : Int) * (40416644379868469473626753682988209569443924182015346243441104888916015625 : Int) = (1731154222655216325449902339359801943850244723283316208038334413601289 : Int) * 11777148975550575645638825499743389245758056640625 * 3431785100432510422265625 := rfl
  have hBridge15 : (q11EdgeS001G007082P04LogP2 * (q11EdgeS001G007082P04LogY ^ 2)) = N3.frac (1731154222655216325449902339359801943850244723283316208038334413601289) (40416644379868469473626753682988209569443924182015346243441104888916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40416644379868469473626753682988209569443924182015346243441104888916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40416644379868469473626753682988209569443924182015346243441104888916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1731154222655216325449902339359801943850244723283316208038334413601289 : Int) * 40416644379868469473626753682988209569443924182015346243441104888916015625 = (1731154222655216325449902339359801943850244723283316208038334413601289 : Int) * 40416644379868469473626753682988209569443924182015346243441104888916015625 := rfl
  have hBridge19 : (q11EdgeS001G007082P04LogP2 * (q11EdgeS001G007082P04LogY ^ 2)) = q11EdgeS001G007082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P04LogY ^ 2) 2 q11EdgeS001G007082P04LogP2 q11EdgeS001G007082P04LogP3 q11EdgeS001G007082P04LogP2_exact hBridge19
theorem q11EdgeS001G007082P04LogP4_exact : (q11EdgeS001G007082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P04LogP4 := by
  have hBridge1 : q11EdgeS001G007082P04LogP4 = N3.frac (207864829098413429155098706628308873883728916484663141948562147473959433620696266997994394081) (138701237992311973426693647450584048385946465482318326329765161060393790926807560026645660400390625) := rfl
  have hBridge2 : q11EdgeS001G007082P04LogP3 = N3.frac (1731154222655216325449902339359801943850244723283316208038334413601289) (40416644379868469473626753682988209569443924182015346243441104888916015625) := rfl
  have hBridge3 : q11EdgeS001G007082P04LogY = N3.frac (-346515468677) (1852507786875) := rfl
  have hInt4 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346515468677 : Int) * (-346515468677 : Int) * (3431785100432510422265625 : Int) = (120072970032440968130329 : Int) * 1852507786875 * 1852507786875 := rfl
  have hBridge8 : (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) = N3.frac (120072970032440968130329) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P04LogY ^ 2) = (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) := pow_two q11EdgeS001G007082P04LogY
  have hBridge10 : (q11EdgeS001G007082P04LogY ^ 2) = N3.frac (120072970032440968130329) (3431785100432510422265625) := hBridge9.trans hBridge8
  have hInt11 : (40416644379868469473626753682988209569443924182015346243441104888916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138701237992311973426693647450584048385946465482318326329765161060393790926807560026645660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1731154222655216325449902339359801943850244723283316208038334413601289 : Int) * (120072970032440968130329 : Int) * (138701237992311973426693647450584048385946465482318326329765161060393790926807560026645660400390625 : Int) = (207864829098413429155098706628308873883728916484663141948562147473959433620696266997994394081 : Int) * 40416644379868469473626753682988209569443924182015346243441104888916015625 * 3431785100432510422265625 := rfl
  have hBridge15 : (q11EdgeS001G007082P04LogP3 * (q11EdgeS001G007082P04LogY ^ 2)) = N3.frac (207864829098413429155098706628308873883728916484663141948562147473959433620696266997994394081) (138701237992311973426693647450584048385946465482318326329765161060393790926807560026645660400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138701237992311973426693647450584048385946465482318326329765161060393790926807560026645660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138701237992311973426693647450584048385946465482318326329765161060393790926807560026645660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (207864829098413429155098706628308873883728916484663141948562147473959433620696266997994394081 : Int) * 138701237992311973426693647450584048385946465482318326329765161060393790926807560026645660400390625 = (207864829098413429155098706628308873883728916484663141948562147473959433620696266997994394081 : Int) * 138701237992311973426693647450584048385946465482318326329765161060393790926807560026645660400390625 := rfl
  have hBridge19 : (q11EdgeS001G007082P04LogP3 * (q11EdgeS001G007082P04LogY ^ 2)) = q11EdgeS001G007082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P04LogY ^ 2) 3 q11EdgeS001G007082P04LogP3 q11EdgeS001G007082P04LogP4 q11EdgeS001G007082P04LogP3_exact hBridge19
theorem q11EdgeS001G007082P04LogP5_exact : (q11EdgeS001G007082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P04LogP5 := by
  have hBridge1 : q11EdgeS001G007082P04LogP5 = N3.frac (24958947395132259022735206565577680551499981085134415628041579712038731753583009183882961700409206554142721794182649) (475992841953559875970143002309707247013606960657819858263108728979120858237606131973398589956568685011006891727447509765625) := rfl
  have hBridge2 : q11EdgeS001G007082P04LogP4 = N3.frac (207864829098413429155098706628308873883728916484663141948562147473959433620696266997994394081) (138701237992311973426693647450584048385946465482318326329765161060393790926807560026645660400390625) := rfl
  have hBridge3 : q11EdgeS001G007082P04LogY = N3.frac (-346515468677) (1852507786875) := rfl
  have hInt4 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346515468677 : Int) * (-346515468677 : Int) * (3431785100432510422265625 : Int) = (120072970032440968130329 : Int) * 1852507786875 * 1852507786875 := rfl
  have hBridge8 : (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) = N3.frac (120072970032440968130329) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P04LogY ^ 2) = (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) := pow_two q11EdgeS001G007082P04LogY
  have hBridge10 : (q11EdgeS001G007082P04LogY ^ 2) = N3.frac (120072970032440968130329) (3431785100432510422265625) := hBridge9.trans hBridge8
  have hInt11 : (138701237992311973426693647450584048385946465482318326329765161060393790926807560026645660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (475992841953559875970143002309707247013606960657819858263108728979120858237606131973398589956568685011006891727447509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (207864829098413429155098706628308873883728916484663141948562147473959433620696266997994394081 : Int) * (120072970032440968130329 : Int) * (475992841953559875970143002309707247013606960657819858263108728979120858237606131973398589956568685011006891727447509765625 : Int) = (24958947395132259022735206565577680551499981085134415628041579712038731753583009183882961700409206554142721794182649 : Int) * 138701237992311973426693647450584048385946465482318326329765161060393790926807560026645660400390625 * 3431785100432510422265625 := rfl
  have hBridge15 : (q11EdgeS001G007082P04LogP4 * (q11EdgeS001G007082P04LogY ^ 2)) = N3.frac (24958947395132259022735206565577680551499981085134415628041579712038731753583009183882961700409206554142721794182649) (475992841953559875970143002309707247013606960657819858263108728979120858237606131973398589956568685011006891727447509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (475992841953559875970143002309707247013606960657819858263108728979120858237606131973398589956568685011006891727447509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (475992841953559875970143002309707247013606960657819858263108728979120858237606131973398589956568685011006891727447509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24958947395132259022735206565577680551499981085134415628041579712038731753583009183882961700409206554142721794182649 : Int) * 475992841953559875970143002309707247013606960657819858263108728979120858237606131973398589956568685011006891727447509765625 = (24958947395132259022735206565577680551499981085134415628041579712038731753583009183882961700409206554142721794182649 : Int) * 475992841953559875970143002309707247013606960657819858263108728979120858237606131973398589956568685011006891727447509765625 := rfl
  have hBridge19 : (q11EdgeS001G007082P04LogP4 * (q11EdgeS001G007082P04LogY ^ 2)) = q11EdgeS001G007082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P04LogY ^ 2) 4 q11EdgeS001G007082P04LogP4 q11EdgeS001G007082P04LogP5 q11EdgeS001G007082P04LogP4_exact hBridge19
theorem q11EdgeS001G007082P04LogP6_exact : (q11EdgeS001G007082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P04LogP6 := by
  have hBridge1 : q11EdgeS001G007082P04LogP6 = N3.frac (2996894942616986300681157401676868164371192856606518900653259647448715321180748808114969500755156926493865581892205174050378691078262461521) (1633505142928753539380933885197747467047203555932621761855688829212575915652810431095371059752928506069121271110876847387771704234182834625244140625) := rfl
  have hBridge2 : q11EdgeS001G007082P04LogP5 = N3.frac (24958947395132259022735206565577680551499981085134415628041579712038731753583009183882961700409206554142721794182649) (475992841953559875970143002309707247013606960657819858263108728979120858237606131973398589956568685011006891727447509765625) := rfl
  have hBridge3 : q11EdgeS001G007082P04LogY = N3.frac (-346515468677) (1852507786875) := rfl
  have hInt4 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346515468677 : Int) * (-346515468677 : Int) * (3431785100432510422265625 : Int) = (120072970032440968130329 : Int) * 1852507786875 * 1852507786875 := rfl
  have hBridge8 : (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) = N3.frac (120072970032440968130329) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P04LogY ^ 2) = (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) := pow_two q11EdgeS001G007082P04LogY
  have hBridge10 : (q11EdgeS001G007082P04LogY ^ 2) = N3.frac (120072970032440968130329) (3431785100432510422265625) := hBridge9.trans hBridge8
  have hInt11 : (475992841953559875970143002309707247013606960657819858263108728979120858237606131973398589956568685011006891727447509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1633505142928753539380933885197747467047203555932621761855688829212575915652810431095371059752928506069121271110876847387771704234182834625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24958947395132259022735206565577680551499981085134415628041579712038731753583009183882961700409206554142721794182649 : Int) * (120072970032440968130329 : Int) * (1633505142928753539380933885197747467047203555932621761855688829212575915652810431095371059752928506069121271110876847387771704234182834625244140625 : Int) = (2996894942616986300681157401676868164371192856606518900653259647448715321180748808114969500755156926493865581892205174050378691078262461521 : Int) * 475992841953559875970143002309707247013606960657819858263108728979120858237606131973398589956568685011006891727447509765625 * 3431785100432510422265625 := rfl
  have hBridge15 : (q11EdgeS001G007082P04LogP5 * (q11EdgeS001G007082P04LogY ^ 2)) = N3.frac (2996894942616986300681157401676868164371192856606518900653259647448715321180748808114969500755156926493865581892205174050378691078262461521) (1633505142928753539380933885197747467047203555932621761855688829212575915652810431095371059752928506069121271110876847387771704234182834625244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1633505142928753539380933885197747467047203555932621761855688829212575915652810431095371059752928506069121271110876847387771704234182834625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1633505142928753539380933885197747467047203555932621761855688829212575915652810431095371059752928506069121271110876847387771704234182834625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2996894942616986300681157401676868164371192856606518900653259647448715321180748808114969500755156926493865581892205174050378691078262461521 : Int) * 1633505142928753539380933885197747467047203555932621761855688829212575915652810431095371059752928506069121271110876847387771704234182834625244140625 = (2996894942616986300681157401676868164371192856606518900653259647448715321180748808114969500755156926493865581892205174050378691078262461521 : Int) * 1633505142928753539380933885197747467047203555932621761855688829212575915652810431095371059752928506069121271110876847387771704234182834625244140625 := rfl
  have hBridge19 : (q11EdgeS001G007082P04LogP5 * (q11EdgeS001G007082P04LogY ^ 2)) = q11EdgeS001G007082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P04LogY ^ 2) 5 q11EdgeS001G007082P04LogP5 q11EdgeS001G007082P04LogP6 q11EdgeS001G007082P04LogP5_exact hBridge19
def q11EdgeS001G007082P04LogPositive : QI := ⟨((69250891459 : Rat) / 68719476736), ((554007132455 : Rat) / 549755813888)⟩
theorem q11EdgeS001G007082P04LogPositive_exact : logPos q11EdgeS001G007082P04LogArgument q11EdgeS001G007082P04LogK = q11EdgeS001G007082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G007082P04LogArgument q11EdgeS001G007082P04LogK q11EdgeS001G007082P04LogDown q11EdgeS001G007082P04LogUp q11EdgeS001G007082P04LogY q11EdgeS001G007082P04LogH0 q11EdgeS001G007082P04LogP6 q11EdgeS001G007082P04LogPositive
    q11EdgeS001G007082P04LogDown_exact q11EdgeS001G007082P04LogUp_exact q11EdgeS001G007082P04LogY_exact q11EdgeS001G007082P04LogH0_exact q11EdgeS001G007082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P04LogDown = N3.frac (752996159099) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082P04LogUp = N3.frac (188249039775) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G007082P04LogY = N3.frac (-346515468677) (1852507786875) := rfl
  have hBridge7 : q11EdgeS001G007082P04LogH0 = N3.frac (1766100602940028093586017308987735477713567343744439754117452554065955865101091951330222090702134166618390072702300157826508) (1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625) := rfl
  have hBridge8 : q11EdgeS001G007082P04LogP6 = N3.frac (2996894942616986300681157401676868164371192856606518900653259647448715321180748808114969500755156926493865581892205174050378691078262461521) (1633505142928753539380933885197747467047203555932621761855688829212575915652810431095371059752928506069121271110876847387771704234182834625244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (752996159099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752996159098 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G007082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1852507786875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852507786874 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-346515468677 : Int) * 1 < (0 : Int) * 1852507786875 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346515468676 rfl
  have hBridge16 : q11EdgeS001G007082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G007082P04LogY) = N3.frac (346515468677) (1852507786875) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-346515468677) (1852507786875))
  have hInt18 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3233194969457679810324580058215420546812528606897481219242531687588219650315293944279889260259858409141787660701083950698375701904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-346515468677 : Int) * (1766100602940028093586017308987735477713567343744439754117452554065955865101091951330222090702134166618390072702300157826508 : Int) * (3233194969457679810324580058215420546812528606897481219242531687588219650315293944279889260259858409141787660701083950698375701904296875 : Int) = (-611981178158496118972505605437719483504817276479206505510799712277475378565501865499664381354148824749906244249641643085183489274289916 : Int) * 1852507786875 * 1745307087163052878557191008468926572383225522412006146964732006256776480204555817235794829840751845040358603000640869140625 := rfl
  have hBridge22 : (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogH0) = N3.frac (-611981178158496118972505605437719483504817276479206505510799712277475378565501865499664381354148824749906244249641643085183489274289916) (3233194969457679810324580058215420546812528606897481219242531687588219650315293944279889260259858409141787660701083950698375701904296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3233194969457679810324580058215420546812528606897481219242531687588219650315293944279889260259858409141787660701083950698375701904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3233194969457679810324580058215420546812528606897481219242531687588219650315293944279889260259858409141787660701083950698375701904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-611981178158496118972505605437719483504817276479206505510799712277475378565501865499664381354148824749906244249641643085183489274289916 : Int) * (3233194969457679810324580058215420546812528606897481219242531687588219650315293944279889260259858409141787660701083950698375701904296875 : Int) = (-1223962356316992237945011210875438967009634552958413011021599424554950757131003730999328762708297649499812488499283286170366978548579832 : Int) * 1 * 3233194969457679810324580058215420546812528606897481219242531687588219650315293944279889260259858409141787660701083950698375701904296875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogH0)) = N3.frac (-1223962356316992237945011210875438967009634552958413011021599424554950757131003730999328762708297649499812488499283286170366978548579832) (3233194969457679810324580058215420546812528606897481219242531687588219650315293944279889260259858409141787660701083950698375701904296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1633505142928753539380933885197747467047203555932621761855688829212575915652810431095371059752928506069121271110876847387771704234182834625244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3026080997175875775040896989238374481914752050558371416671745406133248858423914522582400523959820971078207851721597341294998084748613109695725142955780029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346515468677 : Int) * (2996894942616986300681157401676868164371192856606518900653259647448715321180748808114969500755156926493865581892205174050378691078262461521 : Int) * (3026080997175875775040896989238374481914752050558371416671745406133248858423914522582400523959820971078207851721597341294998084748613109695725142955780029296875 : Int) = (1038470455616656028881819701384867517686624565704562352633323068203463376840497758273767797453733907808704670474816800379111330548317915340764993277717 : Int) * 1852507786875 * 1633505142928753539380933885197747467047203555932621761855688829212575915652810431095371059752928506069121271110876847387771704234182834625244140625 := rfl
  have hBridge32 : ((-q11EdgeS001G007082P04LogY) * q11EdgeS001G007082P04LogP6) = N3.frac (1038470455616656028881819701384867517686624565704562352633323068203463376840497758273767797453733907808704670474816800379111330548317915340764993277717) (3026080997175875775040896989238374481914752050558371416671745406133248858423914522582400523959820971078207851721597341294998084748613109695725142955780029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1852507786875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-346515468677 : Int) * (-346515468677 : Int) * (3431785100432510422265625 : Int) = (120072970032440968130329 : Int) * 1852507786875 * 1852507786875 := rfl
  have hBridge37 : (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) = N3.frac (120072970032440968130329) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G007082P04LogY ^ 2) = (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogY) := pow_two q11EdgeS001G007082P04LogY
  have hBridge39 : (q11EdgeS001G007082P04LogY ^ 2) = N3.frac (120072970032440968130329) (3431785100432510422265625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3431785100432510422265625 - (120072970032440968130329 : Int) * 1) * (3431785100432510422265625 : Int) = (3311712130400069454135296 : Int) * 1 * 3431785100432510422265625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G007082P04LogY ^ 2)) = N3.frac (3311712130400069454135296) (3431785100432510422265625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3026080997175875775040896989238374481914752050558371416671745406133248858423914522582400523959820971078207851721597341294998084748613109695725142955780029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3431785100432510422265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2920203000082221898923253636461610617877497196236647323264114204759552643433619761634063560056159938542348664103696025000000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3311712130400069454135296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1038470455616656028881819701384867517686624565704562352633323068203463376840497758273767797453733907808704670474816800379111330548317915340764993277717 : Int) * 3431785100432510422265625 * (2920203000082221898923253636461610617877497196236647323264114204759552643433619761634063560056159938542348664103696025000000000000000000000000000000000000000000 : Int) = (1038470455616656028881819701384867517686624565704562352633323068203463376840497758273767797453733907808704670474816800379111330548317915340764993277717 : Int) * 3026080997175875775040896989238374481914752050558371416671745406133248858423914522582400523959820971078207851721597341294998084748613109695725142955780029296875 * (3311712130400069454135296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G007082P04LogY) * q11EdgeS001G007082P04LogP6) / ((1 : Rat) - (q11EdgeS001G007082P04LogY ^ 2))) = N3.frac (1038470455616656028881819701384867517686624565704562352633323068203463376840497758273767797453733907808704670474816800379111330548317915340764993277717) (2920203000082221898923253636461610617877497196236647323264114204759552643433619761634063560056159938542348664103696025000000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2920203000082221898923253636461610617877497196236647323264114204759552643433619761634063560056159938542348664103696025000000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1460101500041110949461626818230805308938748598118323661632057102379776321716809880817031780028079969271174332051848012500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1038470455616656028881819701384867517686624565704562352633323068203463376840497758273767797453733907808704670474816800379111330548317915340764993277717 : Int) * (1460101500041110949461626818230805308938748598118323661632057102379776321716809880817031780028079969271174332051848012500000000000000000000000000000000000000000 : Int) = (1038470455616656028881819701384867517686624565704562352633323068203463376840497758273767797453733907808704670474816800379111330548317915340764993277717 : Int) * 1 * 2920203000082221898923253636461610617877497196236647323264114204759552643433619761634063560056159938542348664103696025000000000000000000000000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G007082P04LogY) * q11EdgeS001G007082P04LogP6) / ((1 : Rat) - (q11EdgeS001G007082P04LogY ^ 2)))) = N3.frac (1038470455616656028881819701384867517686624565704562352633323068203463376840497758273767797453733907808704670474816800379111330548317915340764993277717) (1460101500041110949461626818230805308938748598118323661632057102379776321716809880817031780028079969271174332051848012500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G007082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G007082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G007082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G007082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((188249039775 : Int) * 1099511627776 - (752996159099 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G007082P04LogUp - q11EdgeS001G007082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752996159099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (752996159099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (752996159099 : Int) = (1 : Int) * 1099511627776 * (752996159099 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G007082P04LogUp - q11EdgeS001G007082P04LogDown) / q11EdgeS001G007082P04LogDown) = N3.frac (1) (752996159099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3233194969457679810324580058215420546812528606897481219242531687588219650315293944279889260259858409141787660701083950698375701904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1460101500041110949461626818230805308938748598118323661632057102379776321716809880817031780028079969271174332051848012500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3212223300090444088815579000107771679665246915860312055590525625235507907776981737797469916061775932396583530514065627500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1223962356316992237945011210875438967009634552958413011021599424554950757131003730999328762708297649499812488499283286170366978548579832 : Int) * 1460101500041110949461626818230805308938748598118323661632057102379776321716809880817031780028079969271174332051848012500000000000000000000000000000000000000000 - (1038470455616656028881819701384867517686624565704562352633323068203463376840497758273767797453733907808704670474816800379111330548317915340764993277717 : Int) * 3233194969457679810324580058215420546812528606897481219242531687588219650315293944279889260259858409141787660701083950698375701904296875) * (3212223300090444088815579000107771679665246915860312055590525625235507907776981737797469916061775932396583530514065627500000000000000000000000000000000000000000 : Int) = (-1216023297055045583744312157507805836577998701578966740441696096034096445448925643000877459828875631623666648300995419828501483897330464250607866727691100696059 : Int) * 3233194969457679810324580058215420546812528606897481219242531687588219650315293944279889260259858409141787660701083950698375701904296875 * 1460101500041110949461626818230805308938748598118323661632057102379776321716809880817031780028079969271174332051848012500000000000000000000000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P04LogY) * q11EdgeS001G007082P04LogP6) / ((1 : Rat) - (q11EdgeS001G007082P04LogY ^ 2))))) = N3.frac (-1216023297055045583744312157507805836577998701578966740441696096034096445448925643000877459828875631623666648300995419828501483897330464250607866727691100696059) (3212223300090444088815579000107771679665246915860312055590525625235507907776981737797469916061775932396583530514065627500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G007082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3212223300090444088815579000107771679665246915860312055590525625235507907776981737797469916061775932396583530514065627500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3212223300090444088815579000107771679665246915860312055590525625235507907776981737797469916061775932396583530514065627500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1216023297055045583744312157507805836577998701578966740441696096034096445448925643000877459828875631623666648300995419828501483897330464250607866727691100696059 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3212223300090444088815579000107771679665246915860312055590525625235507907776981737797469916061775932396583530514065627500000000000000000000000000000000000000000) * (3212223300090444088815579000107771679665246915860312055590525625235507907776981737797469916061775932396583530514065627500000000000000000000000000000000000000000 : Int) = (3237063750518263285847345209269593459640367164918671392629670845100986190590031995761418586679963067499378668424198938939378893824933064084392133272308899303941 : Int) * 3212223300090444088815579000107771679665246915860312055590525625235507907776981737797469916061775932396583530514065627500000000000000000000000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P04LogY) * q11EdgeS001G007082P04LogP6) / ((1 : Rat) - (q11EdgeS001G007082P04LogY ^ 2))))) + ((q11EdgeS001G007082P04LogK : Rat) * L2.lo)) = N3.frac (3237063750518263285847345209269593459640367164918671392629670845100986190590031995761418586679963067499378668424198938939378893824933064084392133272308899303941) (3212223300090444088815579000107771679665246915860312055590525625235507907776981737797469916061775932396583530514065627500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3233194969457679810324580058215420546812528606897481219242531687588219650315293944279889260259858409141787660701083950698375701904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1460101500041110949461626818230805308938748598118323661632057102379776321716809880817031780028079969271174332051848012500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1223962356316992237945011210875438967009634552958413011021599424554950757131003730999328762708297649499812488499283286170366978548579832 : Int) * 1460101500041110949461626818230805308938748598118323661632057102379776321716809880817031780028079969271174332051848012500000000000000000000000000000000000000000 + (1038470455616656028881819701384867517686624565704562352633323068203463376840497758273767797453733907808704670474816800379111330548317915340764993277717 : Int) * 3233194969457679810324580058215420546812528606897481219242531687588219650315293944279889260259858409141787660701083950698375701904296875) * (16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000 : Int) = (-6080116462428877895155128152138995752422908118789093256708108722237374726768433924513436617121486614136187269713474348696537811146203049190045196141625651370521 : Int) * 3233194969457679810324580058215420546812528606897481219242531687588219650315293944279889260259858409141787660701083950698375701904296875 * 1460101500041110949461626818230805308938748598118323661632057102379776321716809880817031780028079969271174332051848012500000000000000000000000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P04LogY) * q11EdgeS001G007082P04LogP6) / ((1 : Rat) - (q11EdgeS001G007082P04LogY ^ 2))))) = N3.frac (-6080116462428877895155128152138995752422908118789093256708108722237374726768433924513436617121486614136187269713474348696537811146203049190045196141625651370521) (16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752996159099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6080116462428877895155128152138995752422908118789093256708108722237374726768433924513436617121486614136187269713474348696537811146203049190045196141625651370521 : Int) * 752996159099 + (1 : Int) * 16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000) * (16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000 : Int) = (-6080116462407548282372414623345830612718635723466551820686826231058232255871125622413516626983668035228051245144353736196537811146203049190045196141625651370521 : Int) * 16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000 * 752996159099 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P04LogY) * q11EdgeS001G007082P04LogP6) / ((1 : Rat) - (q11EdgeS001G007082P04LogY ^ 2))))) + ((q11EdgeS001G007082P04LogUp - q11EdgeS001G007082P04LogDown) / q11EdgeS001G007082P04LogDown)) = N3.frac (-6080116462407548282372414623345830612718635723466551820686826231058232255871125622413516626983668035228051245144353736196537811146203049190045196141625651370521) (16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G007082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6080116462407548282372414623345830612718635723466551820686826231058232255871125622413516626983668035228051245144353736196537811146203049190045196141625651370521 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000) * (16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000 : Int) = (16185318775458996065617994443542070309261349399022716561466660943775784044879567827650318684638295277765150037642235816966829912770255248759954803858374348629479 : Int) * 16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P04LogY) * q11EdgeS001G007082P04LogP6) / ((1 : Rat) - (q11EdgeS001G007082P04LogY ^ 2))))) + ((q11EdgeS001G007082P04LogUp - q11EdgeS001G007082P04LogDown) / q11EdgeS001G007082P04LogDown)) + ((q11EdgeS001G007082P04LogK : Rat) * L2.hi)) = N3.frac (16185318775458996065617994443542070309261349399022716561466660943775784044879567827650318684638295277765150037642235816966829912770255248759954803858374348629479) (16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3212223300090444088815579000107771679665246915860312055590525625235507907776981737797469916061775932396583530514065627500000000000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108014263344 : Int) * 3212223300090444088815579000107771679665246915860312055590525625235507907776981737797469916061775932396583530514065627500000000000000000000000000000000000000000 ≤ (3237063750518263285847345209269593459640367164918671392629670845100986190590031995761418586679963067499378668424198938939378893824933064084392133272308899303941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 873173395739839216957334577309355063199013284395572500998570571344344694154692667197370579014756562797176337204910175870428065673317489725487339567042281865216 rfl
  have hInt115 : (3237063750518263285847345209269593459640367164918671392629670845100986190590031995761418586679963067499378668424198938939378893824933064084392133272308899303941 : Int) * 1099511627776 < ((1108014263344 : Int)+1) * 3212223300090444088815579000107771679665246915860312055590525625235507907776981737797469916061775932396583530514065627500000000000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2339049904350604871858244422798416616466233631464739554591955053891163213622289070600099337047019369599407193309155451629571934326682510274512660432957718134783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P04LogY) * q11EdgeS001G007082P04LogP6) / ((1 : Rat) - (q11EdgeS001G007082P04LogY ^ 2))))) + ((q11EdgeS001G007082P04LogK : Rat) * L2.lo))) = N3.frac (1108014263344) 1099511627776 := root129_rdn_cert (1108014263344 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108014264910 : Int)-1) * 16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000 < (16185318775458996065617994443542070309261349399022716561466660943775784044879567827650318684638295277765150037642235816966829912770255248759954803858374348629479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11998204228630406657315709761502082567031252087246959495152158552338137481297069445646286803951281205090390544266779401051438079065711874511985430762169988808703 rfl
  have hInt119 : (16185318775458996065617994443542070309261349399022716561466660943775784044879567827650318684638295277765150037642235816966829912770255248759954803858374348629479 : Int) * 1099511627776 ≤ (1108014264910 : Int) * 16061116500452220444077895000538858398326234579301560277952628126177539538884908688987349580308879661982917652570328137500000000000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4062912271821813786762185239036775831294982492054600782800469573839402057587839243341062776357598456892527108303548736448561920934288125488014569237830011191296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P04LogY) * q11EdgeS001G007082P04LogP6) / ((1 : Rat) - (q11EdgeS001G007082P04LogY ^ 2))))) + ((q11EdgeS001G007082P04LogUp - q11EdgeS001G007082P04LogDown) / q11EdgeS001G007082P04LogDown)) + ((q11EdgeS001G007082P04LogK : Rat) * L2.hi))) = N3.frac (1108014264910) 1099511627776 := root129_rup_cert (1108014264910 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G007082P04LogPositive.lo = N3.frac (69250891459) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G007082P04LogPositive.hi = N3.frac (554007132455) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108014263344 : Int) * 68719476736 = (69250891459 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P04LogY) * q11EdgeS001G007082P04LogP6) / ((1 : Rat) - (q11EdgeS001G007082P04LogY ^ 2))))) + ((q11EdgeS001G007082P04LogK : Rat) * L2.lo))) = q11EdgeS001G007082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108014264910 : Int) * 549755813888 = (554007132455 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G007082P04LogY * q11EdgeS001G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P04LogY) * q11EdgeS001G007082P04LogP6) / ((1 : Rat) - (q11EdgeS001G007082P04LogY ^ 2))))) + ((q11EdgeS001G007082P04LogUp - q11EdgeS001G007082P04LogDown) / q11EdgeS001G007082P04LogDown)) + ((q11EdgeS001G007082P04LogK : Rat) * L2.hi))) = q11EdgeS001G007082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G007082P04LogValue : QI := ⟨((69250891459 : Rat) / 68719476736), ((554007132455 : Rat) / 549755813888)⟩
theorem q11EdgeS001G007082P04LogValue_exact : logI q11EdgeS001G007082P04LogArgument = q11EdgeS001G007082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G007082P04LogArgument q11EdgeS001G007082P04LogK q11EdgeS001G007082P04LogPositive q11EdgeS001G007082P04LogValue q11EdgeS001G007082P04LogK_exact q11EdgeS001G007082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P04LogArgument = N3.frac (68666681943259947001023192319285668574127081) (25066467579220602928519400240028702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25066467579220602928519400240028702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25066467579220602928519400240028702024999999 rfl
  have hInt7 : (0 : Int) * 25066467579220602928519400240028702025000000 < (68666681943259947001023192319285668574127081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68666681943259947001023192319285668574127080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G007082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P04LogPositive.lo = N3.frac (69250891459) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G007082P04LogPositive.hi = N3.frac (554007132455) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G007082P04LogValue.lo = N3.frac (69250891459) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G007082P04LogValue.hi = N3.frac (554007132455) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (69250891459 : Int) * 68719476736 = (69250891459 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G007082P04LogPositive.lo = q11EdgeS001G007082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554007132455 : Int) * 549755813888 = (554007132455 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G007082P04LogPositive.hi = q11EdgeS001G007082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G007082P04AtanMagnitude : Rat := ((8276020560269227170259 : Rat) / 417331557950000000000)
def q11EdgeS001G007082P04AtanReduced : Rat := ((417331557950000000000 : Rat) / 8276020560269227170259)
def q11EdgeS001G007082P04AtanRatio : Rat := ((417331557950000000000 : Rat) / 8276020560269227170259)
def q11EdgeS001G007082P04AtanDown : Rat := ((27722315167 : Rat) / 549755813888)
def q11EdgeS001G007082P04AtanUp : Rat := ((55444630335 : Rat) / 1099511627776)
def q11EdgeS001G007082P04AtanIndex : Nat := 0
theorem q11EdgeS001G007082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G007082P04AtanArgument = q11EdgeS001G007082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G007082P04AtanArgument = N3.frac (8276020560269227170259) (417331557950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (0 : Int) * 417331557950000000000 ≤ (8276020560269227170259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8276020560269227170259 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G007082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G007082P04AtanMagnitude = N3.frac (8276020560269227170259) (417331557950000000000) := rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8276020560269227170259 : Int) * 417331557950000000000 = (8276020560269227170259 : Int) * 417331557950000000000 := rfl
  have hBridge11 : q11EdgeS001G007082P04AtanArgument = q11EdgeS001G007082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G007082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G007082P04AtanMagnitude = q11EdgeS001G007082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G007082P04AtanMagnitude = N3.frac (8276020560269227170259) (417331557950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (1 : Int) * 417331557950000000000 < (8276020560269227170259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7858689002319227170258 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G007082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8276020560269227170259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8276020560269227170259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 417331557950000000000 * (8276020560269227170259 : Int) = (417331557950000000000 : Int) * 1 * (8276020560269227170259 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G007082P04AtanMagnitude) = N3.frac (417331557950000000000) (8276020560269227170259) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G007082P04AtanReduced = N3.frac (417331557950000000000) (8276020560269227170259) := rfl
  have hInt14 : (8276020560269227170259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8276020560269227170259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (417331557950000000000 : Int) * 8276020560269227170259 = (417331557950000000000 : Int) * 8276020560269227170259 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G007082P04AtanMagnitude) = q11EdgeS001G007082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G007082P04AtanIndex_exact : atIdx q11EdgeS001G007082P04AtanReduced = q11EdgeS001G007082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G007082P04AtanReduced = N3.frac (417331557950000000000) (8276020560269227170259) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8276020560269227170259 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8276020560269227170258 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (417331557950000000000 : Int) * 8 < (1 : Int) * 8276020560269227170259 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4937368096669227170258 rfl
  have hBridge13 : q11EdgeS001G007082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G007082P04AtanIndex]
theorem q11EdgeS001G007082P04AtanRatio_exact : (q11EdgeS001G007082P04AtanReduced - (q11EdgeS001G007082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G007082P04AtanReduced * ((q11EdgeS001G007082P04AtanIndex : Rat) / 4)) = q11EdgeS001G007082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G007082P04AtanReduced = N3.frac (417331557950000000000) (8276020560269227170259) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G007082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G007082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G007082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G007082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8276020560269227170259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8276020560269227170259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((417331557950000000000 : Int) * 1 - (0 : Int) * 8276020560269227170259) * (8276020560269227170259 : Int) = (417331557950000000000 : Int) * 8276020560269227170259 * 1 := rfl
  have hBridge16 : (q11EdgeS001G007082P04AtanReduced - ((q11EdgeS001G007082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (417331557950000000000) (8276020560269227170259) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8276020560269227170259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (417331557950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8276020560269227170259 * 1 := rfl
  have hBridge22 : (q11EdgeS001G007082P04AtanReduced * ((q11EdgeS001G007082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G007082P04AtanReduced * ((q11EdgeS001G007082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8276020560269227170259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8276020560269227170259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (417331557950000000000 : Int) * 1 * (8276020560269227170259 : Int) = (417331557950000000000 : Int) * 8276020560269227170259 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P04AtanReduced - ((q11EdgeS001G007082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P04AtanReduced * ((q11EdgeS001G007082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (417331557950000000000) (8276020560269227170259) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G007082P04AtanRatio = N3.frac (417331557950000000000) (8276020560269227170259) := rfl
  have hInt35 : (8276020560269227170259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8276020560269227170259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (417331557950000000000 : Int) * 8276020560269227170259 = (417331557950000000000 : Int) * 8276020560269227170259 := rfl
  have hBridge38 : ((q11EdgeS001G007082P04AtanReduced - ((q11EdgeS001G007082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P04AtanReduced * ((q11EdgeS001G007082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G007082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G007082P04AtanDown_exact : rdn q11EdgeS001G007082P04AtanRatio = q11EdgeS001G007082P04AtanDown := by
  have hBridge1 : q11EdgeS001G007082P04AtanRatio = N3.frac (417331557950000000000) (8276020560269227170259) := rfl
  have hInt2 : 0 < (8276020560269227170259 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55444630334 : Int) * 8276020560269227170259 ≤ (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3187705648320865963494 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 < ((55444630334 : Int)+1) * 8276020560269227170259 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5088314911948361206764 rfl
  have hBridge5 : (rdn q11EdgeS001G007082P04AtanRatio) = N3.frac (55444630334) 1099511627776 := root129_rdn_cert (55444630334 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P04AtanDown = N3.frac (27722315167) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55444630334 : Int) * 549755813888 = (27722315167 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G007082P04AtanRatio) = q11EdgeS001G007082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G007082P04AtanUp_exact : rup q11EdgeS001G007082P04AtanRatio = q11EdgeS001G007082P04AtanUp := by
  have hBridge1 : q11EdgeS001G007082P04AtanRatio = N3.frac (417331557950000000000) (8276020560269227170259) := rfl
  have hInt2 : 0 < (8276020560269227170259 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55444630335 : Int)-1) * 8276020560269227170259 < (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3187705648320865963493 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 ≤ (55444630335 : Int) * 8276020560269227170259 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5088314911948361206765 rfl
  have hBridge5 : (rup q11EdgeS001G007082P04AtanRatio) = N3.frac (55444630335) 1099511627776 := root129_rup_cert (55444630335 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P04AtanUp = N3.frac (55444630335) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55444630335 : Int) * 1099511627776 = (55444630335 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G007082P04AtanRatio) = q11EdgeS001G007082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G007082P04AtanH0 : Rat := ((8730393901980579859157160430110421815289296395007421284861904394805137823648722293369762109568965600230852735373582563717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G007082P04AtanH1 : Rat := ((9622296234684373386566848718421238878818940754069968297554650584761556358280141430130095561404987 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G007082P04AtanH2 : Rat := ((19096960359508886469290682133507305664918109424313337730713446465181676037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G007082P04AtanH3 : Rat := ((9025193572947087298771210424466692318827262795455 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G007082P04AtanH4 : Rat := ((3317629263116263926300983 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G007082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P04AtanP1 : Rat := ((768526758218478237889 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G007082P04AtanP2 : Rat := ((590633378097803307764504608155082475176321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G007082P04AtanP3 : Rat := ((453917555365133522723166507363590414440616294913305196657826369 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G007082P04AtanP4 : Rat := ((348847787323222680098611457432083827737063001435011401595830608081150219180039095041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G007082P04AtanP5 : Rat := ((268098859103205474314111306918638969290423312511926407131178492917056172680325927427874679004687878208449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G007082P04AtanP6 : Rat := ((206041147068659056899395855176970066063825685113150508007604735607737824098352155429915916608405195850703870179762179751724161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G007082P04AtanH6_exact : hsum (-q11EdgeS001G007082P04AtanDown ^ 2) 6 0 = q11EdgeS001G007082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G007082P04AtanDown = N3.frac (27722315167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27722315167 : Int) * (27722315167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (768526758218478237889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P04AtanDown ^ 2) = (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) := pow_two q11EdgeS001G007082P04AtanDown
  have hBridge8 : (q11EdgeS001G007082P04AtanDown ^ 2) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P04AtanDown ^ 2)) = N3.frac (-768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G007082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G007082P04AtanH5_exact : hsum (-q11EdgeS001G007082P04AtanDown ^ 2) 5 1 = q11EdgeS001G007082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G007082P04AtanDown = N3.frac (27722315167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27722315167 : Int) * (27722315167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (768526758218478237889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P04AtanDown ^ 2) = (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) := pow_two q11EdgeS001G007082P04AtanDown
  have hBridge8 : (q11EdgeS001G007082P04AtanDown ^ 2) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P04AtanDown ^ 2)) = N3.frac (-768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-768526758218478237889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH6)) = q11EdgeS001G007082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P04AtanDown ^ 2) 5 0 q11EdgeS001G007082P04AtanH6 q11EdgeS001G007082P04AtanH5 q11EdgeS001G007082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_17fcba8b1d878bb0 : q11EdgeS001G007082P04AtanH4 = N3.frac (3317629263116263926300983) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P04AtanH4_exact : hsum (-q11EdgeS001G007082P04AtanDown ^ 2) 4 2 = q11EdgeS001G007082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G007082P04AtanDown = N3.frac (27722315167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27722315167 : Int) * (27722315167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (768526758218478237889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P04AtanDown ^ 2) = (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) := pow_two q11EdgeS001G007082P04AtanDown
  have hBridge8 : (q11EdgeS001G007082P04AtanDown ^ 2) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P04AtanDown ^ 2)) = N3.frac (-768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P04AtanH4 = N3.frac (3317629263116263926300983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_17fcba8b1d878bb0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-768526758218478237889 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-768526758218478237889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH5) = N3.frac (-768526758218478237889) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-768526758218478237889 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317629263116263926300983 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH5)) = N3.frac (3317629263116263926300983) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317629263116263926300983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317629263116263926300983 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH5)) = q11EdgeS001G007082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P04AtanDown ^ 2) 4 1 q11EdgeS001G007082P04AtanH5 q11EdgeS001G007082P04AtanH4 q11EdgeS001G007082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b11a7426d990b966 : q11EdgeS001G007082P04AtanH3 = N3.frac (9025193572947087298771210424466692318827262795455) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P04AtanH3_exact : hsum (-q11EdgeS001G007082P04AtanDown ^ 2) 3 3 = q11EdgeS001G007082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G007082P04AtanDown = N3.frac (27722315167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27722315167 : Int) * (27722315167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (768526758218478237889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P04AtanDown ^ 2) = (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) := pow_two q11EdgeS001G007082P04AtanDown
  have hBridge8 : (q11EdgeS001G007082P04AtanDown ^ 2) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P04AtanDown ^ 2)) = N3.frac (-768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P04AtanH3 = N3.frac (9025193572947087298771210424466692318827262795455) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b11a7426d990b966
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P04AtanH4 = N3.frac (3317629263116263926300983) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_17fcba8b1d878bb0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-768526758218478237889 : Int) * (3317629263116263926300983 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2549686862553501087727068280758409327688544887 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH4) = N3.frac (-2549686862553501087727068280758409327688544887) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2549686862553501087727068280758409327688544887 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9025193572947087298771210424466692318827262795455 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH4)) = N3.frac (9025193572947087298771210424466692318827262795455) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9025193572947087298771210424466692318827262795455 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9025193572947087298771210424466692318827262795455 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH4)) = q11EdgeS001G007082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P04AtanDown ^ 2) 3 2 q11EdgeS001G007082P04AtanH4 q11EdgeS001G007082P04AtanH3 q11EdgeS001G007082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2008d2efc0e56728 : q11EdgeS001G007082P04AtanH2 = N3.frac (19096960359508886469290682133507305664918109424313337730713446465181676037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P04AtanH2_exact : hsum (-q11EdgeS001G007082P04AtanDown ^ 2) 2 4 = q11EdgeS001G007082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G007082P04AtanDown = N3.frac (27722315167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27722315167 : Int) * (27722315167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (768526758218478237889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P04AtanDown ^ 2) = (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) := pow_two q11EdgeS001G007082P04AtanDown
  have hBridge8 : (q11EdgeS001G007082P04AtanDown ^ 2) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P04AtanDown ^ 2)) = N3.frac (-768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P04AtanH2 = N3.frac (19096960359508886469290682133507305664918109424313337730713446465181676037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2008d2efc0e56728
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P04AtanH3 = N3.frac (9025193572947087298771210424466692318827262795455) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b11a7426d990b966
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-768526758218478237889 : Int) * (9025193572947087298771210424466692318827262795455 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-6936102758911269895692223344921777855272929308594760039414136637994495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH3) = N3.frac (-6936102758911269895692223344921777855272929308594760039414136637994495) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-6936102758911269895692223344921777855272929308594760039414136637994495 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19096960359508886469290682133507305664918109424313337730713446465181676037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH3)) = N3.frac (19096960359508886469290682133507305664918109424313337730713446465181676037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19096960359508886469290682133507305664918109424313337730713446465181676037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19096960359508886469290682133507305664918109424313337730713446465181676037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH3)) = q11EdgeS001G007082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P04AtanDown ^ 2) 2 3 q11EdgeS001G007082P04AtanH3 q11EdgeS001G007082P04AtanH2 q11EdgeS001G007082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_25467cc104f0a23f : q11EdgeS001G007082P04AtanH1 = N3.frac (9622296234684373386566848718421238878818940754069968297554650584761556358280141430130095561404987) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P04AtanH1_exact : hsum (-q11EdgeS001G007082P04AtanDown ^ 2) 1 5 = q11EdgeS001G007082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G007082P04AtanDown = N3.frac (27722315167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27722315167 : Int) * (27722315167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (768526758218478237889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P04AtanDown ^ 2) = (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) := pow_two q11EdgeS001G007082P04AtanDown
  have hBridge8 : (q11EdgeS001G007082P04AtanDown ^ 2) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P04AtanDown ^ 2)) = N3.frac (-768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P04AtanH1 = N3.frac (9622296234684373386566848718421238878818940754069968297554650584761556358280141430130095561404987) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_25467cc104f0a23f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P04AtanH2 = N3.frac (19096960359508886469290682133507305664918109424313337730713446465181676037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2008d2efc0e56728
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-768526758218478237889 : Int) * (19096960359508886469290682133507305664918109424313337730713446465181676037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-14676525036920149238815619960920075736230040156336191854853544280099045144232926418815416765893 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH2) = N3.frac (-14676525036920149238815619960920075736230040156336191854853544280099045144232926418815416765893) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-14676525036920149238815619960920075736230040156336191854853544280099045144232926418815416765893 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9622296234684373386566848718421238878818940754069968297554650584761556358280141430130095561404987 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH2)) = N3.frac (9622296234684373386566848718421238878818940754069968297554650584761556358280141430130095561404987) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9622296234684373386566848718421238878818940754069968297554650584761556358280141430130095561404987 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9622296234684373386566848718421238878818940754069968297554650584761556358280141430130095561404987 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH2)) = q11EdgeS001G007082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P04AtanDown ^ 2) 1 4 q11EdgeS001G007082P04AtanH2 q11EdgeS001G007082P04AtanH1 q11EdgeS001G007082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_55fdbb4e42b3324f : q11EdgeS001G007082P04AtanH0 = N3.frac (8730393901980579859157160430110421815289296395007421284861904394805137823648722293369762109568965600230852735373582563717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P04AtanH0_exact : hsum (-q11EdgeS001G007082P04AtanDown ^ 2) 0 6 = q11EdgeS001G007082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G007082P04AtanDown = N3.frac (27722315167) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27722315167 : Int) * (27722315167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (768526758218478237889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P04AtanDown ^ 2) = (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) := pow_two q11EdgeS001G007082P04AtanDown
  have hBridge8 : (q11EdgeS001G007082P04AtanDown ^ 2) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P04AtanDown ^ 2)) = N3.frac (-768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P04AtanH0 = N3.frac (8730393901980579859157160430110421815289296395007421284861904394805137823648722293369762109568965600230852735373582563717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_55fdbb4e42b3324f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P04AtanH1 = N3.frac (9622296234684373386566848718421238878818940754069968297554650584761556358280141430130095561404987) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_25467cc104f0a23f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-768526758218478237889 : Int) * (9622296234684373386566848718421238878818940754069968297554650584761556358280141430130095561404987 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-7394992131859850957839502497425982125186585610996168222309150520393436398499131817465575114313292274425087756856952443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH1) = N3.frac (-7394992131859850957839502497425982125186585610996168222309150520393436398499131817465575114313292274425087756856952443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-7394992131859850957839502497425982125186585610996168222309150520393436398499131817465575114313292274425087756856952443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8730393901980579859157160430110421815289296395007421284861904394805137823648722293369762109568965600230852735373582563717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH1)) = N3.frac (8730393901980579859157160430110421815289296395007421284861904394805137823648722293369762109568965600230852735373582563717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8730393901980579859157160430110421815289296395007421284861904394805137823648722293369762109568965600230852735373582563717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8730393901980579859157160430110421815289296395007421284861904394805137823648722293369762109568965600230852735373582563717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P04AtanDown ^ 2)) * q11EdgeS001G007082P04AtanH1)) = q11EdgeS001G007082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P04AtanDown ^ 2) 0 5 q11EdgeS001G007082P04AtanH1 q11EdgeS001G007082P04AtanH0 q11EdgeS001G007082P04AtanH1_exact hBridge33
theorem q11EdgeS001G007082P04AtanP0_exact : (q11EdgeS001G007082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G007082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ecd683795e547332 : q11EdgeS001G007082P04AtanP1 = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P04AtanP1_exact : (q11EdgeS001G007082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G007082P04AtanP1 = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ecd683795e547332
  have hBridge2 : q11EdgeS001G007082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P04AtanDown = N3.frac (27722315167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27722315167 : Int) * (27722315167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (768526758218478237889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P04AtanDown ^ 2) = (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) := pow_two q11EdgeS001G007082P04AtanDown
  have hBridge10 : (q11EdgeS001G007082P04AtanDown ^ 2) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (768526758218478237889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (768526758218478237889 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P04AtanP0 * (q11EdgeS001G007082P04AtanDown ^ 2)) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (768526758218478237889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (768526758218478237889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P04AtanP0 * (q11EdgeS001G007082P04AtanDown ^ 2)) = q11EdgeS001G007082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P04AtanDown ^ 2) 0 q11EdgeS001G007082P04AtanP0 q11EdgeS001G007082P04AtanP1 q11EdgeS001G007082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bfbc6b6af88aac13 : q11EdgeS001G007082P04AtanP2 = N3.frac (590633378097803307764504608155082475176321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P04AtanP2_exact : (q11EdgeS001G007082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G007082P04AtanP2 = N3.frac (590633378097803307764504608155082475176321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bfbc6b6af88aac13
  have hBridge2 : q11EdgeS001G007082P04AtanP1 = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ecd683795e547332
  have hBridge3 : q11EdgeS001G007082P04AtanDown = N3.frac (27722315167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27722315167 : Int) * (27722315167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (768526758218478237889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P04AtanDown ^ 2) = (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) := pow_two q11EdgeS001G007082P04AtanDown
  have hBridge10 : (q11EdgeS001G007082P04AtanDown ^ 2) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (768526758218478237889 : Int) * (768526758218478237889 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (590633378097803307764504608155082475176321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P04AtanP1 * (q11EdgeS001G007082P04AtanDown ^ 2)) = N3.frac (590633378097803307764504608155082475176321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (590633378097803307764504608155082475176321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (590633378097803307764504608155082475176321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P04AtanP1 * (q11EdgeS001G007082P04AtanDown ^ 2)) = q11EdgeS001G007082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P04AtanDown ^ 2) 1 q11EdgeS001G007082P04AtanP1 q11EdgeS001G007082P04AtanP2 q11EdgeS001G007082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3cd523f76bee746d : q11EdgeS001G007082P04AtanP3 = N3.frac (453917555365133522723166507363590414440616294913305196657826369) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P04AtanP3_exact : (q11EdgeS001G007082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G007082P04AtanP3 = N3.frac (453917555365133522723166507363590414440616294913305196657826369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3cd523f76bee746d
  have hBridge2 : q11EdgeS001G007082P04AtanP2 = N3.frac (590633378097803307764504608155082475176321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bfbc6b6af88aac13
  have hBridge3 : q11EdgeS001G007082P04AtanDown = N3.frac (27722315167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27722315167 : Int) * (27722315167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (768526758218478237889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P04AtanDown ^ 2) = (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) := pow_two q11EdgeS001G007082P04AtanDown
  have hBridge10 : (q11EdgeS001G007082P04AtanDown ^ 2) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (590633378097803307764504608155082475176321 : Int) * (768526758218478237889 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (453917555365133522723166507363590414440616294913305196657826369 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P04AtanP2 * (q11EdgeS001G007082P04AtanDown ^ 2)) = N3.frac (453917555365133522723166507363590414440616294913305196657826369) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (453917555365133522723166507363590414440616294913305196657826369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (453917555365133522723166507363590414440616294913305196657826369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P04AtanP2 * (q11EdgeS001G007082P04AtanDown ^ 2)) = q11EdgeS001G007082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P04AtanDown ^ 2) 2 q11EdgeS001G007082P04AtanP2 q11EdgeS001G007082P04AtanP3 q11EdgeS001G007082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ab16c8717490d0f6 : q11EdgeS001G007082P04AtanP4 = N3.frac (348847787323222680098611457432083827737063001435011401595830608081150219180039095041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P04AtanP4_exact : (q11EdgeS001G007082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G007082P04AtanP4 = N3.frac (348847787323222680098611457432083827737063001435011401595830608081150219180039095041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ab16c8717490d0f6
  have hBridge2 : q11EdgeS001G007082P04AtanP3 = N3.frac (453917555365133522723166507363590414440616294913305196657826369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3cd523f76bee746d
  have hBridge3 : q11EdgeS001G007082P04AtanDown = N3.frac (27722315167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27722315167 : Int) * (27722315167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (768526758218478237889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P04AtanDown ^ 2) = (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) := pow_two q11EdgeS001G007082P04AtanDown
  have hBridge10 : (q11EdgeS001G007082P04AtanDown ^ 2) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (453917555365133522723166507363590414440616294913305196657826369 : Int) * (768526758218478237889 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (348847787323222680098611457432083827737063001435011401595830608081150219180039095041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P04AtanP3 * (q11EdgeS001G007082P04AtanDown ^ 2)) = N3.frac (348847787323222680098611457432083827737063001435011401595830608081150219180039095041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (348847787323222680098611457432083827737063001435011401595830608081150219180039095041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (348847787323222680098611457432083827737063001435011401595830608081150219180039095041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P04AtanP3 * (q11EdgeS001G007082P04AtanDown ^ 2)) = q11EdgeS001G007082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P04AtanDown ^ 2) 3 q11EdgeS001G007082P04AtanP3 q11EdgeS001G007082P04AtanP4 q11EdgeS001G007082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8e38262a4fcce125 : q11EdgeS001G007082P04AtanP5 = N3.frac (268098859103205474314111306918638969290423312511926407131178492917056172680325927427874679004687878208449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P04AtanP5_exact : (q11EdgeS001G007082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G007082P04AtanP5 = N3.frac (268098859103205474314111306918638969290423312511926407131178492917056172680325927427874679004687878208449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e38262a4fcce125
  have hBridge2 : q11EdgeS001G007082P04AtanP4 = N3.frac (348847787323222680098611457432083827737063001435011401595830608081150219180039095041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ab16c8717490d0f6
  have hBridge3 : q11EdgeS001G007082P04AtanDown = N3.frac (27722315167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27722315167 : Int) * (27722315167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (768526758218478237889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P04AtanDown ^ 2) = (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) := pow_two q11EdgeS001G007082P04AtanDown
  have hBridge10 : (q11EdgeS001G007082P04AtanDown ^ 2) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (348847787323222680098611457432083827737063001435011401595830608081150219180039095041 : Int) * (768526758218478237889 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (268098859103205474314111306918638969290423312511926407131178492917056172680325927427874679004687878208449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P04AtanP4 * (q11EdgeS001G007082P04AtanDown ^ 2)) = N3.frac (268098859103205474314111306918638969290423312511926407131178492917056172680325927427874679004687878208449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (268098859103205474314111306918638969290423312511926407131178492917056172680325927427874679004687878208449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (268098859103205474314111306918638969290423312511926407131178492917056172680325927427874679004687878208449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P04AtanP4 * (q11EdgeS001G007082P04AtanDown ^ 2)) = q11EdgeS001G007082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P04AtanDown ^ 2) 4 q11EdgeS001G007082P04AtanP4 q11EdgeS001G007082P04AtanP5 q11EdgeS001G007082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_76b322f964358bf5 : q11EdgeS001G007082P04AtanP6 = N3.frac (206041147068659056899395855176970066063825685113150508007604735607737824098352155429915916608405195850703870179762179751724161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P04AtanP6_exact : (q11EdgeS001G007082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G007082P04AtanP6 = N3.frac (206041147068659056899395855176970066063825685113150508007604735607737824098352155429915916608405195850703870179762179751724161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_76b322f964358bf5
  have hBridge2 : q11EdgeS001G007082P04AtanP5 = N3.frac (268098859103205474314111306918638969290423312511926407131178492917056172680325927427874679004687878208449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e38262a4fcce125
  have hBridge3 : q11EdgeS001G007082P04AtanDown = N3.frac (27722315167) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27722315167 : Int) * (27722315167 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (768526758218478237889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P04AtanDown ^ 2) = (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanDown) := pow_two q11EdgeS001G007082P04AtanDown
  have hBridge10 : (q11EdgeS001G007082P04AtanDown ^ 2) = N3.frac (768526758218478237889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (268098859103205474314111306918638969290423312511926407131178492917056172680325927427874679004687878208449 : Int) * (768526758218478237889 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (206041147068659056899395855176970066063825685113150508007604735607737824098352155429915916608405195850703870179762179751724161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P04AtanP5 * (q11EdgeS001G007082P04AtanDown ^ 2)) = N3.frac (206041147068659056899395855176970066063825685113150508007604735607737824098352155429915916608405195850703870179762179751724161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (206041147068659056899395855176970066063825685113150508007604735607737824098352155429915916608405195850703870179762179751724161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (206041147068659056899395855176970066063825685113150508007604735607737824098352155429915916608405195850703870179762179751724161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P04AtanP5 * (q11EdgeS001G007082P04AtanDown ^ 2)) = q11EdgeS001G007082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P04AtanDown ^ 2) 5 q11EdgeS001G007082P04AtanP5 q11EdgeS001G007082P04AtanP6 q11EdgeS001G007082P04AtanP5_exact hBridge19
def q11EdgeS001G007082P04AtanSeries : QI := ⟨((950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753 : Rat) / (45045 * 2 ^ 507)), ((950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G007082P04AtanShifted : QI := ⟨((950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753 : Rat) / (45045 * 2 ^ 507)), ((950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G007082P04AtanPositive : QI := ⟨((547325748974554495053389609552650695770551173399070695035647304519796605713477874410310894405582134254140230468829901950574256065899413127292178992479665567029203362601221 : Rat) / (859165191650390625 * 2 ^ 507)), ((547325748974881900313548179721858035029532753982541875581797817744421727331749666241771927662333531869814086138671024215574264670232145249541629919309383574865655798212347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G007082P04AtanValue : QI := ⟨((208963889989 : Rat) / 137438953472), ((835855559957 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e73d555456e32852 : q11EdgeS001G007082P04AtanSeries.lo = N3.frac (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_860d5a8dea2e3558 : q11EdgeS001G007082P04AtanSeries.hi = N3.frac (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P04AtanSeries_exact : atser q11EdgeS001G007082P04AtanRatio = q11EdgeS001G007082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G007082P04AtanRatio q11EdgeS001G007082P04AtanDown q11EdgeS001G007082P04AtanUp q11EdgeS001G007082P04AtanH0 q11EdgeS001G007082P04AtanP6 q11EdgeS001G007082P04AtanSeries
    q11EdgeS001G007082P04AtanDown_exact q11EdgeS001G007082P04AtanUp_exact q11EdgeS001G007082P04AtanH0_exact q11EdgeS001G007082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P04AtanDown = N3.frac (27722315167) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G007082P04AtanUp = N3.frac (55444630335) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G007082P04AtanH0 = N3.frac (8730393901980579859157160430110421815289296395007421284861904394805137823648722293369762109568965600230852735373582563717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_55fdbb4e42b3324f
  have hBridge7 : q11EdgeS001G007082P04AtanP6 = N3.frac (206041147068659056899395855176970066063825685113150508007604735607737824098352155429915916608405195850703870179762179751724161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_76b322f964358bf5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (27722315167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27722315167 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G007082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (27722315167 : Int) * (8730393901980579859157160430110421815289296395007421284861904394805137823648722293369762109568965600230852735373582563717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (242026731282760540368967272428302390174762133944072658162885799704610428298062345313655579669285650891781027487190505317258532995739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanH0) = N3.frac (242026731282760540368967272428302390174762133944072658162885799704610428298062345313655579669285650891781027487190505317258532995739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27722315167 : Int) * (206041147068659056899395855176970066063825685113150508007604735607737824098352155429915916608405195850703870179762179751724161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5711937616407564563434037709109452731546186780456458439292975713279415243561326058181899420527898560613573367910020092184203002890649887 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanP6) = N3.frac (5711937616407564563434037709109452731546186780456458439292975713279415243561326058181899420527898560613573367910020092184203002890649887) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5711937616407564563434037709109452731546186780456458439292975713279415243561326058181899420527898560613573367910020092184203002890649887 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5711937616407564563434037709109452731546186780456458439292975713279415243561326058181899420527898560613573367910020092184203002890649887 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanP6) / (13 : Rat)) = N3.frac (5711937616407564563434037709109452731546186780456458439292975713279415243561326058181899420527898560613573367910020092184203002890649887) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((242026731282760540368967272428302390174762133944072658162885799704610428298062345313655579669285650891781027487190505317258532995739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5711937616407564563434037709109452731546186780456458439292975713279415243561326058181899420527898560613573367910020092184203002890649887 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanH0) - ((q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanP6) / (13 : Rat))) = N3.frac (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((242026731282760540368967272428302390174762133944072658162885799704610428298062345313655579669285650891781027487190505317258532995739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5711937616407564563434037709109452731546186780456458439292975713279415243561326058181899420527898560613573367910020092184203002890649887 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (950925184575147934884540643527698197253424717093385427647897469962435389928958817101321031902684199215219379026078617269328309901605827873561953896853056663 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanH0) + ((q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanP6) / (13 : Rat))) = N3.frac (950925184575147934884540643527698197253424717093385427647897469962435389928958817101321031902684199215219379026078617269328309901605827873561953896853056663) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55444630335 : Int) * 549755813888 - (27722315167 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G007082P04AtanUp - q11EdgeS001G007082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((950925184575147934884540643527698197253424717093385427647897469962435389928958817101321031902684199215219379026078617269328309901605827873561953896853056663 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanH0) + ((q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P04AtanUp - q11EdgeS001G007082P04AtanDown)) = N3.frac (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G007082P04AtanSeries.lo = N3.frac (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e73d555456e32852
  have hBridge52 : q11EdgeS001G007082P04AtanSeries.hi = N3.frac (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_860d5a8dea2e3558
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanH0) - ((q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanP6) / (13 : Rat))) = q11EdgeS001G007082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanH0) + ((q11EdgeS001G007082P04AtanDown * q11EdgeS001G007082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P04AtanUp - q11EdgeS001G007082P04AtanDown)) = q11EdgeS001G007082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d83ae84eb199e59f : q11EdgeS001G007082P04AtanShifted.lo = N3.frac (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50b042f24cb8a8a4 : q11EdgeS001G007082P04AtanShifted.hi = N3.frac (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P04AtanShifted_exact : atanS q11EdgeS001G007082P04AtanReduced = q11EdgeS001G007082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G007082P04AtanReduced q11EdgeS001G007082P04AtanRatio q11EdgeS001G007082P04AtanIndex q11EdgeS001G007082P04AtanSeries q11EdgeS001G007082P04AtanShifted
    q11EdgeS001G007082P04AtanIndex_exact q11EdgeS001G007082P04AtanRatio_exact q11EdgeS001G007082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P04AtanSeries.lo = N3.frac (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e73d555456e32852
  have hBridge5 : q11EdgeS001G007082P04AtanSeries.hi = N3.frac (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_860d5a8dea2e3558
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G007082P04AtanSeries.lo) = N3.frac (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G007082P04AtanSeries.hi) = N3.frac (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G007082P04AtanShifted.lo = N3.frac (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d83ae84eb199e59f
  have hBridge17 : q11EdgeS001G007082P04AtanShifted.hi = N3.frac (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50b042f24cb8a8a4
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G007082P04AtanSeries.lo) = q11EdgeS001G007082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G007082P04AtanSeries.hi) = q11EdgeS001G007082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G007082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9d6154a18e6e1feb : q11EdgeS001G007082P04AtanPositive.lo = N3.frac (547325748974554495053389609552650695770551173399070695035647304519796605713477874410310894405582134254140230468829901950574256065899413127292178992479665567029203362601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_699d2bdd9ff21ab6 : q11EdgeS001G007082P04AtanPositive.hi = N3.frac (547325748974881900313548179721858035029532753982541875581797817744421727331749666241771927662333531869814086138671024215574264670232145249541629919309383574865655798212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P04AtanPositive_exact : atanP q11EdgeS001G007082P04AtanMagnitude = q11EdgeS001G007082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G007082P04AtanMagnitude q11EdgeS001G007082P04AtanReduced q11EdgeS001G007082P04AtanShifted q11EdgeS001G007082P04AtanPositive
    q11EdgeS001G007082P04AtanReduced_exact q11EdgeS001G007082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P04AtanMagnitude = N3.frac (8276020560269227170259) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (1 : Int) * 417331557950000000000 < (8276020560269227170259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7858689002319227170258 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G007082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G007082P04AtanShifted.lo = N3.frac (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d83ae84eb199e59f
  have hBridge24 : q11EdgeS001G007082P04AtanShifted.hi = N3.frac (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50b042f24cb8a8a4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (950925184592313360110246682353697226454600641927668338211415978933437675725629333455707792444471209519479022073062797458825839360629931152916634171709238423 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (547325748974554495053389609552650695770551173399070695035647304519796605713477874410310894405582134254140230468829901950574256065899413127292178992479665567029203362601221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P04AtanShifted.hi) = N3.frac (547325748974554495053389609552650695770551173399070695035647304519796605713477874410310894405582134254140230468829901950574256065899413127292178992479665567029203362601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (950925184575147895300812961823275772655543392964877998032823081399178405628637124074973394022694616014656394767741592217264870285166589037035143864649339753 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (547325748974881900313548179721858035029532753982541875581797817744421727331749666241771927662333531869814086138671024215574264670232145249541629919309383574865655798212347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P04AtanShifted.lo) = N3.frac (547325748974881900313548179721858035029532753982541875581797817744421727331749666241771927662333531869814086138671024215574264670232145249541629919309383574865655798212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G007082P04AtanPositive.lo = N3.frac (547325748974554495053389609552650695770551173399070695035647304519796605713477874410310894405582134254140230468829901950574256065899413127292178992479665567029203362601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d6154a18e6e1feb
  have hBridge46 : q11EdgeS001G007082P04AtanPositive.hi = N3.frac (547325748974881900313548179721858035029532753982541875581797817744421727331749666241771927662333531869814086138671024215574264670232145249541629919309383574865655798212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_699d2bdd9ff21ab6
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (547325748974554495053389609552650695770551173399070695035647304519796605713477874410310894405582134254140230468829901950574256065899413127292178992479665567029203362601221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (547325748974554495053389609552650695770551173399070695035647304519796605713477874410310894405582134254140230468829901950574256065899413127292178992479665567029203362601221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P04AtanShifted.hi) = q11EdgeS001G007082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (547325748974881900313548179721858035029532753982541875581797817744421727331749666241771927662333531869814086138671024215574264670232145249541629919309383574865655798212347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (547325748974881900313548179721858035029532753982541875581797817744421727331749666241771927662333531869814086138671024215574264670232145249541629919309383574865655798212347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P04AtanShifted.lo) = q11EdgeS001G007082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G007082P04AtanValue_exact : atanI q11EdgeS001G007082P04AtanArgument = q11EdgeS001G007082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G007082P04AtanArgument q11EdgeS001G007082P04AtanMagnitude q11EdgeS001G007082P04AtanPositive q11EdgeS001G007082P04AtanValue
    q11EdgeS001G007082P04AtanMagnitude_exact q11EdgeS001G007082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P04AtanArgument = N3.frac (8276020560269227170259) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (0 : Int) * 417331557950000000000 ≤ (8276020560269227170259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8276020560269227170259 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G007082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P04AtanPositive.lo = N3.frac (547325748974554495053389609552650695770551173399070695035647304519796605713477874410310894405582134254140230468829901950574256065899413127292178992479665567029203362601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d6154a18e6e1feb
  have hBridge10 : q11EdgeS001G007082P04AtanPositive.hi = N3.frac (547325748974881900313548179721858035029532753982541875581797817744421727331749666241771927662333531869814086138671024215574264670232145249541629919309383574865655798212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_699d2bdd9ff21ab6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1671711119912 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (547325748974554495053389609552650695770551173399070695035647304519796605713477874410310894405582134254140230468829901950574256065899413127292178992479665567029203362601221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 133906794659705849200860124700337615881864747790798200631245216784545849525360679520050521763834316132341480347346638130649236077860287206458601466195025742201263275114496 rfl
  have hInt13 : (547325748974554495053389609552650695770551173399070695035647304519796605713477874410310894405582134254140230468829901950574256065899413127292178992479665567029203362601221 : Int) * 1099511627776 < ((1671711119912 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 226078263769692858159355036172707315298795996750241480624308639846045817610988356917246600572152873220348194180304590869863926327191977271293311437280174257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G007082P04AtanPositive.lo) = N3.frac (1671711119912) 1099511627776 := root129_rdn_cert (1671711119912 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1671711119914 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (547325748974881900313548179721858035029532753982541875581797817744421727331749666241771927662333531869814086138671024215574264670232145249541629919309383574865655798212347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 133907626769681388462522304115999980034917565932094005681073558041939322982952567528353133600413425452750978712490902334024295724664838009481806530037567210190240871350271 rfl
  have hInt17 : (547325748974881900313548179721858035029532753982541875581797817744421727331749666241771927662333531869814086138671024215574264670232145249541629919309383574865655798212347 : Int) * 1099511627776 ≤ (1671711119914 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 226077431659717318897692856757044951145743178608945675574480298588652344153396468908943988735573763899938695815160326666488866680387426468270106373437632789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G007082P04AtanPositive.hi) = N3.frac (1671711119914) 1099511627776 := root129_rup_cert (1671711119914 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G007082P04AtanValue.lo = N3.frac (208963889989) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G007082P04AtanValue.hi = N3.frac (835855559957) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1671711119912 : Int) * 137438953472 = (208963889989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G007082P04AtanPositive.lo) = q11EdgeS001G007082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1671711119914 : Int) * 549755813888 = (835855559957 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G007082P04AtanPositive.hi) = q11EdgeS001G007082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G007082P04 : EV := ⟨⟨((-381188464813 : Rat) / 549755813888), ((-762376928331 : Rat) / 1099511627776)⟩, ⟨((69250891459 : Rat) / 137438953472), ((554007132455 : Rat) / 1099511627776)⟩, ⟨((208963889989 : Rat) / 137438953472), ((835855559957 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G007082P04AtU_exact : edge q11EdgeS001G007082P04U q11EdgeS001G007082Y = q11EdgeS001G007082P04 := by
  refine q11Edge082_exact q11EdgeS001G007082P04U q11EdgeS001G007082Y q11EdgeS001G007082P04LogArgument q11EdgeS001G007082P04AtanArgument q11EdgeS001G007082P04LogValue q11EdgeS001G007082P04AtanValue q11EdgeS001G007082P04
    q11EdgeS001G007082P04LogArgument_exact q11EdgeS001G007082P04AtanArgument_exact q11EdgeS001G007082P04LogValue_exact q11EdgeS001G007082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P04U = N3.frac (8276020560269227170259) (5006642345846226205000) := rfl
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
  have hInt18 : (0 : Int) * 5006642345846226205000 ≤ (8276020560269227170259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8276020560269227170259 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G007082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001328469169245241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001328469169245240 rfl
  have hInt22 : (0 : Int) * 1001328469169245241 ≤ (83466311590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83466311590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G007082P04LogValue.lo = N3.frac (69250891459) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G007082P04LogValue.hi = N3.frac (554007132455) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (69250891459 : Int) * (137438953472 : Int) = (69250891459 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P04LogValue.lo) = N3.frac (69250891459) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (554007132455 : Int) * (1099511627776 : Int) = (554007132455 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P04LogValue.hi) = N3.frac (554007132455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G007082P04AtanValue.lo = N3.frac (208963889989) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G007082P04AtanValue.hi = N3.frac (835855559957) (549755813888) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((69250891459 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-68188062013 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P04LogValue.lo) - (1 : Rat)) = N3.frac (-68188062013) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688107684421704415855782133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8276020560269227170259 : Int) * (-68188062013 : Int) * (688107684421704415855782133760000 : Int) = (-564325803184501066261205201271367 : Int) * 5006642345846226205000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P04LogValue.lo) - (1 : Rat))) = N3.frac (-564325803184501066261205201271367) (688107684421704415855782133760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075168256908913149774659584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83466311590000000 : Int) * (208963889989 : Int) * (1075168256908913149774659584 : Int) = (136261290256877778691484375 : Int) * 1001328469169245241 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G007082Y * q11EdgeS001G007082P04AtanValue.lo) = N3.frac (136261290256877778691484375) (1075168256908913149774659584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688107684421704415855782133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075168256908913149774659584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688107684421704415855782133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-564325803184501066261205201271367 : Int) * 1075168256908913149774659584 + (136261290256877778691484375 : Int) * 688107684421704415855782133760000) * (688107684421704415855782133760000 : Int) = (-477118577420099287898655201271367 : Int) * 688107684421704415855782133760000 * 1075168256908913149774659584 := rfl
  have hBridge57 : ((q11EdgeS001G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P04AtanValue.lo)) = N3.frac (-477118577420099287898655201271367) (688107684421704415855782133760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((554007132455 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545504495321 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P04LogValue.hi) - (1 : Rat)) = N3.frac (-545504495321) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5504861475373635326846257070080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8276020560269227170259 : Int) * (-545504495321 : Int) * (5504861475373635326846257070080000 : Int) = (-4514606418995884431398836735858139 : Int) * 5006642345846226205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4514606418995884431398836735858139) (5504861475373635326846257070080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (83466311590000000 : Int) * (835855559957 : Int) * (4300673027635652599098638336 : Int) = (545045161028163195325234375 : Int) * 1001328469169245241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G007082Y * q11EdgeS001G007082P04AtanValue.hi) = N3.frac (545045161028163195325234375) (4300673027635652599098638336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5504861475373635326846257070080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5504861475373635326846257070080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4514606418995884431398836735858139 : Int) * 4300673027635652599098638336 + (545045161028163195325234375 : Int) * 5504861475373635326846257070080000) * (5504861475373635326846257070080000 : Int) = (-3816948612879835541382536735858139 : Int) * 5504861475373635326846257070080000 * 4300673027635652599098638336 := rfl
  have hBridge77 : ((q11EdgeS001G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P04AtanValue.hi)) = N3.frac (-3816948612879835541382536735858139) (5504861475373635326846257070080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688107684421704415855782133760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-762376929626 : Int) * 688107684421704415855782133760000 ≤ (-477118577420099287898655201271367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132717336868215483486003903070208 rfl
  have hInt80 : (-477118577420099287898655201271367 : Int) * 1099511627776 < ((-762376929626 : Int)+1) * 688107684421704415855782133760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555390347553488932369778230689791 rfl
  have hBridge81 : (rdn ((q11EdgeS001G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P04AtanValue.lo))) = N3.frac (-762376929626) 1099511627776 := root129_rdn_cert (-762376929626 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5504861475373635326846257070080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-762376928331 : Int)-1) * 5504861475373635326846257070080000 < (-3816948612879835541382536735858139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3660507304681145955328301398491135 rfl
  have hInt84 : (-3816948612879835541382536735858139 : Int) * 1099511627776 ≤ (-762376928331 : Int) * 5504861475373635326846257070080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1844354170692489371517955671588864 rfl
  have hBridge85 : (rup ((q11EdgeS001G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P04AtanValue.hi))) = N3.frac (-762376928331) 1099511627776 := root129_rup_cert (-762376928331 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G007082P04.g.lo = N3.frac (-381188464813) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-762376929626 : Int) * 549755813888 = (-381188464813 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P04AtanValue.lo))) = q11EdgeS001G007082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G007082P04.g.hi = N3.frac (-762376928331) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-762376928331 : Int) * 1099511627776 = (-762376928331 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P04AtanValue.hi))) = q11EdgeS001G007082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G007082P04.l.lo = N3.frac (69250891459) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (69250891459 : Int) * 137438953472 = (69250891459 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P04LogValue.lo) = q11EdgeS001G007082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G007082P04.l.hi = N3.frac (554007132455) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (554007132455 : Int) * 1099511627776 = (554007132455 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P04LogValue.hi) = q11EdgeS001G007082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G007082P04.a.lo = N3.frac (208963889989) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (208963889989 : Int) * 137438953472 = (208963889989 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G007082P04AtanValue.lo = q11EdgeS001G007082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G007082P04.a.hi = N3.frac (835855559957) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (835855559957 : Int) * 549755813888 = (835855559957 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G007082P04AtanValue.hi = q11EdgeS001G007082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G007082P04_exact : edge (q11EdgeS001G007082X - pinnedEdge 4) q11EdgeS001G007082Y = q11EdgeS001G007082P04 := by
  rw [q11EdgeS001G007082P04U_exact]
  exact q11EdgeS001G007082P04AtU_exact

end Li2Lean.P0.Q11Data
end
