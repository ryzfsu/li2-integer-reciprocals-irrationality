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
def q11EdgeS001G007082P00U : Rat := ((10779341733192340272759 : Rat) / 5006642345846226205000)
def q11EdgeS001G007082P00LogArgument : Rat := ((116368373830203020555414878283219006517472081 : Rat) / 25066467579220602928519400240028702025000000)
def q11EdgeS001G007082P00AtanArgument : Rat := ((10779341733192340272759 : Rat) / 417331557950000000000)
theorem q11EdgeS001G007082P00U_exact : q11EdgeS001G007082X - pinnedEdge 0 = q11EdgeS001G007082P00U := by
  have hBridge1 : q11EdgeS001G007082X = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031002319653896824009 : Int) * 32 - (8 : Int) * 5006642345846226205000) * (5006642345846226205000 : Int) = (10779341733192340272759 : Int) * 5006642345846226205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G007082X - pinnedEdge 0) = N3.frac (10779341733192340272759) (5006642345846226205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G007082P00U = N3.frac (10779341733192340272759) (5006642345846226205000) := rfl
  have hInt9 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10779341733192340272759 : Int) * 5006642345846226205000 = (10779341733192340272759 : Int) * 5006642345846226205000 := rfl
  have hBridge12 : (q11EdgeS001G007082X - pinnedEdge 0) = q11EdgeS001G007082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G007082P00LogArgument_exact : q11EdgeS001G007082P00U ^ 2 + q11EdgeS001G007082Y ^ 2 = q11EdgeS001G007082P00LogArgument := by
  have hBridge1 : q11EdgeS001G007082P00U = N3.frac (10779341733192340272759) (5006642345846226205000) := rfl
  have hInt2 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10779341733192340272759 : Int) * (10779341733192340272759 : Int) * (25066467579220602928519400240028702025000000 : Int) = (116194208200942046347212378283219006517472081 : Int) * 5006642345846226205000 * 5006642345846226205000 := rfl
  have hBridge6 : (q11EdgeS001G007082P00U * q11EdgeS001G007082P00U) = N3.frac (116194208200942046347212378283219006517472081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P00U ^ 2) = (q11EdgeS001G007082P00U * q11EdgeS001G007082P00U) := pow_two q11EdgeS001G007082P00U
  have hBridge8 : (q11EdgeS001G007082P00U ^ 2) = N3.frac (116194208200942046347212378283219006517472081) (25066467579220602928519400240028702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116194208200942046347212378283219006517472081 : Int) * 1002658703168824117140776009601148081 + (6966625170438968328100000000000000 : Int) * 25066467579220602928519400240028702025000000) * (25066467579220602928519400240028702025000000 : Int) = (116368373830203020555414878283219006517472081 : Int) * 25066467579220602928519400240028702025000000 * 1002658703168824117140776009601148081 := rfl
  have hBridge21 : ((q11EdgeS001G007082P00U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = N3.frac (116368373830203020555414878283219006517472081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G007082P00LogArgument = N3.frac (116368373830203020555414878283219006517472081) (25066467579220602928519400240028702025000000) := rfl
  have hInt23 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116368373830203020555414878283219006517472081 : Int) * 25066467579220602928519400240028702025000000 = (116368373830203020555414878283219006517472081 : Int) * 25066467579220602928519400240028702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G007082P00U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = q11EdgeS001G007082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G007082P00AtanArgument_exact : q11EdgeS001G007082P00U / q11EdgeS001G007082Y = q11EdgeS001G007082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G007082P00U = N3.frac (10779341733192340272759) (5006642345846226205000) := rfl
  have hBridge2 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83466311590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10779341733192340272759 : Int) * 1001328469169245241 * (417331557950000000000 : Int) = (10779341733192340272759 : Int) * 5006642345846226205000 * (83466311590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G007082P00U / q11EdgeS001G007082Y) = N3.frac (10779341733192340272759) (417331557950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G007082P00AtanArgument = N3.frac (10779341733192340272759) (417331557950000000000) := rfl
  have hInt10 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10779341733192340272759 : Int) * 417331557950000000000 = (10779341733192340272759 : Int) * 417331557950000000000 := rfl
  have hBridge13 : (q11EdgeS001G007082P00U / q11EdgeS001G007082Y) = q11EdgeS001G007082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G007082P00LogK : Int := 2
def q11EdgeS001G007082P00LogDown : Rat := ((1276091053987 : Rat) / 1099511627776)
def q11EdgeS001G007082P00LogUp : Rat := ((319022763497 : Rat) / 274877906944)
def q11EdgeS001G007082P00LogY : Rat := ((176579426211 : Rat) / 2375602681763)
theorem q11EdgeS001G007082P00LogK_exact : logRed q11EdgeS001G007082P00LogArgument = q11EdgeS001G007082P00LogK := by
  have hBridge1 : q11EdgeS001G007082P00LogArgument = N3.frac (116368373830203020555414878283219006517472081) (25066467579220602928519400240028702025000000) := rfl
  have hInt2 : (25066467579220602928519400240028702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11712428054535332121500903967991047241697679 : Int) * 116368373830203020555414878283219006517472081 + (54373684764397254157416194814529898939357917 : Int) * 25066467579220602928519400240028702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G007082P00LogArgument.num = (116368373830203020555414878283219006517472081 : Int) ∧ q11EdgeS001G007082P00LogArgument.den = (25066467579220602928519400240028702025000000 : Nat) := N3.canonical hInt2 (-11712428054535332121500903967991047241697679) (54373684764397254157416194814529898939357917) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116368373830203020555414878283219006517472081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116368373830203020555414878283219006517472081 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116368373830203020555414878283219006517472081 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25066467579220602928519400240028702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25066467579220602928519400240028702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25066467579220602928519400240028702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100265870316882411714077600960114808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116368373830203020555414878283219006517472081 : Int) * 1 * (100265870316882411714077600960114808100000000 : Int) = (116368373830203020555414878283219006517472081 : Int) * 25066467579220602928519400240028702025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G007082P00LogArgument / pow2z (2 : Int)) = N3.frac (116368373830203020555414878283219006517472081) (100265870316882411714077600960114808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100265870316882411714077600960114808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100265870316882411714077600960114808099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116368373830203020555414878283219006517472081 : Int) * 3 ≤ (4 : Int) * 100265870316882411714077600960114808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51958359776920585190065768990802212847583757 rfl
  have hBridge42 : (q11EdgeS001G007082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100265870316882411714077600960114808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100265870316882411714077600960114808099999999 rfl
  have hInt45 : (2 : Int) * 100265870316882411714077600960114808100000000 ≤ (116368373830203020555414878283219006517472081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148573380856844238238089432929427403352416243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G007082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G007082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G007082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116368373830203020555414878283219006517472081 : Int) - (Nat.log2 25066467579220602928519400240028702025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G007082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G007082P00LogDown_exact : rdn (q11EdgeS001G007082P00LogArgument / pow2z q11EdgeS001G007082P00LogK) = q11EdgeS001G007082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G007082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P00LogArgument = N3.frac (116368373830203020555414878283219006517472081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100265870316882411714077600960114808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116368373830203020555414878283219006517472081 : Int) * 1 * (100265870316882411714077600960114808100000000 : Int) = (116368373830203020555414878283219006517472081 : Int) * 25066467579220602928519400240028702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P00LogArgument / pow2z q11EdgeS001G007082P00LogK) = N3.frac (116368373830203020555414878283219006517472081) (100265870316882411714077600960114808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100265870316882411714077600960114808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276091053987 : Int) * 100265870316882411714077600960114808100000000 ≤ (116368373830203020555414878283219006517472081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98268519276439337489733584272035870244121856 rfl
  have hInt18 : (116368373830203020555414878283219006517472081 : Int) * 1099511627776 < ((1276091053987 : Int)+1) * 100265870316882411714077600960114808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997351040443074224344016688078937855878143 rfl
  have hBridge19 : (rdn (q11EdgeS001G007082P00LogArgument / pow2z q11EdgeS001G007082P00LogK)) = N3.frac (1276091053987) 1099511627776 := root129_rdn_cert (1276091053987 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P00LogDown = N3.frac (1276091053987) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276091053987 : Int) * 1099511627776 = (1276091053987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G007082P00LogArgument / pow2z q11EdgeS001G007082P00LogK)) = q11EdgeS001G007082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P00LogUp_exact : rup (q11EdgeS001G007082P00LogArgument / pow2z q11EdgeS001G007082P00LogK) = q11EdgeS001G007082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G007082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P00LogArgument = N3.frac (116368373830203020555414878283219006517472081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100265870316882411714077600960114808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116368373830203020555414878283219006517472081 : Int) * 1 * (100265870316882411714077600960114808100000000 : Int) = (116368373830203020555414878283219006517472081 : Int) * 25066467579220602928519400240028702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P00LogArgument / pow2z q11EdgeS001G007082P00LogK) = N3.frac (116368373830203020555414878283219006517472081) (100265870316882411714077600960114808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100265870316882411714077600960114808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276091053988 : Int)-1) * 100265870316882411714077600960114808100000000 < (116368373830203020555414878283219006517472081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98268519276439337489733584272035870244121855 rfl
  have hInt18 : (116368373830203020555414878283219006517472081 : Int) * 1099511627776 ≤ (1276091053988 : Int) * 100265870316882411714077600960114808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1997351040443074224344016688078937855878144 rfl
  have hBridge19 : (rup (q11EdgeS001G007082P00LogArgument / pow2z q11EdgeS001G007082P00LogK)) = N3.frac (1276091053988) 1099511627776 := root129_rup_cert (1276091053988 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P00LogUp = N3.frac (319022763497) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276091053988 : Int) * 274877906944 = (319022763497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G007082P00LogArgument / pow2z q11EdgeS001G007082P00LogK)) = q11EdgeS001G007082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P00LogY_exact : logCoordinate q11EdgeS001G007082P00LogDown = q11EdgeS001G007082P00LogY := by
  have hBridge1 : q11EdgeS001G007082P00LogDown = N3.frac (1276091053987) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1276091053987 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (176579426211 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G007082P00LogDown - (1 : Rat)) = N3.frac (176579426211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1276091053987 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2375602681763 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G007082P00LogDown + (1 : Rat)) = N3.frac (2375602681763) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176579426211 : Int) * 1099511627776 * (2375602681763 : Int) = (176579426211 : Int) * 1099511627776 * (2375602681763 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G007082P00LogDown - (1 : Rat)) / (q11EdgeS001G007082P00LogDown + (1 : Rat))) = N3.frac (176579426211) (2375602681763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G007082P00LogDown = ((q11EdgeS001G007082P00LogDown - (1 : Rat)) / (q11EdgeS001G007082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G007082P00LogDown = N3.frac (176579426211) (2375602681763) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G007082P00LogY = N3.frac (176579426211) (2375602681763) := rfl
  have hInt23 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176579426211 : Int) * 2375602681763 = (176579426211 : Int) * 2375602681763 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G007082P00LogDown = q11EdgeS001G007082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G007082P00LogH0 : Rat := ((2208007508315919408035534758484097093592033903486631082386090748759815718340425657537260965975577230239206404005086484292243948 : Rat) / 2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865)
def q11EdgeS001G007082P00LogH1 : Rat := ((391826836604926842399791861288675377608849970332047064020378996503160959144438830623798949368867650369 : Rat) / 1171581321701548245321430394572532144497550086856442603676306448411949702484149552649885018413222022755)
def q11EdgeS001G007082P00LogH2 : Rat := ((13894773635336580865395430040630001079609867308157090228371255293738760457568 : Rat) / 69199597873372087485901992438751210100680225842913600401765181177011106861465)
def q11EdgeS001G007082P00LogH3 : Rat := ((351850826567668421066903808355212471670965365300455 : Rat) / 2452369762372974821508767881579794113453182950687197)
def q11EdgeS001G007082P00LogH4 : Rat := ((62358991761444185925018548 : Rat) / 558705322058356187826028731)
def q11EdgeS001G007082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P00LogP1 : Rat := ((31180293761005993816521 : Rat) / 5643488101599557452788169)
def q11EdgeS001G007082P00LogP2 : Rat := ((972210719022629303040748665976798487412543441 : Rat) / 31848957952895776902711271189347975499391986372561)
def q11EdgeS001G007082P00LogP3 : Rat := ((30313815816724439728086805083014867202713905731930312714419295988761 : Rat) / 179739215255511915547797382957795350910857729462113247796792678381847030809)
def q11EdgeS001G007082P00LogP4 : Rat := ((945193682182497862959942379051298226351052598448777115680399429961945317151339624712120481 : Rat) / 1014356122685323156122450558071456402162381027581335587598533721568787621198397881082151531093698721)
def q11EdgeS001G007082P00LogP5 : Rat := ((29471416671497220297353534633480747682636856846810844314739455875278611946056266083446651938904500488607960266601 : Rat) / 5724506709159282172054110823579216836574844167297606378485897202505953359011062275840737559882354082237493889529008319231849)
def q11EdgeS001G007082P00LogP6 : Rat := ((918927429370292810830557875612441032831001098154461922991424903173300142472794057376407766835409084266777777553304927940899064638315121 : Rat) / 32306185500667247312701132170681771009885487894475216653875236217130274429633159604038610681194623935066952136760192373829574321110387941649395194481)
theorem q11EdgeS001G007082P00LogH6_exact : hsum (q11EdgeS001G007082P00LogY ^ 2) 6 0 = q11EdgeS001G007082P00LogH6 := by
  have hBridge1 : q11EdgeS001G007082P00LogY = N3.frac (176579426211) (2375602681763) := rfl
  have hInt2 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176579426211 : Int) * (176579426211 : Int) * (5643488101599557452788169 : Int) = (31180293761005993816521 : Int) * 2375602681763 * 2375602681763 := rfl
  have hBridge6 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) = N3.frac (31180293761005993816521) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P00LogY ^ 2) = (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) := pow_two q11EdgeS001G007082P00LogY
  have hBridge8 : (q11EdgeS001G007082P00LogY ^ 2) = N3.frac (31180293761005993816521) (5643488101599557452788169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G007082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G007082P00LogH5_exact : hsum (q11EdgeS001G007082P00LogY ^ 2) 5 1 = q11EdgeS001G007082P00LogH5 := by
  have hBridge1 : q11EdgeS001G007082P00LogY = N3.frac (176579426211) (2375602681763) := rfl
  have hInt2 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176579426211 : Int) * (176579426211 : Int) * (5643488101599557452788169 : Int) = (31180293761005993816521 : Int) * 2375602681763 * 2375602681763 := rfl
  have hBridge6 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) = N3.frac (31180293761005993816521) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P00LogY ^ 2) = (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) := pow_two q11EdgeS001G007082P00LogY
  have hBridge8 : (q11EdgeS001G007082P00LogY ^ 2) = N3.frac (31180293761005993816521) (5643488101599557452788169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31180293761005993816521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5643488101599557452788169 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH6)) = q11EdgeS001G007082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P00LogY ^ 2) 5 0 q11EdgeS001G007082P00LogH6 q11EdgeS001G007082P00LogH5 q11EdgeS001G007082P00LogH6_exact hBridge32
theorem q11EdgeS001G007082P00LogH4_exact : hsum (q11EdgeS001G007082P00LogY ^ 2) 4 2 = q11EdgeS001G007082P00LogH4 := by
  have hBridge1 : q11EdgeS001G007082P00LogY = N3.frac (176579426211) (2375602681763) := rfl
  have hInt2 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176579426211 : Int) * (176579426211 : Int) * (5643488101599557452788169 : Int) = (31180293761005993816521 : Int) * 2375602681763 * 2375602681763 := rfl
  have hBridge6 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) = N3.frac (31180293761005993816521) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P00LogY ^ 2) = (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) := pow_two q11EdgeS001G007082P00LogY
  have hBridge8 : (q11EdgeS001G007082P00LogY ^ 2) = N3.frac (31180293761005993816521) (5643488101599557452788169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P00LogH4 = N3.frac (62358991761444185925018548) (558705322058356187826028731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62078369117595131980669859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31180293761005993816521 : Int) * (1 : Int) * (62078369117595131980669859 : Int) = (31180293761005993816521 : Int) * 5643488101599557452788169 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH5) = N3.frac (31180293761005993816521) (62078369117595131980669859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62078369117595131980669859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558705322058356187826028731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62078369117595131980669859 + (31180293761005993816521 : Int) * 9) * (558705322058356187826028731 : Int) = (62358991761444185925018548 : Int) * 9 * 62078369117595131980669859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH5)) = N3.frac (62358991761444185925018548) (558705322058356187826028731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558705322058356187826028731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558705322058356187826028731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62358991761444185925018548 : Int) * 558705322058356187826028731 = (62358991761444185925018548 : Int) * 558705322058356187826028731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH5)) = q11EdgeS001G007082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P00LogY ^ 2) 4 1 q11EdgeS001G007082P00LogH5 q11EdgeS001G007082P00LogH4 q11EdgeS001G007082P00LogH5_exact hBridge32
theorem q11EdgeS001G007082P00LogH3_exact : hsum (q11EdgeS001G007082P00LogY ^ 2) 3 3 = q11EdgeS001G007082P00LogH3 := by
  have hBridge1 : q11EdgeS001G007082P00LogY = N3.frac (176579426211) (2375602681763) := rfl
  have hInt2 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176579426211 : Int) * (176579426211 : Int) * (5643488101599557452788169 : Int) = (31180293761005993816521 : Int) * 2375602681763 * 2375602681763 := rfl
  have hBridge6 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) = N3.frac (31180293761005993816521) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P00LogY ^ 2) = (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) := pow_two q11EdgeS001G007082P00LogY
  have hBridge8 : (q11EdgeS001G007082P00LogY ^ 2) = N3.frac (31180293761005993816521) (5643488101599557452788169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P00LogH3 = N3.frac (351850826567668421066903808355212471670965365300455) (2452369762372974821508767881579794113453182950687197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P00LogH4 = N3.frac (62358991761444185925018548) (558705322058356187826028731) := rfl
  have hInt19 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558705322058356187826028731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (350338537481853545929823983082827730493311850098171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31180293761005993816521 : Int) * (62358991761444185925018548 : Int) * (350338537481853545929823983082827730493311850098171 : Int) = (216041297973553591011403610340677311093359314612 : Int) * 5643488101599557452788169 * 558705322058356187826028731 := rfl
  have hBridge23 : ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH4) = N3.frac (216041297973553591011403610340677311093359314612) (350338537481853545929823983082827730493311850098171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (350338537481853545929823983082827730493311850098171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2452369762372974821508767881579794113453182950687197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 350338537481853545929823983082827730493311850098171 + (216041297973553591011403610340677311093359314612 : Int) * 7) * (2452369762372974821508767881579794113453182950687197 : Int) = (351850826567668421066903808355212471670965365300455 : Int) * 7 * 350338537481853545929823983082827730493311850098171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH4)) = N3.frac (351850826567668421066903808355212471670965365300455) (2452369762372974821508767881579794113453182950687197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2452369762372974821508767881579794113453182950687197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2452369762372974821508767881579794113453182950687197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (351850826567668421066903808355212471670965365300455 : Int) * 2452369762372974821508767881579794113453182950687197 = (351850826567668421066903808355212471670965365300455 : Int) * 2452369762372974821508767881579794113453182950687197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH4)) = q11EdgeS001G007082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P00LogY ^ 2) 3 2 q11EdgeS001G007082P00LogH4 q11EdgeS001G007082P00LogH3 q11EdgeS001G007082P00LogH4_exact hBridge32
theorem q11EdgeS001G007082P00LogH2_exact : hsum (q11EdgeS001G007082P00LogY ^ 2) 2 4 = q11EdgeS001G007082P00LogH2 := by
  have hBridge1 : q11EdgeS001G007082P00LogY = N3.frac (176579426211) (2375602681763) := rfl
  have hInt2 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176579426211 : Int) * (176579426211 : Int) * (5643488101599557452788169 : Int) = (31180293761005993816521 : Int) * 2375602681763 * 2375602681763 := rfl
  have hBridge6 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) = N3.frac (31180293761005993816521) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P00LogY ^ 2) = (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) := pow_two q11EdgeS001G007082P00LogY
  have hBridge8 : (q11EdgeS001G007082P00LogY ^ 2) = N3.frac (31180293761005993816521) (5643488101599557452788169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P00LogH2 = N3.frac (13894773635336580865395430040630001079609867308157090228371255293738760457568) (69199597873372087485901992438751210100680225842913600401765181177011106861465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P00LogH3 = N3.frac (351850826567668421066903808355212471670965365300455) (2452369762372974821508767881579794113453182950687197) := rfl
  have hInt19 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2452369762372974821508767881579794113453182950687197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13839919574674417497180398487750242020136045168582720080353036235402221372293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31180293761005993816521 : Int) * (351850826567668421066903808355212471670965365300455 : Int) * (13839919574674417497180398487750242020136045168582720080353036235402221372293 : Int) = (10970812132432673643006310575951811894764427914874029603643811667307817055 : Int) * 5643488101599557452788169 * 2452369762372974821508767881579794113453182950687197 := rfl
  have hBridge23 : ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH3) = N3.frac (10970812132432673643006310575951811894764427914874029603643811667307817055) (13839919574674417497180398487750242020136045168582720080353036235402221372293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13839919574674417497180398487750242020136045168582720080353036235402221372293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69199597873372087485901992438751210100680225842913600401765181177011106861465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13839919574674417497180398487750242020136045168582720080353036235402221372293 + (10970812132432673643006310575951811894764427914874029603643811667307817055 : Int) * 5) * (69199597873372087485901992438751210100680225842913600401765181177011106861465 : Int) = (13894773635336580865395430040630001079609867308157090228371255293738760457568 : Int) * 5 * 13839919574674417497180398487750242020136045168582720080353036235402221372293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH3)) = N3.frac (13894773635336580865395430040630001079609867308157090228371255293738760457568) (69199597873372087485901992438751210100680225842913600401765181177011106861465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69199597873372087485901992438751210100680225842913600401765181177011106861465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69199597873372087485901992438751210100680225842913600401765181177011106861465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13894773635336580865395430040630001079609867308157090228371255293738760457568 : Int) * 69199597873372087485901992438751210100680225842913600401765181177011106861465 = (13894773635336580865395430040630001079609867308157090228371255293738760457568 : Int) * 69199597873372087485901992438751210100680225842913600401765181177011106861465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH3)) = q11EdgeS001G007082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P00LogY ^ 2) 2 3 q11EdgeS001G007082P00LogH3 q11EdgeS001G007082P00LogH2 q11EdgeS001G007082P00LogH3_exact hBridge32
theorem q11EdgeS001G007082P00LogH1_exact : hsum (q11EdgeS001G007082P00LogY ^ 2) 1 5 = q11EdgeS001G007082P00LogH1 := by
  have hBridge1 : q11EdgeS001G007082P00LogY = N3.frac (176579426211) (2375602681763) := rfl
  have hInt2 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176579426211 : Int) * (176579426211 : Int) * (5643488101599557452788169 : Int) = (31180293761005993816521 : Int) * 2375602681763 * 2375602681763 := rfl
  have hBridge6 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) = N3.frac (31180293761005993816521) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P00LogY ^ 2) = (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) := pow_two q11EdgeS001G007082P00LogY
  have hBridge8 : (q11EdgeS001G007082P00LogY ^ 2) = N3.frac (31180293761005993816521) (5643488101599557452788169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P00LogH1 = N3.frac (391826836604926842399791861288675377608849970332047064020378996503160959144438830623798949368867650369) (1171581321701548245321430394572532144497550086856442603676306448411949702484149552649885018413222022755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P00LogH2 = N3.frac (13894773635336580865395430040630001079609867308157090228371255293738760457568) (69199597873372087485901992438751210100680225842913600401765181177011106861465) := rfl
  have hInt19 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69199597873372087485901992438751210100680225842913600401765181177011106861465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (390527107233849415107143464857510714832516695618814201225435482803983234161383184216628339471074007585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31180293761005993816521 : Int) * (13894773635336580865395430040630001079609867308157090228371255293738760457568 : Int) * (390527107233849415107143464857510714832516695618814201225435482803983234161383184216628339471074007585 : Int) = (433243123692475764216132143721554258777758237744287598314504566392574994351882135723536632597880928 : Int) * 5643488101599557452788169 * 69199597873372087485901992438751210100680225842913600401765181177011106861465 := rfl
  have hBridge23 : ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH2) = N3.frac (433243123692475764216132143721554258777758237744287598314504566392574994351882135723536632597880928) (390527107233849415107143464857510714832516695618814201225435482803983234161383184216628339471074007585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (390527107233849415107143464857510714832516695618814201225435482803983234161383184216628339471074007585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1171581321701548245321430394572532144497550086856442603676306448411949702484149552649885018413222022755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 390527107233849415107143464857510714832516695618814201225435482803983234161383184216628339471074007585 + (433243123692475764216132143721554258777758237744287598314504566392574994351882135723536632597880928 : Int) * 3) * (1171581321701548245321430394572532144497550086856442603676306448411949702484149552649885018413222022755 : Int) = (391826836604926842399791861288675377608849970332047064020378996503160959144438830623798949368867650369 : Int) * 3 * 390527107233849415107143464857510714832516695618814201225435482803983234161383184216628339471074007585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH2)) = N3.frac (391826836604926842399791861288675377608849970332047064020378996503160959144438830623798949368867650369) (1171581321701548245321430394572532144497550086856442603676306448411949702484149552649885018413222022755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1171581321701548245321430394572532144497550086856442603676306448411949702484149552649885018413222022755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1171581321701548245321430394572532144497550086856442603676306448411949702484149552649885018413222022755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (391826836604926842399791861288675377608849970332047064020378996503160959144438830623798949368867650369 : Int) * 1171581321701548245321430394572532144497550086856442603676306448411949702484149552649885018413222022755 = (391826836604926842399791861288675377608849970332047064020378996503160959144438830623798949368867650369 : Int) * 1171581321701548245321430394572532144497550086856442603676306448411949702484149552649885018413222022755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH2)) = q11EdgeS001G007082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P00LogY ^ 2) 1 4 q11EdgeS001G007082P00LogH2 q11EdgeS001G007082P00LogH1 q11EdgeS001G007082P00LogH2_exact hBridge32
theorem q11EdgeS001G007082P00LogH0_exact : hsum (q11EdgeS001G007082P00LogY ^ 2) 0 6 = q11EdgeS001G007082P00LogH0 := by
  have hBridge1 : q11EdgeS001G007082P00LogY = N3.frac (176579426211) (2375602681763) := rfl
  have hInt2 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176579426211 : Int) * (176579426211 : Int) * (5643488101599557452788169 : Int) = (31180293761005993816521 : Int) * 2375602681763 * 2375602681763 := rfl
  have hBridge6 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) = N3.frac (31180293761005993816521) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P00LogY ^ 2) = (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) := pow_two q11EdgeS001G007082P00LogY
  have hBridge8 : (q11EdgeS001G007082P00LogY ^ 2) = N3.frac (31180293761005993816521) (5643488101599557452788169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P00LogH0 = N3.frac (2208007508315919408035534758484097093592033903486631082386090748759815718340425657537260965975577230239206404005086484292243948) (2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P00LogH1 = N3.frac (391826836604926842399791861288675377608849970332047064020378996503160959144438830623798949368867650369) (1171581321701548245321430394572532144497550086856442603676306448411949702484149552649885018413222022755) := rfl
  have hInt19 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1171581321701548245321430394572532144497550086856442603676306448411949702484149552649885018413222022755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31180293761005993816521 : Int) * (391826836604926842399791861288675377608849970332047064020378996503160959144438830623798949368867650369 : Int) * (2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865 : Int) = (4072425289595771794702091406098611510718899077052626669020325795023675121166681338577005420870908577771256536418281387982083 : Int) * 5643488101599557452788169 * 1171581321701548245321430394572532144497550086856442603676306448411949702484149552649885018413222022755 := rfl
  have hBridge23 : ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH1) = N3.frac (4072425289595771794702091406098611510718899077052626669020325795023675121166681338577005420870908577771256536418281387982083) (2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865 + (4072425289595771794702091406098611510718899077052626669020325795023675121166681338577005420870908577771256536418281387982083 : Int) * 1) * (2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865 : Int) = (2208007508315919408035534758484097093592033903486631082386090748759815718340425657537260965975577230239206404005086484292243948 : Int) * 1 * 2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH1)) = N3.frac (2208007508315919408035534758484097093592033903486631082386090748759815718340425657537260965975577230239206404005086484292243948) (2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2208007508315919408035534758484097093592033903486631082386090748759815718340425657537260965975577230239206404005086484292243948 : Int) * 2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865 = (2208007508315919408035534758484097093592033903486631082386090748759815718340425657537260965975577230239206404005086484292243948 : Int) * 2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P00LogY ^ 2) * q11EdgeS001G007082P00LogH1)) = q11EdgeS001G007082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P00LogY ^ 2) 0 5 q11EdgeS001G007082P00LogH1 q11EdgeS001G007082P00LogH0 q11EdgeS001G007082P00LogH1_exact hBridge32
theorem q11EdgeS001G007082P00LogP0_exact : (q11EdgeS001G007082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P00LogP0 := by
  have hBridge1 : q11EdgeS001G007082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G007082P00LogP1_exact : (q11EdgeS001G007082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P00LogP1 := by
  have hBridge1 : q11EdgeS001G007082P00LogP1 = N3.frac (31180293761005993816521) (5643488101599557452788169) := rfl
  have hBridge2 : q11EdgeS001G007082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P00LogY = N3.frac (176579426211) (2375602681763) := rfl
  have hInt4 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176579426211 : Int) * (176579426211 : Int) * (5643488101599557452788169 : Int) = (31180293761005993816521 : Int) * 2375602681763 * 2375602681763 := rfl
  have hBridge8 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) = N3.frac (31180293761005993816521) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P00LogY ^ 2) = (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) := pow_two q11EdgeS001G007082P00LogY
  have hBridge10 : (q11EdgeS001G007082P00LogY ^ 2) = N3.frac (31180293761005993816521) (5643488101599557452788169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31180293761005993816521 : Int) * (5643488101599557452788169 : Int) = (31180293761005993816521 : Int) * 1 * 5643488101599557452788169 := rfl
  have hBridge15 : (q11EdgeS001G007082P00LogP0 * (q11EdgeS001G007082P00LogY ^ 2)) = N3.frac (31180293761005993816521) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31180293761005993816521 : Int) * 5643488101599557452788169 = (31180293761005993816521 : Int) * 5643488101599557452788169 := rfl
  have hBridge19 : (q11EdgeS001G007082P00LogP0 * (q11EdgeS001G007082P00LogY ^ 2)) = q11EdgeS001G007082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P00LogY ^ 2) 0 q11EdgeS001G007082P00LogP0 q11EdgeS001G007082P00LogP1 q11EdgeS001G007082P00LogP0_exact hBridge19
theorem q11EdgeS001G007082P00LogP2_exact : (q11EdgeS001G007082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P00LogP2 := by
  have hBridge1 : q11EdgeS001G007082P00LogP2 = N3.frac (972210719022629303040748665976798487412543441) (31848957952895776902711271189347975499391986372561) := rfl
  have hBridge2 : q11EdgeS001G007082P00LogP1 = N3.frac (31180293761005993816521) (5643488101599557452788169) := rfl
  have hBridge3 : q11EdgeS001G007082P00LogY = N3.frac (176579426211) (2375602681763) := rfl
  have hInt4 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176579426211 : Int) * (176579426211 : Int) * (5643488101599557452788169 : Int) = (31180293761005993816521 : Int) * 2375602681763 * 2375602681763 := rfl
  have hBridge8 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) = N3.frac (31180293761005993816521) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P00LogY ^ 2) = (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) := pow_two q11EdgeS001G007082P00LogY
  have hBridge10 : (q11EdgeS001G007082P00LogY ^ 2) = N3.frac (31180293761005993816521) (5643488101599557452788169) := hBridge9.trans hBridge8
  have hInt11 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31848957952895776902711271189347975499391986372561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31180293761005993816521 : Int) * (31180293761005993816521 : Int) * (31848957952895776902711271189347975499391986372561 : Int) = (972210719022629303040748665976798487412543441 : Int) * 5643488101599557452788169 * 5643488101599557452788169 := rfl
  have hBridge15 : (q11EdgeS001G007082P00LogP1 * (q11EdgeS001G007082P00LogY ^ 2)) = N3.frac (972210719022629303040748665976798487412543441) (31848957952895776902711271189347975499391986372561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31848957952895776902711271189347975499391986372561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31848957952895776902711271189347975499391986372561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (972210719022629303040748665976798487412543441 : Int) * 31848957952895776902711271189347975499391986372561 = (972210719022629303040748665976798487412543441 : Int) * 31848957952895776902711271189347975499391986372561 := rfl
  have hBridge19 : (q11EdgeS001G007082P00LogP1 * (q11EdgeS001G007082P00LogY ^ 2)) = q11EdgeS001G007082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P00LogY ^ 2) 1 q11EdgeS001G007082P00LogP1 q11EdgeS001G007082P00LogP2 q11EdgeS001G007082P00LogP1_exact hBridge19
theorem q11EdgeS001G007082P00LogP3_exact : (q11EdgeS001G007082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P00LogP3 := by
  have hBridge1 : q11EdgeS001G007082P00LogP3 = N3.frac (30313815816724439728086805083014867202713905731930312714419295988761) (179739215255511915547797382957795350910857729462113247796792678381847030809) := rfl
  have hBridge2 : q11EdgeS001G007082P00LogP2 = N3.frac (972210719022629303040748665976798487412543441) (31848957952895776902711271189347975499391986372561) := rfl
  have hBridge3 : q11EdgeS001G007082P00LogY = N3.frac (176579426211) (2375602681763) := rfl
  have hInt4 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176579426211 : Int) * (176579426211 : Int) * (5643488101599557452788169 : Int) = (31180293761005993816521 : Int) * 2375602681763 * 2375602681763 := rfl
  have hBridge8 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) = N3.frac (31180293761005993816521) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P00LogY ^ 2) = (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) := pow_two q11EdgeS001G007082P00LogY
  have hBridge10 : (q11EdgeS001G007082P00LogY ^ 2) = N3.frac (31180293761005993816521) (5643488101599557452788169) := hBridge9.trans hBridge8
  have hInt11 : (31848957952895776902711271189347975499391986372561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179739215255511915547797382957795350910857729462113247796792678381847030809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (972210719022629303040748665976798487412543441 : Int) * (31180293761005993816521 : Int) * (179739215255511915547797382957795350910857729462113247796792678381847030809 : Int) = (30313815816724439728086805083014867202713905731930312714419295988761 : Int) * 31848957952895776902711271189347975499391986372561 * 5643488101599557452788169 := rfl
  have hBridge15 : (q11EdgeS001G007082P00LogP2 * (q11EdgeS001G007082P00LogY ^ 2)) = N3.frac (30313815816724439728086805083014867202713905731930312714419295988761) (179739215255511915547797382957795350910857729462113247796792678381847030809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179739215255511915547797382957795350910857729462113247796792678381847030809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179739215255511915547797382957795350910857729462113247796792678381847030809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30313815816724439728086805083014867202713905731930312714419295988761 : Int) * 179739215255511915547797382957795350910857729462113247796792678381847030809 = (30313815816724439728086805083014867202713905731930312714419295988761 : Int) * 179739215255511915547797382957795350910857729462113247796792678381847030809 := rfl
  have hBridge19 : (q11EdgeS001G007082P00LogP2 * (q11EdgeS001G007082P00LogY ^ 2)) = q11EdgeS001G007082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P00LogY ^ 2) 2 q11EdgeS001G007082P00LogP2 q11EdgeS001G007082P00LogP3 q11EdgeS001G007082P00LogP2_exact hBridge19
theorem q11EdgeS001G007082P00LogP4_exact : (q11EdgeS001G007082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P00LogP4 := by
  have hBridge1 : q11EdgeS001G007082P00LogP4 = N3.frac (945193682182497862959942379051298226351052598448777115680399429961945317151339624712120481) (1014356122685323156122450558071456402162381027581335587598533721568787621198397881082151531093698721) := rfl
  have hBridge2 : q11EdgeS001G007082P00LogP3 = N3.frac (30313815816724439728086805083014867202713905731930312714419295988761) (179739215255511915547797382957795350910857729462113247796792678381847030809) := rfl
  have hBridge3 : q11EdgeS001G007082P00LogY = N3.frac (176579426211) (2375602681763) := rfl
  have hInt4 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176579426211 : Int) * (176579426211 : Int) * (5643488101599557452788169 : Int) = (31180293761005993816521 : Int) * 2375602681763 * 2375602681763 := rfl
  have hBridge8 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) = N3.frac (31180293761005993816521) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P00LogY ^ 2) = (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) := pow_two q11EdgeS001G007082P00LogY
  have hBridge10 : (q11EdgeS001G007082P00LogY ^ 2) = N3.frac (31180293761005993816521) (5643488101599557452788169) := hBridge9.trans hBridge8
  have hInt11 : (179739215255511915547797382957795350910857729462113247796792678381847030809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1014356122685323156122450558071456402162381027581335587598533721568787621198397881082151531093698721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30313815816724439728086805083014867202713905731930312714419295988761 : Int) * (31180293761005993816521 : Int) * (1014356122685323156122450558071456402162381027581335587598533721568787621198397881082151531093698721 : Int) = (945193682182497862959942379051298226351052598448777115680399429961945317151339624712120481 : Int) * 179739215255511915547797382957795350910857729462113247796792678381847030809 * 5643488101599557452788169 := rfl
  have hBridge15 : (q11EdgeS001G007082P00LogP3 * (q11EdgeS001G007082P00LogY ^ 2)) = N3.frac (945193682182497862959942379051298226351052598448777115680399429961945317151339624712120481) (1014356122685323156122450558071456402162381027581335587598533721568787621198397881082151531093698721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1014356122685323156122450558071456402162381027581335587598533721568787621198397881082151531093698721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1014356122685323156122450558071456402162381027581335587598533721568787621198397881082151531093698721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (945193682182497862959942379051298226351052598448777115680399429961945317151339624712120481 : Int) * 1014356122685323156122450558071456402162381027581335587598533721568787621198397881082151531093698721 = (945193682182497862959942379051298226351052598448777115680399429961945317151339624712120481 : Int) * 1014356122685323156122450558071456402162381027581335587598533721568787621198397881082151531093698721 := rfl
  have hBridge19 : (q11EdgeS001G007082P00LogP3 * (q11EdgeS001G007082P00LogY ^ 2)) = q11EdgeS001G007082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P00LogY ^ 2) 3 q11EdgeS001G007082P00LogP3 q11EdgeS001G007082P00LogP4 q11EdgeS001G007082P00LogP3_exact hBridge19
theorem q11EdgeS001G007082P00LogP5_exact : (q11EdgeS001G007082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P00LogP5 := by
  have hBridge1 : q11EdgeS001G007082P00LogP5 = N3.frac (29471416671497220297353534633480747682636856846810844314739455875278611946056266083446651938904500488607960266601) (5724506709159282172054110823579216836574844167297606378485897202505953359011062275840737559882354082237493889529008319231849) := rfl
  have hBridge2 : q11EdgeS001G007082P00LogP4 = N3.frac (945193682182497862959942379051298226351052598448777115680399429961945317151339624712120481) (1014356122685323156122450558071456402162381027581335587598533721568787621198397881082151531093698721) := rfl
  have hBridge3 : q11EdgeS001G007082P00LogY = N3.frac (176579426211) (2375602681763) := rfl
  have hInt4 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176579426211 : Int) * (176579426211 : Int) * (5643488101599557452788169 : Int) = (31180293761005993816521 : Int) * 2375602681763 * 2375602681763 := rfl
  have hBridge8 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) = N3.frac (31180293761005993816521) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P00LogY ^ 2) = (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) := pow_two q11EdgeS001G007082P00LogY
  have hBridge10 : (q11EdgeS001G007082P00LogY ^ 2) = N3.frac (31180293761005993816521) (5643488101599557452788169) := hBridge9.trans hBridge8
  have hInt11 : (1014356122685323156122450558071456402162381027581335587598533721568787621198397881082151531093698721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5724506709159282172054110823579216836574844167297606378485897202505953359011062275840737559882354082237493889529008319231849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (945193682182497862959942379051298226351052598448777115680399429961945317151339624712120481 : Int) * (31180293761005993816521 : Int) * (5724506709159282172054110823579216836574844167297606378485897202505953359011062275840737559882354082237493889529008319231849 : Int) = (29471416671497220297353534633480747682636856846810844314739455875278611946056266083446651938904500488607960266601 : Int) * 1014356122685323156122450558071456402162381027581335587598533721568787621198397881082151531093698721 * 5643488101599557452788169 := rfl
  have hBridge15 : (q11EdgeS001G007082P00LogP4 * (q11EdgeS001G007082P00LogY ^ 2)) = N3.frac (29471416671497220297353534633480747682636856846810844314739455875278611946056266083446651938904500488607960266601) (5724506709159282172054110823579216836574844167297606378485897202505953359011062275840737559882354082237493889529008319231849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5724506709159282172054110823579216836574844167297606378485897202505953359011062275840737559882354082237493889529008319231849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5724506709159282172054110823579216836574844167297606378485897202505953359011062275840737559882354082237493889529008319231849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29471416671497220297353534633480747682636856846810844314739455875278611946056266083446651938904500488607960266601 : Int) * 5724506709159282172054110823579216836574844167297606378485897202505953359011062275840737559882354082237493889529008319231849 = (29471416671497220297353534633480747682636856846810844314739455875278611946056266083446651938904500488607960266601 : Int) * 5724506709159282172054110823579216836574844167297606378485897202505953359011062275840737559882354082237493889529008319231849 := rfl
  have hBridge19 : (q11EdgeS001G007082P00LogP4 * (q11EdgeS001G007082P00LogY ^ 2)) = q11EdgeS001G007082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P00LogY ^ 2) 4 q11EdgeS001G007082P00LogP4 q11EdgeS001G007082P00LogP5 q11EdgeS001G007082P00LogP4_exact hBridge19
theorem q11EdgeS001G007082P00LogP6_exact : (q11EdgeS001G007082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P00LogP6 := by
  have hBridge1 : q11EdgeS001G007082P00LogP6 = N3.frac (918927429370292810830557875612441032831001098154461922991424903173300142472794057376407766835409084266777777553304927940899064638315121) (32306185500667247312701132170681771009885487894475216653875236217130274429633159604038610681194623935066952136760192373829574321110387941649395194481) := rfl
  have hBridge2 : q11EdgeS001G007082P00LogP5 = N3.frac (29471416671497220297353534633480747682636856846810844314739455875278611946056266083446651938904500488607960266601) (5724506709159282172054110823579216836574844167297606378485897202505953359011062275840737559882354082237493889529008319231849) := rfl
  have hBridge3 : q11EdgeS001G007082P00LogY = N3.frac (176579426211) (2375602681763) := rfl
  have hInt4 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176579426211 : Int) * (176579426211 : Int) * (5643488101599557452788169 : Int) = (31180293761005993816521 : Int) * 2375602681763 * 2375602681763 := rfl
  have hBridge8 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) = N3.frac (31180293761005993816521) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P00LogY ^ 2) = (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) := pow_two q11EdgeS001G007082P00LogY
  have hBridge10 : (q11EdgeS001G007082P00LogY ^ 2) = N3.frac (31180293761005993816521) (5643488101599557452788169) := hBridge9.trans hBridge8
  have hInt11 : (5724506709159282172054110823579216836574844167297606378485897202505953359011062275840737559882354082237493889529008319231849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32306185500667247312701132170681771009885487894475216653875236217130274429633159604038610681194623935066952136760192373829574321110387941649395194481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29471416671497220297353534633480747682636856846810844314739455875278611946056266083446651938904500488607960266601 : Int) * (31180293761005993816521 : Int) * (32306185500667247312701132170681771009885487894475216653875236217130274429633159604038610681194623935066952136760192373829574321110387941649395194481 : Int) = (918927429370292810830557875612441032831001098154461922991424903173300142472794057376407766835409084266777777553304927940899064638315121 : Int) * 5724506709159282172054110823579216836574844167297606378485897202505953359011062275840737559882354082237493889529008319231849 * 5643488101599557452788169 := rfl
  have hBridge15 : (q11EdgeS001G007082P00LogP5 * (q11EdgeS001G007082P00LogY ^ 2)) = N3.frac (918927429370292810830557875612441032831001098154461922991424903173300142472794057376407766835409084266777777553304927940899064638315121) (32306185500667247312701132170681771009885487894475216653875236217130274429633159604038610681194623935066952136760192373829574321110387941649395194481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32306185500667247312701132170681771009885487894475216653875236217130274429633159604038610681194623935066952136760192373829574321110387941649395194481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32306185500667247312701132170681771009885487894475216653875236217130274429633159604038610681194623935066952136760192373829574321110387941649395194481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (918927429370292810830557875612441032831001098154461922991424903173300142472794057376407766835409084266777777553304927940899064638315121 : Int) * 32306185500667247312701132170681771009885487894475216653875236217130274429633159604038610681194623935066952136760192373829574321110387941649395194481 = (918927429370292810830557875612441032831001098154461922991424903173300142472794057376407766835409084266777777553304927940899064638315121 : Int) * 32306185500667247312701132170681771009885487894475216653875236217130274429633159604038610681194623935066952136760192373829574321110387941649395194481 := rfl
  have hBridge19 : (q11EdgeS001G007082P00LogP5 * (q11EdgeS001G007082P00LogY ^ 2)) = q11EdgeS001G007082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P00LogY ^ 2) 5 q11EdgeS001G007082P00LogP5 q11EdgeS001G007082P00LogP6 q11EdgeS001G007082P00LogP5_exact hBridge19
def q11EdgeS001G007082P00LogPositive : QI := ⟨((422000752989 : Rat) / 274877906944), ((844001505979 : Rat) / 549755813888)⟩
theorem q11EdgeS001G007082P00LogPositive_exact : logPos q11EdgeS001G007082P00LogArgument q11EdgeS001G007082P00LogK = q11EdgeS001G007082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G007082P00LogArgument q11EdgeS001G007082P00LogK q11EdgeS001G007082P00LogDown q11EdgeS001G007082P00LogUp q11EdgeS001G007082P00LogY q11EdgeS001G007082P00LogH0 q11EdgeS001G007082P00LogP6 q11EdgeS001G007082P00LogPositive
    q11EdgeS001G007082P00LogDown_exact q11EdgeS001G007082P00LogUp_exact q11EdgeS001G007082P00LogY_exact q11EdgeS001G007082P00LogH0_exact q11EdgeS001G007082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P00LogDown = N3.frac (1276091053987) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082P00LogUp = N3.frac (319022763497) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G007082P00LogY = N3.frac (176579426211) (2375602681763) := rfl
  have hBridge7 : q11EdgeS001G007082P00LogH0 = N3.frac (2208007508315919408035534758484097093592033903486631082386090748759815718340425657537260965975577230239206404005086484292243948) (2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865) := rfl
  have hBridge8 : q11EdgeS001G007082P00LogP6 = N3.frac (918927429370292810830557875612441032831001098154461922991424903173300142472794057376407766835409084266777777553304927940899064638315121) (32306185500667247312701132170681771009885487894475216653875236217130274429633159604038610681194623935066952136760192373829574321110387941649395194481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1276091053987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1276091053986 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G007082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2375602681763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2375602681762 rfl
  have hInt15 : (0 : Int) * 2375602681763 ≤ (176579426211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176579426211 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G007082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5235674093668894492176475780034628955126815226308964749845820635973088679201275823667203404205054446809794634061873563837410311636011867995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176579426211 : Int) * (2208007508315919408035534758484097093592033903486631082386090748759815718340425657537260965975577230239206404005086484292243948 : Int) * (5235674093668894492176475780034628955126815226308964749845820635973088679201275823667203404205054446809794634061873563837410311636011867995 : Int) = (389888698888004859987833510351668328954894111598127868837173773183383619398651151773431928724535021155155705095214823721755700775477321028 : Int) * 2375602681763 * 2203935083026323636240832667077998482081315004409578455717070422964792043219258976198683960554706321661435147468668202904261865 := rfl
  have hBridge21 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogH0) = N3.frac (389888698888004859987833510351668328954894111598127868837173773183383619398651151773431928724535021155155705095214823721755700775477321028) (5235674093668894492176475780034628955126815226308964749845820635973088679201275823667203404205054446809794634061873563837410311636011867995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5235674093668894492176475780034628955126815226308964749845820635973088679201275823667203404205054446809794634061873563837410311636011867995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5235674093668894492176475780034628955126815226308964749845820635973088679201275823667203404205054446809794634061873563837410311636011867995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (389888698888004859987833510351668328954894111598127868837173773183383619398651151773431928724535021155155705095214823721755700775477321028 : Int) * (5235674093668894492176475780034628955126815226308964749845820635973088679201275823667203404205054446809794634061873563837410311636011867995 : Int) = (779777397776009719975667020703336657909788223196255737674347546366767238797302303546863857449070042310311410190429647443511401550954642056 : Int) * 1 * 5235674093668894492176475780034628955126815226308964749845820635973088679201275823667203404205054446809794634061873563837410311636011867995 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogH0)) = N3.frac (779777397776009719975667020703336657909788223196255737674347546366767238797302303546863857449070042310311410190429647443511401550954642056) (5235674093668894492176475780034628955126815226308964749845820635973088679201275823667203404205054446809794634061873563837410311636011867995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32306185500667247312701132170681771009885487894475216653875236217130274429633159604038610681194623935066952136760192373829574321110387941649395194481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76746660912918059541951964635997928655142233825650997034486450503829783294972679191665122739642644852683319473042276137693317775550557698139600785516068536950003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176579426211 : Int) * (918927429370292810830557875612441032831001098154461922991424903173300142472794057376407766835409084266777777553304927940899064638315121 : Int) * (76746660912918059541951964635997928655142233825650997034486450503829783294972679191665122739642644852683319473042276137693317775550557698139600785516068536950003 : Int) = (162263678207755533585518276020671947790370386844825777411273478075637572253130525329496695516160411377284567610208379642522658553300284311985036531 : Int) * 2375602681763 * 32306185500667247312701132170681771009885487894475216653875236217130274429633159604038610681194623935066952136760192373829574321110387941649395194481 := rfl
  have hBridge31 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogP6) = N3.frac (162263678207755533585518276020671947790370386844825777411273478075637572253130525329496695516160411377284567610208379642522658553300284311985036531) (76746660912918059541951964635997928655142233825650997034486450503829783294972679191665122739642644852683319473042276137693317775550557698139600785516068536950003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2375602681763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (176579426211 : Int) * (176579426211 : Int) * (5643488101599557452788169 : Int) = (31180293761005993816521 : Int) * 2375602681763 * 2375602681763 := rfl
  have hBridge36 : (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) = N3.frac (31180293761005993816521) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G007082P00LogY ^ 2) = (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogY) := pow_two q11EdgeS001G007082P00LogY
  have hBridge38 : (q11EdgeS001G007082P00LogY ^ 2) = N3.frac (31180293761005993816521) (5643488101599557452788169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5643488101599557452788169 - (31180293761005993816521 : Int) * 1) * (5643488101599557452788169 : Int) = (5612307807838551458971648 : Int) * 1 * 5643488101599557452788169 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G007082P00LogY ^ 2)) = N3.frac (5612307807838551458971648) (5643488101599557452788169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76746660912918059541951964635997928655142233825650997034486450503829783294972679191665122739642644852683319473042276137693317775550557698139600785516068536950003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5643488101599557452788169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76322635312197319432331033115487558881533744179714205967679333278077770875180653297499493043225582528789556518033585988515882198497558871208041840670177782398976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5612307807838551458971648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (162263678207755533585518276020671947790370386844825777411273478075637572253130525329496695516160411377284567610208379642522658553300284311985036531 : Int) * 5643488101599557452788169 * (76322635312197319432331033115487558881533744179714205967679333278077770875180653297499493043225582528789556518033585988515882198497558871208041840670177782398976 : Int) = (162263678207755533585518276020671947790370386844825777411273478075637572253130525329496695516160411377284567610208379642522658553300284311985036531 : Int) * 76746660912918059541951964635997928655142233825650997034486450503829783294972679191665122739642644852683319473042276137693317775550557698139600785516068536950003 * (5612307807838551458971648 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogP6) / ((1 : Rat) - (q11EdgeS001G007082P00LogY ^ 2))) = N3.frac (162263678207755533585518276020671947790370386844825777411273478075637572253130525329496695516160411377284567610208379642522658553300284311985036531) (76322635312197319432331033115487558881533744179714205967679333278077770875180653297499493043225582528789556518033585988515882198497558871208041840670177782398976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76322635312197319432331033115487558881533744179714205967679333278077770875180653297499493043225582528789556518033585988515882198497558871208041840670177782398976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38161317656098659716165516557743779440766872089857102983839666639038885437590326648749746521612791264394778259016792994257941099248779435604020920335088891199488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (162263678207755533585518276020671947790370386844825777411273478075637572253130525329496695516160411377284567610208379642522658553300284311985036531 : Int) * (38161317656098659716165516557743779440766872089857102983839666639038885437590326648749746521612791264394778259016792994257941099248779435604020920335088891199488 : Int) = (162263678207755533585518276020671947790370386844825777411273478075637572253130525329496695516160411377284567610208379642522658553300284311985036531 : Int) * 1 * 76322635312197319432331033115487558881533744179714205967679333278077770875180653297499493043225582528789556518033585988515882198497558871208041840670177782398976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogP6) / ((1 : Rat) - (q11EdgeS001G007082P00LogY ^ 2)))) = N3.frac (162263678207755533585518276020671947790370386844825777411273478075637572253130525329496695516160411377284567610208379642522658553300284311985036531) (38161317656098659716165516557743779440766872089857102983839666639038885437590326648749746521612791264394778259016792994257941099248779435604020920335088891199488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G007082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G007082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G007082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G007082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((319022763497 : Int) * 1099511627776 - (1276091053987 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G007082P00LogUp - q11EdgeS001G007082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276091053987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1276091053987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1276091053987 : Int) = (1 : Int) * 1099511627776 * (1276091053987 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G007082P00LogUp - q11EdgeS001G007082P00LogDown) / q11EdgeS001G007082P00LogDown) = N3.frac (1) (1276091053987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5235674093668894492176475780034628955126815226308964749845820635973088679201275823667203404205054446809794634061873563837410311636011867995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38161317656098659716165516557743779440766872089857102983839666639038885437590326648749746521612791264394778259016792994257941099248779435604020920335088891199488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((779777397776009719975667020703336657909788223196255737674347546366767238797302303546863857449070042310311410190429647443511401550954642056 : Int) * 38161317656098659716165516557743779440766872089857102983839666639038885437590326648749746521612791264394778259016792994257941099248779435604020920335088891199488 - (162263678207755533585518276020671947790370386844825777411273478075637572253130525329496695516160411377284567610208379642522658553300284311985036531 : Int) * 5235674093668894492176475780034628955126815226308964749845820635973088679201275823667203404205054446809794634061873563837410311636011867995) * (14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880 : Int) = (2188175388957101160136643977833468852096036439324330894268796909358390369140097241688400787085974819260279309291137243917183534782251473978031366327594332607149709 : Int) * 5235674093668894492176475780034628955126815226308964749845820635973088679201275823667203404205054446809794634061873563837410311636011867995 * 38161317656098659716165516557743779440766872089857102983839666639038885437590326648749746521612791264394778259016792994257941099248779435604020920335088891199488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogP6) / ((1 : Rat) - (q11EdgeS001G007082P00LogY ^ 2))))) = N3.frac (2188175388957101160136643977833468852096036439324330894268796909358390369140097241688400787085974819260279309291137243917183534782251473978031366327594332607149709) (14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G007082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1401148538360403441498157870743880756825947356662271942975833097079274262759425712563386193353741134337614977810045748022967083283498771925692372734929010688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2188175388957101160136643977833468852096036439324330894268796909358390369140097241688400787085974819260279309291137243917183534782251473978031366327594332607149709 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880) * (1401148538360403441498157870743880756825947356662271942975833097079274262759425712563386193353741134337614977810045748022967083283498771925692372734929010688000000000000000000000 : Int) = (2151084984644468407376267280263262650181218670753102631336954541589129237809108737503249485076621940828185493050150958544976696228983836969811184131251439647706077812626581425917 : Int) * 14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogP6) / ((1 : Rat) - (q11EdgeS001G007082P00LogY ^ 2))))) + ((q11EdgeS001G007082P00LogK : Rat) * L2.lo)) = N3.frac (2151084984644468407376267280263262650181218670753102631336954541589129237809108737503249485076621940828185493050150958544976696228983836969811184131251439647706077812626581425917) (1401148538360403441498157870743880756825947356662271942975833097079274262759425712563386193353741134337614977810045748022967083283498771925692372734929010688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5235674093668894492176475780034628955126815226308964749845820635973088679201275823667203404205054446809794634061873563837410311636011867995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38161317656098659716165516557743779440766872089857102983839666639038885437590326648749746521612791264394778259016792994257941099248779435604020920335088891199488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((779777397776009719975667020703336657909788223196255737674347546366767238797302303546863857449070042310311410190429647443511401550954642056 : Int) * 38161317656098659716165516557743779440766872089857102983839666639038885437590326648749746521612791264394778259016792994257941099248779435604020920335088891199488 + (162263678207755533585518276020671947790370386844825777411273478075637572253130525329496695516160411377284567610208379642522658553300284311985036531 : Int) * 5235674093668894492176475780034628955126815226308964749845820635973088679201275823667203404205054446809794634061873563837410311636011867995) * (14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880 : Int) = (2188175388957226103168863949594329701168572356724129479466667425206997049718215482619035697590478531715826752807897753034243395234576216425117407546514561085278579 : Int) * 5235674093668894492176475780034628955126815226308964749845820635973088679201275823667203404205054446809794634061873563837410311636011867995 * 38161317656098659716165516557743779440766872089857102983839666639038885437590326648749746521612791264394778259016792994257941099248779435604020920335088891199488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogP6) / ((1 : Rat) - (q11EdgeS001G007082P00LogY ^ 2))))) = N3.frac (2188175388957226103168863949594329701168572356724129479466667425206997049718215482619035697590478531715826752807897753034243395234576216425117407546514561085278579) (14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276091053987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2188175388957226103168863949594329701168572356724129479466667425206997049718215482619035697590478531715826752807897753034243395234576216425117407546514561085278579 : Int) * 1276091053987 + (1 : Int) * 14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880) * (14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880 : Int) = (2188175388968739472259332988952472416732494185132328812806638928511805815503194087169833682903311095637153128604094842050958676948326562946620045231714634860136819 : Int) * 14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880 * 1276091053987 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogP6) / ((1 : Rat) - (q11EdgeS001G007082P00LogY ^ 2))))) + ((q11EdgeS001G007082P00LogUp - q11EdgeS001G007082P00LogDown) / q11EdgeS001G007082P00LogDown)) = N3.frac (2188175388968739472259332988952472416732494185132328812806638928511805815503194087169833682903311095637153128604094842050958676948326562946620045231714634860136819) (14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G007082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1401148538360403441498157870743880756825947356662271942975833097079274262759425712563386193353741134337614977810045748022967083283498771925692372734929010688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2188175388968739472259332988952472416732494185132328812806638928511805815503194087169833682903311095637153128604094842050958676948326562946620045231714634860136819 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880) * (1401148538360403441498157870743880756825947356662271942975833097079274262759425712563386193353741134337614977810045748022967083283498771925692372734929010688000000000000000000000 : Int) = (2151084984645578323314842378845930910051548069247580917003156372516272851210584013381535163711673747077461761449828182456963917129091985504029714171090408155320423945730716791043 : Int) * 14692107297597983990723723874731355084695245754594984648778271656029970893472275759768652410820924636791989629721465302789307323210780082707548054329009223111802880 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogP6) / ((1 : Rat) - (q11EdgeS001G007082P00LogY ^ 2))))) + ((q11EdgeS001G007082P00LogUp - q11EdgeS001G007082P00LogDown) / q11EdgeS001G007082P00LogDown)) + ((q11EdgeS001G007082P00LogK : Rat) * L2.hi)) = N3.frac (2151084984645578323314842378845930910051548069247580917003156372516272851210584013381535163711673747077461761449828182456963917129091985504029714171090408155320423945730716791043) (1401148538360403441498157870743880756825947356662271942975833097079274262759425712563386193353741134337614977810045748022967083283498771925692372734929010688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1401148538360403441498157870743880756825947356662271942975833097079274262759425712563386193353741134337614977810045748022967083283498771925692372734929010688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1688003011956 : Int) * 1401148538360403441498157870743880756825947356662271942975833097079274262759425712563386193353741134337614977810045748022967083283498771925692372734929010688000000000000000000000 ≤ (2151084984644468407376267280263262650181218670753102631336954541589129237809108737503249485076621940828185493050150958544976696228983836969811184131251439647706077812626581425917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 843408132287395791849862535067457564135255170525169577012676009425385296154735478489986520728487475225288135394554932326474172675483038265947591805417814441570069656207823470592 rfl
  have hInt114 : (2151084984644468407376267280263262650181218670753102631336954541589129237809108737503249485076621940828185493050150958544976696228983836969811184131251439647706077812626581425917 : Int) * 1099511627776 < ((1688003011956 : Int)+1) * 1401148538360403441498157870743880756825947356662271942975833097079274262759425712563386193353741134337614977810045748022967083283498771925692372734929010688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557740406073007649648295335676423192690692186137102365963157087653888966604690234073399672625253659112326842415490815696492910608015733659744780929511196246429930343792176529407 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogP6) / ((1 : Rat) - (q11EdgeS001G007082P00LogY ^ 2))))) + ((q11EdgeS001G007082P00LogK : Rat) * L2.lo))) = N3.frac (1688003011956) 1099511627776 := root129_rdn_cert (1688003011956 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1401148538360403441498157870743880756825947356662271942975833097079274262759425712563386193353741134337614977810045748022967083283498771925692372734929010688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1688003011958 : Int)-1) * 1401148538360403441498157870743880756825947356662271942975833097079274262759425712563386193353741134337614977810045748022967083283498771925692372734929010688000000000000000000000 < (2151084984645578323314842378845930910051548069247580917003156372516272851210584013381535163711673747077461761449828182456963917129091985504029714171090408155320423945730716791043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662625074244225823000953575758832431280091434594401344092056545524639814147864334301237666605465430943848174046408995091905378692188666545553611794339971012789104682944186810367 rfl
  have hInt118 : (2151084984645578323314842378845930910051548069247580917003156372516272851210584013381535163711673747077461761449828182456963917129091985504029714171090408155320423945730716791043 : Int) * 1099511627776 ≤ (1688003011958 : Int) * 1401148538360403441498157870743880756825947356662271942975833097079274262759425712563386193353741134337614977810045748022967083283498771925692372734929010688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 738523464116177618497204294985048325545855922067870598883776551554634448611561378262148526748275703393766803763636752931061704591310105380138760940589039675210895317055813189632 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogP6) / ((1 : Rat) - (q11EdgeS001G007082P00LogY ^ 2))))) + ((q11EdgeS001G007082P00LogUp - q11EdgeS001G007082P00LogDown) / q11EdgeS001G007082P00LogDown)) + ((q11EdgeS001G007082P00LogK : Rat) * L2.hi))) = N3.frac (1688003011958) 1099511627776 := root129_rup_cert (1688003011958 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G007082P00LogPositive.lo = N3.frac (422000752989) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G007082P00LogPositive.hi = N3.frac (844001505979) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1688003011956 : Int) * 274877906944 = (422000752989 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogP6) / ((1 : Rat) - (q11EdgeS001G007082P00LogY ^ 2))))) + ((q11EdgeS001G007082P00LogK : Rat) * L2.lo))) = q11EdgeS001G007082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1688003011958 : Int) * 549755813888 = (844001505979 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082P00LogY * q11EdgeS001G007082P00LogP6) / ((1 : Rat) - (q11EdgeS001G007082P00LogY ^ 2))))) + ((q11EdgeS001G007082P00LogUp - q11EdgeS001G007082P00LogDown) / q11EdgeS001G007082P00LogDown)) + ((q11EdgeS001G007082P00LogK : Rat) * L2.hi))) = q11EdgeS001G007082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G007082P00LogValue : QI := ⟨((422000752989 : Rat) / 274877906944), ((844001505979 : Rat) / 549755813888)⟩
theorem q11EdgeS001G007082P00LogValue_exact : logI q11EdgeS001G007082P00LogArgument = q11EdgeS001G007082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G007082P00LogArgument q11EdgeS001G007082P00LogK q11EdgeS001G007082P00LogPositive q11EdgeS001G007082P00LogValue q11EdgeS001G007082P00LogK_exact q11EdgeS001G007082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P00LogArgument = N3.frac (116368373830203020555414878283219006517472081) (25066467579220602928519400240028702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25066467579220602928519400240028702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25066467579220602928519400240028702024999999 rfl
  have hInt7 : (0 : Int) * 25066467579220602928519400240028702025000000 < (116368373830203020555414878283219006517472081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116368373830203020555414878283219006517472080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G007082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P00LogPositive.lo = N3.frac (422000752989) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G007082P00LogPositive.hi = N3.frac (844001505979) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G007082P00LogValue.lo = N3.frac (422000752989) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G007082P00LogValue.hi = N3.frac (844001505979) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (422000752989 : Int) * 274877906944 = (422000752989 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G007082P00LogPositive.lo = q11EdgeS001G007082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (844001505979 : Int) * 549755813888 = (844001505979 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G007082P00LogPositive.hi = q11EdgeS001G007082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G007082P00AtanMagnitude : Rat := ((10779341733192340272759 : Rat) / 417331557950000000000)
def q11EdgeS001G007082P00AtanReduced : Rat := ((417331557950000000000 : Rat) / 10779341733192340272759)
def q11EdgeS001G007082P00AtanRatio : Rat := ((417331557950000000000 : Rat) / 10779341733192340272759)
def q11EdgeS001G007082P00AtanDown : Rat := ((21284272823 : Rat) / 549755813888)
def q11EdgeS001G007082P00AtanUp : Rat := ((42568545647 : Rat) / 1099511627776)
def q11EdgeS001G007082P00AtanIndex : Nat := 0
theorem q11EdgeS001G007082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G007082P00AtanArgument = q11EdgeS001G007082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G007082P00AtanArgument = N3.frac (10779341733192340272759) (417331557950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (0 : Int) * 417331557950000000000 ≤ (10779341733192340272759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10779341733192340272759 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G007082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G007082P00AtanMagnitude = N3.frac (10779341733192340272759) (417331557950000000000) := rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10779341733192340272759 : Int) * 417331557950000000000 = (10779341733192340272759 : Int) * 417331557950000000000 := rfl
  have hBridge11 : q11EdgeS001G007082P00AtanArgument = q11EdgeS001G007082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G007082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G007082P00AtanMagnitude = q11EdgeS001G007082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G007082P00AtanMagnitude = N3.frac (10779341733192340272759) (417331557950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (1 : Int) * 417331557950000000000 < (10779341733192340272759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10362010175242340272758 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G007082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10779341733192340272759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10779341733192340272759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 417331557950000000000 * (10779341733192340272759 : Int) = (417331557950000000000 : Int) * 1 * (10779341733192340272759 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G007082P00AtanMagnitude) = N3.frac (417331557950000000000) (10779341733192340272759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G007082P00AtanReduced = N3.frac (417331557950000000000) (10779341733192340272759) := rfl
  have hInt14 : (10779341733192340272759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10779341733192340272759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (417331557950000000000 : Int) * 10779341733192340272759 = (417331557950000000000 : Int) * 10779341733192340272759 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G007082P00AtanMagnitude) = q11EdgeS001G007082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G007082P00AtanIndex_exact : atIdx q11EdgeS001G007082P00AtanReduced = q11EdgeS001G007082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G007082P00AtanReduced = N3.frac (417331557950000000000) (10779341733192340272759) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10779341733192340272759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10779341733192340272758 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (417331557950000000000 : Int) * 8 < (1 : Int) * 10779341733192340272759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7440689269592340272758 rfl
  have hBridge13 : q11EdgeS001G007082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G007082P00AtanIndex]
theorem q11EdgeS001G007082P00AtanRatio_exact : (q11EdgeS001G007082P00AtanReduced - (q11EdgeS001G007082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G007082P00AtanReduced * ((q11EdgeS001G007082P00AtanIndex : Rat) / 4)) = q11EdgeS001G007082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G007082P00AtanReduced = N3.frac (417331557950000000000) (10779341733192340272759) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G007082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G007082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G007082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G007082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10779341733192340272759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10779341733192340272759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((417331557950000000000 : Int) * 1 - (0 : Int) * 10779341733192340272759) * (10779341733192340272759 : Int) = (417331557950000000000 : Int) * 10779341733192340272759 * 1 := rfl
  have hBridge16 : (q11EdgeS001G007082P00AtanReduced - ((q11EdgeS001G007082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (417331557950000000000) (10779341733192340272759) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10779341733192340272759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (417331557950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10779341733192340272759 * 1 := rfl
  have hBridge22 : (q11EdgeS001G007082P00AtanReduced * ((q11EdgeS001G007082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G007082P00AtanReduced * ((q11EdgeS001G007082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10779341733192340272759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10779341733192340272759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (417331557950000000000 : Int) * 1 * (10779341733192340272759 : Int) = (417331557950000000000 : Int) * 10779341733192340272759 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P00AtanReduced - ((q11EdgeS001G007082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P00AtanReduced * ((q11EdgeS001G007082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (417331557950000000000) (10779341733192340272759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G007082P00AtanRatio = N3.frac (417331557950000000000) (10779341733192340272759) := rfl
  have hInt35 : (10779341733192340272759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10779341733192340272759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (417331557950000000000 : Int) * 10779341733192340272759 = (417331557950000000000 : Int) * 10779341733192340272759 := rfl
  have hBridge38 : ((q11EdgeS001G007082P00AtanReduced - ((q11EdgeS001G007082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P00AtanReduced * ((q11EdgeS001G007082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G007082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G007082P00AtanDown_exact : rdn q11EdgeS001G007082P00AtanRatio = q11EdgeS001G007082P00AtanDown := by
  have hBridge1 : q11EdgeS001G007082P00AtanRatio = N3.frac (417331557950000000000) (10779341733192340272759) := rfl
  have hInt2 : 0 < (10779341733192340272759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42568545646 : Int) * 10779341733192340272759 ≤ (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 667683420694418142686 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 < ((42568545646 : Int)+1) * 10779341733192340272759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10111658312497922130072 rfl
  have hBridge5 : (rdn q11EdgeS001G007082P00AtanRatio) = N3.frac (42568545646) 1099511627776 := root129_rdn_cert (42568545646 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P00AtanDown = N3.frac (21284272823) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42568545646 : Int) * 549755813888 = (21284272823 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G007082P00AtanRatio) = q11EdgeS001G007082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G007082P00AtanUp_exact : rup q11EdgeS001G007082P00AtanRatio = q11EdgeS001G007082P00AtanUp := by
  have hBridge1 : q11EdgeS001G007082P00AtanRatio = N3.frac (417331557950000000000) (10779341733192340272759) := rfl
  have hInt2 : 0 < (10779341733192340272759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42568545647 : Int)-1) * 10779341733192340272759 < (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 667683420694418142685 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 ≤ (42568545647 : Int) * 10779341733192340272759 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10111658312497922130073 rfl
  have hBridge5 : (rup q11EdgeS001G007082P00AtanRatio) = N3.frac (42568545647) 1099511627776 := root129_rup_cert (42568545647 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P00AtanUp = N3.frac (42568545647) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42568545647 : Int) * 1099511627776 = (42568545647 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G007082P00AtanRatio) = q11EdgeS001G007082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G007082P00AtanH0 : Rat := ((793947915659276654925885230229282424212970187970058726614939382950320070925859481351061336913113434658540653604693569887 : Rat) / (315 * 2 ^ 390))
def q11EdgeS001G007082P00AtanH1 : Rat := ((875301364291615526345828648616842137712644565097881691222221742308320876421734939869615956899537 : Rat) / (315 * 2 ^ 312))
def q11EdgeS001G007082P00AtanH2 : Rat := ((1737380119897134349206367430512196981606892709863621398855795574202349567 : Rat) / (315 * 2 ^ 234))
def q11EdgeS001G007082P00AtanH3 : Rat := ((821137427565438838650589311252677275801576701245 : Rat) / (63 * 2 ^ 156))
def q11EdgeS001G007082P00AtanH4 : Rat := ((301860801955799560267093 : Rat) / (9 * 2 ^ 78))
def q11EdgeS001G007082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P00AtanP1 : Rat := ((453020269603896389329 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G007082P00AtanP2 : Rat := ((205227364671986970848595468046603145070241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G007082P00AtanP3 : Rat := ((92972156073800698815244781334251843600263033726123125987858289 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G007082P00AtanP4 : Rat := ((42118271210208725790770671009372280610601911435124832924017961666013928020823798081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G007082P00AtanP5 : Rat := ((19080430578898784412506787767472580618188818349775117612876396783968146282988379151856294574232059077649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G007082P00AtanP6 : Rat := ((8643821805011156171766449122406373564256881048941354015482156860366354132356656820493904843233923553040195707530249146007521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G007082P00AtanH6_exact : hsum (-q11EdgeS001G007082P00AtanDown ^ 2) 6 0 = q11EdgeS001G007082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G007082P00AtanDown = N3.frac (21284272823) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21284272823 : Int) * (21284272823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453020269603896389329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P00AtanDown ^ 2) = (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) := pow_two q11EdgeS001G007082P00AtanDown
  have hBridge8 : (q11EdgeS001G007082P00AtanDown ^ 2) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P00AtanDown ^ 2)) = N3.frac (-453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G007082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G007082P00AtanH5_exact : hsum (-q11EdgeS001G007082P00AtanDown ^ 2) 5 1 = q11EdgeS001G007082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G007082P00AtanDown = N3.frac (21284272823) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21284272823 : Int) * (21284272823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453020269603896389329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P00AtanDown ^ 2) = (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) := pow_two q11EdgeS001G007082P00AtanDown
  have hBridge8 : (q11EdgeS001G007082P00AtanDown ^ 2) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P00AtanDown ^ 2)) = N3.frac (-453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-453020269603896389329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH6)) = q11EdgeS001G007082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P00AtanDown ^ 2) 5 0 q11EdgeS001G007082P00AtanH6 q11EdgeS001G007082P00AtanH5 q11EdgeS001G007082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bf77330ee2638d13 : q11EdgeS001G007082P00AtanH4 = N3.frac (301860801955799560267093) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P00AtanH4_exact : hsum (-q11EdgeS001G007082P00AtanDown ^ 2) 4 2 = q11EdgeS001G007082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G007082P00AtanDown = N3.frac (21284272823) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21284272823 : Int) * (21284272823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453020269603896389329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P00AtanDown ^ 2) = (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) := pow_two q11EdgeS001G007082P00AtanDown
  have hBridge8 : (q11EdgeS001G007082P00AtanDown ^ 2) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P00AtanDown ^ 2)) = N3.frac (-453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P00AtanH4 = N3.frac (301860801955799560267093) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf77330ee2638d13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-453020269603896389329 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-41183660873081489939 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH5) = N3.frac (-41183660873081489939) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-41183660873081489939 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301860801955799560267093 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH5)) = N3.frac (301860801955799560267093) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301860801955799560267093 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301860801955799560267093 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH5)) = q11EdgeS001G007082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P00AtanDown ^ 2) 4 1 q11EdgeS001G007082P00AtanH5 q11EdgeS001G007082P00AtanH4 q11EdgeS001G007082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5cefa12a104ad392 : q11EdgeS001G007082P00AtanH3 = N3.frac (821137427565438838650589311252677275801576701245) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P00AtanH3_exact : hsum (-q11EdgeS001G007082P00AtanDown ^ 2) 3 3 = q11EdgeS001G007082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G007082P00AtanDown = N3.frac (21284272823) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21284272823 : Int) * (21284272823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453020269603896389329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P00AtanDown ^ 2) = (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) := pow_two q11EdgeS001G007082P00AtanDown
  have hBridge8 : (q11EdgeS001G007082P00AtanDown ^ 2) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P00AtanDown ^ 2)) = N3.frac (-453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P00AtanH3 = N3.frac (821137427565438838650589311252677275801576701245) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5cefa12a104ad392
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P00AtanH4 = N3.frac (301860801955799560267093) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf77330ee2638d13
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-453020269603896389329 : Int) * (301860801955799560267093 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-136749061884864691283343878604560393555050597 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH4) = N3.frac (-136749061884864691283343878604560393555050597) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-136749061884864691283343878604560393555050597 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821137427565438838650589311252677275801576701245 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH4)) = N3.frac (821137427565438838650589311252677275801576701245) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821137427565438838650589311252677275801576701245 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821137427565438838650589311252677275801576701245 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH4)) = q11EdgeS001G007082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P00AtanDown ^ 2) 3 2 q11EdgeS001G007082P00AtanH4 q11EdgeS001G007082P00AtanH3 q11EdgeS001G007082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7de4ac6583e81028 : q11EdgeS001G007082P00AtanH2 = N3.frac (1737380119897134349206367430512196981606892709863621398855795574202349567) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P00AtanH2_exact : hsum (-q11EdgeS001G007082P00AtanDown ^ 2) 2 4 = q11EdgeS001G007082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G007082P00AtanDown = N3.frac (21284272823) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21284272823 : Int) * (21284272823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453020269603896389329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P00AtanDown ^ 2) = (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) := pow_two q11EdgeS001G007082P00AtanDown
  have hBridge8 : (q11EdgeS001G007082P00AtanDown ^ 2) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P00AtanDown ^ 2)) = N3.frac (-453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P00AtanH2 = N3.frac (1737380119897134349206367430512196981606892709863621398855795574202349567) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7de4ac6583e81028
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P00AtanH3 = N3.frac (821137427565438838650589311252677275801576701245) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5cefa12a104ad392
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-453020269603896389329 : Int) * (821137427565438838650589311252677275801576701245 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-371991898817545045438209356322686482157350224663202609032106039014605 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH3) = N3.frac (-371991898817545045438209356322686482157350224663202609032106039014605) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-371991898817545045438209356322686482157350224663202609032106039014605 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1737380119897134349206367430512196981606892709863621398855795574202349567 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH3)) = N3.frac (1737380119897134349206367430512196981606892709863621398855795574202349567) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1737380119897134349206367430512196981606892709863621398855795574202349567 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1737380119897134349206367430512196981606892709863621398855795574202349567 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH3)) = q11EdgeS001G007082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P00AtanDown ^ 2) 2 3 q11EdgeS001G007082P00AtanH3 q11EdgeS001G007082P00AtanH2 q11EdgeS001G007082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a6b1c77dd28976a8 : q11EdgeS001G007082P00AtanH1 = N3.frac (875301364291615526345828648616842137712644565097881691222221742308320876421734939869615956899537) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P00AtanH1_exact : hsum (-q11EdgeS001G007082P00AtanDown ^ 2) 1 5 = q11EdgeS001G007082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G007082P00AtanDown = N3.frac (21284272823) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21284272823 : Int) * (21284272823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453020269603896389329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P00AtanDown ^ 2) = (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) := pow_two q11EdgeS001G007082P00AtanDown
  have hBridge8 : (q11EdgeS001G007082P00AtanDown ^ 2) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P00AtanDown ^ 2)) = N3.frac (-453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P00AtanH1 = N3.frac (875301364291615526345828648616842137712644565097881691222221742308320876421734939869615956899537) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a6b1c77dd28976a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P00AtanH2 = N3.frac (1737380119897134349206367430512196981606892709863621398855795574202349567) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7de4ac6583e81028
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-453020269603896389329 : Int) * (1737380119897134349206367430512196981606892709863621398855795574202349567 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-787068410320249636504473054263221792370961649964171451369542150011432980480910725739586570543 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH2) = N3.frac (-787068410320249636504473054263221792370961649964171451369542150011432980480910725739586570543) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-787068410320249636504473054263221792370961649964171451369542150011432980480910725739586570543 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (875301364291615526345828648616842137712644565097881691222221742308320876421734939869615956899537 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH2)) = N3.frac (875301364291615526345828648616842137712644565097881691222221742308320876421734939869615956899537) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (875301364291615526345828648616842137712644565097881691222221742308320876421734939869615956899537 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (875301364291615526345828648616842137712644565097881691222221742308320876421734939869615956899537 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH2)) = q11EdgeS001G007082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P00AtanDown ^ 2) 1 4 q11EdgeS001G007082P00AtanH2 q11EdgeS001G007082P00AtanH1 q11EdgeS001G007082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_11c32f54cac45b67 : q11EdgeS001G007082P00AtanH0 = N3.frac (793947915659276654925885230229282424212970187970058726614939382950320070925859481351061336913113434658540653604693569887) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P00AtanH0_exact : hsum (-q11EdgeS001G007082P00AtanDown ^ 2) 0 6 = q11EdgeS001G007082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G007082P00AtanDown = N3.frac (21284272823) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21284272823 : Int) * (21284272823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453020269603896389329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P00AtanDown ^ 2) = (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) := pow_two q11EdgeS001G007082P00AtanDown
  have hBridge8 : (q11EdgeS001G007082P00AtanDown ^ 2) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P00AtanDown ^ 2)) = N3.frac (-453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P00AtanH0 = N3.frac (793947915659276654925885230229282424212970187970058726614939382950320070925859481351061336913113434658540653604693569887) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_11c32f54cac45b67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P00AtanH1 = N3.frac (875301364291615526345828648616842137712644565097881691222221742308320876421734939869615956899537) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a6b1c77dd28976a8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-453020269603896389329 : Int) * (875301364291615526345828648616842137712644565097881691222221742308320876421734939869615956899537 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-396529260036045993660218189612830097437355722524678210898212079273679987524284575050270785366464660120966679891840673 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH1) = N3.frac (-396529260036045993660218189612830097437355722524678210898212079273679987524284575050270785366464660120966679891840673) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-396529260036045993660218189612830097437355722524678210898212079273679987524284575050270785366464660120966679891840673 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (793947915659276654925885230229282424212970187970058726614939382950320070925859481351061336913113434658540653604693569887 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH1)) = N3.frac (793947915659276654925885230229282424212970187970058726614939382950320070925859481351061336913113434658540653604693569887) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (793947915659276654925885230229282424212970187970058726614939382950320070925859481351061336913113434658540653604693569887 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (793947915659276654925885230229282424212970187970058726614939382950320070925859481351061336913113434658540653604693569887 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P00AtanDown ^ 2)) * q11EdgeS001G007082P00AtanH1)) = q11EdgeS001G007082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P00AtanDown ^ 2) 0 5 q11EdgeS001G007082P00AtanH1 q11EdgeS001G007082P00AtanH0 q11EdgeS001G007082P00AtanH1_exact hBridge33
theorem q11EdgeS001G007082P00AtanP0_exact : (q11EdgeS001G007082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G007082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_74353df92da35d76 : q11EdgeS001G007082P00AtanP1 = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P00AtanP1_exact : (q11EdgeS001G007082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G007082P00AtanP1 = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_74353df92da35d76
  have hBridge2 : q11EdgeS001G007082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P00AtanDown = N3.frac (21284272823) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21284272823 : Int) * (21284272823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453020269603896389329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P00AtanDown ^ 2) = (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) := pow_two q11EdgeS001G007082P00AtanDown
  have hBridge10 : (q11EdgeS001G007082P00AtanDown ^ 2) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (453020269603896389329 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453020269603896389329 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P00AtanP0 * (q11EdgeS001G007082P00AtanDown ^ 2)) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (453020269603896389329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (453020269603896389329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P00AtanP0 * (q11EdgeS001G007082P00AtanDown ^ 2)) = q11EdgeS001G007082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P00AtanDown ^ 2) 0 q11EdgeS001G007082P00AtanP0 q11EdgeS001G007082P00AtanP1 q11EdgeS001G007082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2b79180b02f7d23d : q11EdgeS001G007082P00AtanP2 = N3.frac (205227364671986970848595468046603145070241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P00AtanP2_exact : (q11EdgeS001G007082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G007082P00AtanP2 = N3.frac (205227364671986970848595468046603145070241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b79180b02f7d23d
  have hBridge2 : q11EdgeS001G007082P00AtanP1 = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_74353df92da35d76
  have hBridge3 : q11EdgeS001G007082P00AtanDown = N3.frac (21284272823) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21284272823 : Int) * (21284272823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453020269603896389329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P00AtanDown ^ 2) = (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) := pow_two q11EdgeS001G007082P00AtanDown
  have hBridge10 : (q11EdgeS001G007082P00AtanDown ^ 2) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (453020269603896389329 : Int) * (453020269603896389329 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (205227364671986970848595468046603145070241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P00AtanP1 * (q11EdgeS001G007082P00AtanDown ^ 2)) = N3.frac (205227364671986970848595468046603145070241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205227364671986970848595468046603145070241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (205227364671986970848595468046603145070241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P00AtanP1 * (q11EdgeS001G007082P00AtanDown ^ 2)) = q11EdgeS001G007082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P00AtanDown ^ 2) 1 q11EdgeS001G007082P00AtanP1 q11EdgeS001G007082P00AtanP2 q11EdgeS001G007082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dbc249264d53022f : q11EdgeS001G007082P00AtanP3 = N3.frac (92972156073800698815244781334251843600263033726123125987858289) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P00AtanP3_exact : (q11EdgeS001G007082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G007082P00AtanP3 = N3.frac (92972156073800698815244781334251843600263033726123125987858289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dbc249264d53022f
  have hBridge2 : q11EdgeS001G007082P00AtanP2 = N3.frac (205227364671986970848595468046603145070241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b79180b02f7d23d
  have hBridge3 : q11EdgeS001G007082P00AtanDown = N3.frac (21284272823) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21284272823 : Int) * (21284272823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453020269603896389329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P00AtanDown ^ 2) = (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) := pow_two q11EdgeS001G007082P00AtanDown
  have hBridge10 : (q11EdgeS001G007082P00AtanDown ^ 2) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205227364671986970848595468046603145070241 : Int) * (453020269603896389329 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (92972156073800698815244781334251843600263033726123125987858289 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P00AtanP2 * (q11EdgeS001G007082P00AtanDown ^ 2)) = N3.frac (92972156073800698815244781334251843600263033726123125987858289) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92972156073800698815244781334251843600263033726123125987858289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (92972156073800698815244781334251843600263033726123125987858289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P00AtanP2 * (q11EdgeS001G007082P00AtanDown ^ 2)) = q11EdgeS001G007082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P00AtanDown ^ 2) 2 q11EdgeS001G007082P00AtanP2 q11EdgeS001G007082P00AtanP3 q11EdgeS001G007082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ed33e9824de74814 : q11EdgeS001G007082P00AtanP4 = N3.frac (42118271210208725790770671009372280610601911435124832924017961666013928020823798081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P00AtanP4_exact : (q11EdgeS001G007082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G007082P00AtanP4 = N3.frac (42118271210208725790770671009372280610601911435124832924017961666013928020823798081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ed33e9824de74814
  have hBridge2 : q11EdgeS001G007082P00AtanP3 = N3.frac (92972156073800698815244781334251843600263033726123125987858289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dbc249264d53022f
  have hBridge3 : q11EdgeS001G007082P00AtanDown = N3.frac (21284272823) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21284272823 : Int) * (21284272823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453020269603896389329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P00AtanDown ^ 2) = (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) := pow_two q11EdgeS001G007082P00AtanDown
  have hBridge10 : (q11EdgeS001G007082P00AtanDown ^ 2) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92972156073800698815244781334251843600263033726123125987858289 : Int) * (453020269603896389329 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (42118271210208725790770671009372280610601911435124832924017961666013928020823798081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P00AtanP3 * (q11EdgeS001G007082P00AtanDown ^ 2)) = N3.frac (42118271210208725790770671009372280610601911435124832924017961666013928020823798081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42118271210208725790770671009372280610601911435124832924017961666013928020823798081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (42118271210208725790770671009372280610601911435124832924017961666013928020823798081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P00AtanP3 * (q11EdgeS001G007082P00AtanDown ^ 2)) = q11EdgeS001G007082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P00AtanDown ^ 2) 3 q11EdgeS001G007082P00AtanP3 q11EdgeS001G007082P00AtanP4 q11EdgeS001G007082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4faf5c4e44ed2456 : q11EdgeS001G007082P00AtanP5 = N3.frac (19080430578898784412506787767472580618188818349775117612876396783968146282988379151856294574232059077649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P00AtanP5_exact : (q11EdgeS001G007082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G007082P00AtanP5 = N3.frac (19080430578898784412506787767472580618188818349775117612876396783968146282988379151856294574232059077649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4faf5c4e44ed2456
  have hBridge2 : q11EdgeS001G007082P00AtanP4 = N3.frac (42118271210208725790770671009372280610601911435124832924017961666013928020823798081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ed33e9824de74814
  have hBridge3 : q11EdgeS001G007082P00AtanDown = N3.frac (21284272823) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21284272823 : Int) * (21284272823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453020269603896389329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P00AtanDown ^ 2) = (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) := pow_two q11EdgeS001G007082P00AtanDown
  have hBridge10 : (q11EdgeS001G007082P00AtanDown ^ 2) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42118271210208725790770671009372280610601911435124832924017961666013928020823798081 : Int) * (453020269603896389329 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (19080430578898784412506787767472580618188818349775117612876396783968146282988379151856294574232059077649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P00AtanP4 * (q11EdgeS001G007082P00AtanDown ^ 2)) = N3.frac (19080430578898784412506787767472580618188818349775117612876396783968146282988379151856294574232059077649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19080430578898784412506787767472580618188818349775117612876396783968146282988379151856294574232059077649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (19080430578898784412506787767472580618188818349775117612876396783968146282988379151856294574232059077649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P00AtanP4 * (q11EdgeS001G007082P00AtanDown ^ 2)) = q11EdgeS001G007082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P00AtanDown ^ 2) 4 q11EdgeS001G007082P00AtanP4 q11EdgeS001G007082P00AtanP5 q11EdgeS001G007082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_03dcc621b3ebba6c : q11EdgeS001G007082P00AtanP6 = N3.frac (8643821805011156171766449122406373564256881048941354015482156860366354132356656820493904843233923553040195707530249146007521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P00AtanP6_exact : (q11EdgeS001G007082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G007082P00AtanP6 = N3.frac (8643821805011156171766449122406373564256881048941354015482156860366354132356656820493904843233923553040195707530249146007521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_03dcc621b3ebba6c
  have hBridge2 : q11EdgeS001G007082P00AtanP5 = N3.frac (19080430578898784412506787767472580618188818349775117612876396783968146282988379151856294574232059077649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4faf5c4e44ed2456
  have hBridge3 : q11EdgeS001G007082P00AtanDown = N3.frac (21284272823) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21284272823 : Int) * (21284272823 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (453020269603896389329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P00AtanDown ^ 2) = (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanDown) := pow_two q11EdgeS001G007082P00AtanDown
  have hBridge10 : (q11EdgeS001G007082P00AtanDown ^ 2) = N3.frac (453020269603896389329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19080430578898784412506787767472580618188818349775117612876396783968146282988379151856294574232059077649 : Int) * (453020269603896389329 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8643821805011156171766449122406373564256881048941354015482156860366354132356656820493904843233923553040195707530249146007521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P00AtanP5 * (q11EdgeS001G007082P00AtanDown ^ 2)) = N3.frac (8643821805011156171766449122406373564256881048941354015482156860366354132356656820493904843233923553040195707530249146007521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8643821805011156171766449122406373564256881048941354015482156860366354132356656820493904843233923553040195707530249146007521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8643821805011156171766449122406373564256881048941354015482156860366354132356656820493904843233923553040195707530249146007521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P00AtanP5 * (q11EdgeS001G007082P00AtanDown ^ 2)) = q11EdgeS001G007082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P00AtanDown ^ 2) 5 q11EdgeS001G007082P00AtanP5 q11EdgeS001G007082P00AtanP6 q11EdgeS001G007082P00AtanP5_exact hBridge19
def q11EdgeS001G007082P00AtanSeries : QI := ⟨((66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427 : Rat) / (4095 * 2 ^ 507)), ((66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS001G007082P00AtanShifted : QI := ⟨((66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427 : Rat) / (4095 * 2 ^ 507)), ((66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS001G007082P00AtanPositive : QI := ⟨((50139366474671116585347521592291977631828727436500745250406461286235345210364539775746371946730203116800946560786451390632078843106305420728689316823158213626966818475111 : Rat) / (78105926513671875 * 2 ^ 507)), ((50139366474700880633481783972709027831540051996447260436209495626951622450344525721366944228162202261902286069793528861447539663065781131877658778551177162908929468871577 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS001G007082P00AtanValue : QI := ⟨((421140382587 : Rat) / 274877906944), ((842280765175 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_42ccb4b8f9ce80c1 : q11EdgeS001G007082P00AtanSeries.lo = N3.frac (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d4473e7c7c75fdc : q11EdgeS001G007082P00AtanSeries.hi = N3.frac (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P00AtanSeries_exact : atser q11EdgeS001G007082P00AtanRatio = q11EdgeS001G007082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G007082P00AtanRatio q11EdgeS001G007082P00AtanDown q11EdgeS001G007082P00AtanUp q11EdgeS001G007082P00AtanH0 q11EdgeS001G007082P00AtanP6 q11EdgeS001G007082P00AtanSeries
    q11EdgeS001G007082P00AtanDown_exact q11EdgeS001G007082P00AtanUp_exact q11EdgeS001G007082P00AtanH0_exact q11EdgeS001G007082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P00AtanDown = N3.frac (21284272823) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G007082P00AtanUp = N3.frac (42568545647) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G007082P00AtanH0 = N3.frac (793947915659276654925885230229282424212970187970058726614939382950320070925859481351061336913113434658540653604693569887) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_11c32f54cac45b67
  have hBridge7 : q11EdgeS001G007082P00AtanP6 = N3.frac (8643821805011156171766449122406373564256881048941354015482156860366354132356656820493904843233923553040195707530249146007521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_03dcc621b3ebba6c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (21284272823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21284272823 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G007082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (21284272823 : Int) * (793947915659276654925885230229282424212970187970058726614939382950320070925859481351061336913113434658540653604693569887 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (16898604044144238234277368084986213960467678535920322492604341094321887044758703406837270135465826989618963118359036334788725281001 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanH0) = N3.frac (16898604044144238234277368084986213960467678535920322492604341094321887044758703406837270135465826989618963118359036334788725281001) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21284272823 : Int) * (8643821805011156171766449122406373564256881048941354015482156860366354132356656820493904843233923553040195707530249146007521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (183977461531253756518537352959246177215698377500726194192548792504518597082912535707576008291991874511633036524387338348786838173901783 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanP6) = N3.frac (183977461531253756518537352959246177215698377500726194192548792504518597082912535707576008291991874511633036524387338348786838173901783) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (183977461531253756518537352959246177215698377500726194192548792504518597082912535707576008291991874511633036524387338348786838173901783 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (183977461531253756518537352959246177215698377500726194192548792504518597082912535707576008291991874511633036524387338348786838173901783 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanP6) / (13 : Rat)) = N3.frac (183977461531253756518537352959246177215698377500726194192548792504518597082912535707576008291991874511633036524387338348786838173901783) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((16898604044144238234277368084986213960467678535920322492604341094321887044758703406837270135465826989618963118359036334788725281001 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (183977461531253756518537352959246177215698377500726194192548792504518597082912535707576008291991874511633036524387338348786838173901783 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanH0) - ((q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanP6) / (13 : Rat))) = N3.frac (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((16898604044144238234277368084986213960467678535920322492604341094321887044758703406837270135465826989618963118359036334788725281001 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (183977461531253756518537352959246177215698377500726194192548792504518597082912535707576008291991874511633036524387338348786838173901783 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (66394765919333021419194933109470635469877840158879098645748165168037757722089398731223964707823235884292596065681822844973943507769314252403161533212088717 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanH0) + ((q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanP6) / (13 : Rat))) = N3.frac (66394765919333021419194933109470635469877840158879098645748165168037757722089398731223964707823235884292596065681822844973943507769314252403161533212088717) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42568545647 : Int) * 549755813888 - (21284272823 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G007082P00AtanUp - q11EdgeS001G007082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((66394765919333021419194933109470635469877840158879098645748165168037757722089398731223964707823235884292596065681822844973943507769314252403161533212088717 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanH0) + ((q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P00AtanUp - q11EdgeS001G007082P00AtanDown)) = N3.frac (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G007082P00AtanSeries.lo = N3.frac (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42ccb4b8f9ce80c1
  have hBridge52 : q11EdgeS001G007082P00AtanSeries.hi = N3.frac (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d4473e7c7c75fdc
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanH0) - ((q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanP6) / (13 : Rat))) = q11EdgeS001G007082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanH0) + ((q11EdgeS001G007082P00AtanDown * q11EdgeS001G007082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P00AtanUp - q11EdgeS001G007082P00AtanDown)) = q11EdgeS001G007082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b756e24a6e417f24 : q11EdgeS001G007082P00AtanShifted.lo = N3.frac (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8926d250e190b20 : q11EdgeS001G007082P00AtanShifted.hi = N3.frac (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P00AtanShifted_exact : atanS q11EdgeS001G007082P00AtanReduced = q11EdgeS001G007082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G007082P00AtanReduced q11EdgeS001G007082P00AtanRatio q11EdgeS001G007082P00AtanIndex q11EdgeS001G007082P00AtanSeries q11EdgeS001G007082P00AtanShifted
    q11EdgeS001G007082P00AtanIndex_exact q11EdgeS001G007082P00AtanRatio_exact q11EdgeS001G007082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P00AtanSeries.lo = N3.frac (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42ccb4b8f9ce80c1
  have hBridge5 : q11EdgeS001G007082P00AtanSeries.hi = N3.frac (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d4473e7c7c75fdc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G007082P00AtanSeries.lo) = N3.frac (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G007082P00AtanSeries.hi) = N3.frac (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G007082P00AtanShifted.lo = N3.frac (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b756e24a6e417f24
  have hBridge17 : q11EdgeS001G007082P00AtanShifted.hi = N3.frac (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8926d250e190b20
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G007082P00AtanSeries.lo) = q11EdgeS001G007082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G007082P00AtanSeries.hi) = q11EdgeS001G007082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G007082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d098825498a14b49 : q11EdgeS001G007082P00AtanPositive.lo = N3.frac (50139366474671116585347521592291977631828727436500745250406461286235345210364539775746371946730203116800946560786451390632078843106305420728689316823158213626966818475111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5534042bd3d33f84 : q11EdgeS001G007082P00AtanPositive.hi = N3.frac (50139366474700880633481783972709027831540051996447260436209495626951622450344525721366944228162202261902286069793528861447539663065781131877658778551177162908929468871577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P00AtanPositive_exact : atanP q11EdgeS001G007082P00AtanMagnitude = q11EdgeS001G007082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G007082P00AtanMagnitude q11EdgeS001G007082P00AtanReduced q11EdgeS001G007082P00AtanShifted q11EdgeS001G007082P00AtanPositive
    q11EdgeS001G007082P00AtanReduced_exact q11EdgeS001G007082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P00AtanMagnitude = N3.frac (10779341733192340272759) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (1 : Int) * 417331557950000000000 < (10779341733192340272759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10362010175242340272758 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G007082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G007082P00AtanShifted.lo = N3.frac (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b756e24a6e417f24
  have hBridge24 : q11EdgeS001G007082P00AtanShifted.hi = N3.frac (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8926d250e190b20
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (66394765920893514621531845730016001760893833325632090515158938710856147339968536581622761120712964093770745433589475589473718913135141823253587012744468877 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50139366474671116585347521592291977631828727436500745250406461286235345210364539775746371946730203116800946560786451390632078843106305420728689316823158213626966818475111 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P00AtanShifted.hi) = N3.frac (50139366474671116585347521592291977631828727436500745250406461286235345210364539775746371946730203116800946560786451390632078843106305420728689316823158213626966818475111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (66394765919333021303289132344780768863199307794554006999858187342580255380783659453377248545588338388519710841726941902645130497405291092667453483653965427 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50139366474700880633481783972709027831540051996447260436209495626951622450344525721366944228162202261902286069793528861447539663065781131877658778551177162908929468871577 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P00AtanShifted.lo) = N3.frac (50139366474700880633481783972709027831540051996447260436209495626951622450344525721366944228162202261902286069793528861447539663065781131877658778551177162908929468871577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G007082P00AtanPositive.lo = N3.frac (50139366474671116585347521592291977631828727436500745250406461286235345210364539775746371946730203116800946560786451390632078843106305420728689316823158213626966818475111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d098825498a14b49
  have hBridge46 : q11EdgeS001G007082P00AtanPositive.hi = N3.frac (50139366474700880633481783972709027831540051996447260436209495626951622450344525721366944228162202261902286069793528861447539663065781131877658778551177162908929468871577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5534042bd3d33f84
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (50139366474671116585347521592291977631828727436500745250406461286235345210364539775746371946730203116800946560786451390632078843106305420728689316823158213626966818475111 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50139366474671116585347521592291977631828727436500745250406461286235345210364539775746371946730203116800946560786451390632078843106305420728689316823158213626966818475111 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P00AtanShifted.hi) = q11EdgeS001G007082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (50139366474700880633481783972709027831540051996447260436209495626951622450344525721366944228162202261902286069793528861447539663065781131877658778551177162908929468871577 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50139366474700880633481783972709027831540051996447260436209495626951622450344525721366944228162202261902286069793528861447539663065781131877658778551177162908929468871577 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P00AtanShifted.lo) = q11EdgeS001G007082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G007082P00AtanValue_exact : atanI q11EdgeS001G007082P00AtanArgument = q11EdgeS001G007082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G007082P00AtanArgument q11EdgeS001G007082P00AtanMagnitude q11EdgeS001G007082P00AtanPositive q11EdgeS001G007082P00AtanValue
    q11EdgeS001G007082P00AtanMagnitude_exact q11EdgeS001G007082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P00AtanArgument = N3.frac (10779341733192340272759) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (0 : Int) * 417331557950000000000 ≤ (10779341733192340272759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10779341733192340272759 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G007082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P00AtanPositive.lo = N3.frac (50139366474671116585347521592291977631828727436500745250406461286235345210364539775746371946730203116800946560786451390632078843106305420728689316823158213626966818475111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d098825498a14b49
  have hBridge10 : q11EdgeS001G007082P00AtanPositive.hi = N3.frac (50139366474700880633481783972709027831540051996447260436209495626951622450344525721366944228162202261902286069793528861447539663065781131877658778551177162908929468871577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5534042bd3d33f84
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1684561530348 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (50139366474671116585347521592291977631828727436500745250406461286235345210364539775746371946730203116800946560786451390632078843106305420728689316823158213626966818475111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19216272445373142874843284978348796267121328906969447187197829463677402608313774740471923357811076624428429503534815545502707939849959224794712283137031431109205752283136 rfl
  have hInt13 : (50139366474671116585347521592291977631828727436500745250406461286235345210364539775746371946730203116800946560786451390632078843106305420728689316823158213626966818475111 : Int) * 1099511627776 < ((1684561530348 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13509641957299466885176275101018924749302375142215978381488884775467294404081592208373269581824122407634268180797114363634852278791155727728188889906168568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS001G007082P00AtanPositive.lo) = N3.frac (1684561530348) 1099511627776 := root129_rdn_cert (1684561530348 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1684561530350 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (50139366474700880633481783972709027831540051996447260436209495626951622450344525721366944228162202261902286069793528861447539663065781131877658778551177162908929468871577 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19216275056006578804255135727885427458537428298781395299492097133827638326796455421590090702390097618758095260047345897559957242147448361760459822877771564562749170122751 rfl
  have hInt17 : (50139366474700880633481783972709027831540051996447260436209495626951622450344525721366944228162202261902286069793528861447539663065781131877658778551177162908929468871577 : Int) * 1099511627776 ≤ (1684561530350 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13509639346666030955764424351482293557886275750404030269194617105317058685598911527255102237245101413304602424284584011577602976493666590762441350165428435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS001G007082P00AtanPositive.hi) = N3.frac (1684561530350) 1099511627776 := root129_rup_cert (1684561530350 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G007082P00AtanValue.lo = N3.frac (421140382587) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G007082P00AtanValue.hi = N3.frac (842280765175) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684561530348 : Int) * 274877906944 = (421140382587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G007082P00AtanPositive.lo) = q11EdgeS001G007082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684561530350 : Int) * 549755813888 = (842280765175 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G007082P00AtanPositive.hi) = q11EdgeS001G007082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G007082P00 : EV := ⟨⟨((-409697775383 : Rat) / 1099511627776), ((-409697775379 : Rat) / 1099511627776)⟩, ⟨((422000752989 : Rat) / 549755813888), ((844001505979 : Rat) / 1099511627776)⟩, ⟨((421140382587 : Rat) / 274877906944), ((842280765175 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G007082P00AtU_exact : edge q11EdgeS001G007082P00U q11EdgeS001G007082Y = q11EdgeS001G007082P00 := by
  refine q11Edge082_exact q11EdgeS001G007082P00U q11EdgeS001G007082Y q11EdgeS001G007082P00LogArgument q11EdgeS001G007082P00AtanArgument q11EdgeS001G007082P00LogValue q11EdgeS001G007082P00AtanValue q11EdgeS001G007082P00
    q11EdgeS001G007082P00LogArgument_exact q11EdgeS001G007082P00AtanArgument_exact q11EdgeS001G007082P00LogValue_exact q11EdgeS001G007082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P00U = N3.frac (10779341733192340272759) (5006642345846226205000) := rfl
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
  have hInt18 : (0 : Int) * 5006642345846226205000 ≤ (10779341733192340272759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10779341733192340272759 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G007082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001328469169245241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001328469169245240 rfl
  have hInt22 : (0 : Int) * 1001328469169245241 ≤ (83466311590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83466311590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G007082P00LogValue.lo = N3.frac (422000752989) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G007082P00LogValue.hi = N3.frac (844001505979) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (422000752989 : Int) * (549755813888 : Int) = (422000752989 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P00LogValue.lo) = N3.frac (422000752989) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (844001505979 : Int) * (1099511627776 : Int) = (844001505979 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P00LogValue.hi) = N3.frac (844001505979) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G007082P00AtanValue.lo = N3.frac (421140382587) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G007082P00AtanValue.hi = N3.frac (842280765175) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((422000752989 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127755060899 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P00LogValue.lo) - (1 : Rat)) = N3.frac (-127755060899) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2752430737686817663423128535040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10779341733192340272759 : Int) * (-127755060899 : Int) * (2752430737686817663423128535040000 : Int) = (-1377115459575119641226656315750341 : Int) * 5006642345846226205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1377115459575119641226656315750341) (2752430737686817663423128535040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150336513817826299549319168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83466311590000000 : Int) * (421140382587 : Int) * (2150336513817826299549319168 : Int) = (274617456219830877213515625 : Int) * 1001328469169245241 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G007082Y * q11EdgeS001G007082P00AtanValue.lo) = N3.frac (274617456219830877213515625) (2150336513817826299549319168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2752430737686817663423128535040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150336513817826299549319168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2752430737686817663423128535040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1377115459575119641226656315750341 : Int) * 2150336513817826299549319168 + (274617456219830877213515625 : Int) * 2752430737686817663423128535040000) * (2752430737686817663423128535040000 : Int) = (-1025605115613736118393356315750341 : Int) * 2752430737686817663423128535040000 * 2150336513817826299549319168 := rfl
  have hBridge57 : ((q11EdgeS001G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P00AtanValue.lo)) = N3.frac (-1025605115613736118393356315750341) (2752430737686817663423128535040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((844001505979 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255510121797 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P00LogValue.hi) - (1 : Rat)) = N3.frac (-255510121797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5504861475373635326846257070080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10779341733192340272759 : Int) * (-255510121797 : Int) * (5504861475373635326846257070080000 : Int) = (-2754230919139459940720120291227923 : Int) * 5006642345846226205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2754230919139459940720120291227923) (5504861475373635326846257070080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (83466311590000000 : Int) * (842280765175 : Int) * (4300673027635652599098638336 : Int) = (549234912440313834986328125 : Int) * 1001328469169245241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G007082Y * q11EdgeS001G007082P00AtanValue.hi) = N3.frac (549234912440313834986328125) (4300673027635652599098638336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5504861475373635326846257070080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5504861475373635326846257070080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2754230919139459940720120291227923 : Int) * 4300673027635652599098638336 + (549234912440313834986328125 : Int) * 5504861475373635326846257070080000) * (5504861475373635326846257070080000 : Int) = (-2051210231215858231937620291227923 : Int) * 5504861475373635326846257070080000 * 4300673027635652599098638336 := rfl
  have hBridge77 : ((q11EdgeS001G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P00AtanValue.hi)) = N3.frac (-2051210231215858231937620291227923) (5504861475373635326846257070080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2752430737686817663423128535040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-409697775383 : Int) * 2752430737686817663423128535040000 ≤ (-1025605115613736118393356315750341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2227143269602752841328105183248384 rfl
  have hInt80 : (-1025605115613736118393356315750341 : Int) * 1099511627776 < ((-409697775383 : Int)+1) * 2752430737686817663423128535040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 525287468084064822095023351791615 rfl
  have hBridge81 : (rdn ((q11EdgeS001G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P00AtanValue.lo))) = N3.frac (-409697775383) 1099511627776 := root129_rdn_cert (-409697775383 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5504861475373635326846257070080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-409697775379 : Int)-1) * 5504861475373635326846257070080000 < (-2051210231215858231937620291227923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 709435489708475991551967076810751 rfl
  have hInt84 : (-2051210231215858231937620291227923 : Int) * 1099511627776 ≤ (-409697775379 : Int) * 5504861475373635326846257070080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4795425985665159335294289993269248 rfl
  have hBridge85 : (rup ((q11EdgeS001G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P00AtanValue.hi))) = N3.frac (-409697775379) 1099511627776 := root129_rup_cert (-409697775379 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G007082P00.g.lo = N3.frac (-409697775383) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-409697775383 : Int) * 1099511627776 = (-409697775383 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P00AtanValue.lo))) = q11EdgeS001G007082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G007082P00.g.hi = N3.frac (-409697775379) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-409697775379 : Int) * 1099511627776 = (-409697775379 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P00AtanValue.hi))) = q11EdgeS001G007082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G007082P00.l.lo = N3.frac (422000752989) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (422000752989 : Int) * 549755813888 = (422000752989 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P00LogValue.lo) = q11EdgeS001G007082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G007082P00.l.hi = N3.frac (844001505979) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (844001505979 : Int) * 1099511627776 = (844001505979 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P00LogValue.hi) = q11EdgeS001G007082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G007082P00.a.lo = N3.frac (421140382587) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (421140382587 : Int) * 274877906944 = (421140382587 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G007082P00AtanValue.lo = q11EdgeS001G007082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G007082P00.a.hi = N3.frac (842280765175) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (842280765175 : Int) * 549755813888 = (842280765175 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G007082P00AtanValue.hi = q11EdgeS001G007082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G007082P00_exact : edge (q11EdgeS001G007082X - pinnedEdge 0) q11EdgeS001G007082Y = q11EdgeS001G007082P00 := by
  rw [q11EdgeS001G007082P00U_exact]
  exact q11EdgeS001G007082P00AtU_exact

end Li2Lean.P0.Q11Data
end
