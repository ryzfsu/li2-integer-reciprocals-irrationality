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
def q11EdgeS001G007082P02U : Rat := ((9527681146730783721509 : Rat) / 5006642345846226205000)
def q11EdgeS001G007082P02LogArgument : Rat := ((90950873663030196095186572786250543669237081 : Rat) / 25066467579220602928519400240028702025000000)
def q11EdgeS001G007082P02AtanArgument : Rat := ((9527681146730783721509 : Rat) / 417331557950000000000)
theorem q11EdgeS001G007082P02U_exact : q11EdgeS001G007082X - pinnedEdge 2 = q11EdgeS001G007082P02U := by
  have hBridge1 : q11EdgeS001G007082X = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031002319653896824009 : Int) * 32 - (16 : Int) * 5006642345846226205000) * (5006642345846226205000 : Int) = (9527681146730783721509 : Int) * 5006642345846226205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G007082X - pinnedEdge 2) = N3.frac (9527681146730783721509) (5006642345846226205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G007082P02U = N3.frac (9527681146730783721509) (5006642345846226205000) := rfl
  have hInt9 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9527681146730783721509 : Int) * 5006642345846226205000 = (9527681146730783721509 : Int) * 5006642345846226205000 := rfl
  have hBridge12 : (q11EdgeS001G007082X - pinnedEdge 2) = q11EdgeS001G007082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G007082P02LogArgument_exact : q11EdgeS001G007082P02U ^ 2 + q11EdgeS001G007082Y ^ 2 = q11EdgeS001G007082P02LogArgument := by
  have hBridge1 : q11EdgeS001G007082P02U = N3.frac (9527681146730783721509) (5006642345846226205000) := rfl
  have hInt2 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9527681146730783721509 : Int) * (9527681146730783721509 : Int) * (25066467579220602928519400240028702025000000 : Int) = (90776708033769221886984072786250543669237081 : Int) * 5006642345846226205000 * 5006642345846226205000 := rfl
  have hBridge6 : (q11EdgeS001G007082P02U * q11EdgeS001G007082P02U) = N3.frac (90776708033769221886984072786250543669237081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P02U ^ 2) = (q11EdgeS001G007082P02U * q11EdgeS001G007082P02U) := pow_two q11EdgeS001G007082P02U
  have hBridge8 : (q11EdgeS001G007082P02U ^ 2) = N3.frac (90776708033769221886984072786250543669237081) (25066467579220602928519400240028702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90776708033769221886984072786250543669237081 : Int) * 1002658703168824117140776009601148081 + (6966625170438968328100000000000000 : Int) * 25066467579220602928519400240028702025000000) * (25066467579220602928519400240028702025000000 : Int) = (90950873663030196095186572786250543669237081 : Int) * 25066467579220602928519400240028702025000000 * 1002658703168824117140776009601148081 := rfl
  have hBridge21 : ((q11EdgeS001G007082P02U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = N3.frac (90950873663030196095186572786250543669237081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G007082P02LogArgument = N3.frac (90950873663030196095186572786250543669237081) (25066467579220602928519400240028702025000000) := rfl
  have hInt23 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90950873663030196095186572786250543669237081 : Int) * 25066467579220602928519400240028702025000000 = (90950873663030196095186572786250543669237081 : Int) * 25066467579220602928519400240028702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G007082P02U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = q11EdgeS001G007082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G007082P02AtanArgument_exact : q11EdgeS001G007082P02U / q11EdgeS001G007082Y = q11EdgeS001G007082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G007082P02U = N3.frac (9527681146730783721509) (5006642345846226205000) := rfl
  have hBridge2 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83466311590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9527681146730783721509 : Int) * 1001328469169245241 * (417331557950000000000 : Int) = (9527681146730783721509 : Int) * 5006642345846226205000 * (83466311590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G007082P02U / q11EdgeS001G007082Y) = N3.frac (9527681146730783721509) (417331557950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G007082P02AtanArgument = N3.frac (9527681146730783721509) (417331557950000000000) := rfl
  have hInt10 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9527681146730783721509 : Int) * 417331557950000000000 = (9527681146730783721509 : Int) * 417331557950000000000 := rfl
  have hBridge13 : (q11EdgeS001G007082P02U / q11EdgeS001G007082Y) = q11EdgeS001G007082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G007082P02LogK : Int := 2
def q11EdgeS001G007082P02LogDown : Rat := ((997363737359 : Rat) / 1099511627776)
def q11EdgeS001G007082P02LogUp : Rat := ((62335233585 : Rat) / 68719476736)
def q11EdgeS001G007082P02LogY : Rat := ((-102147890417 : Rat) / 2096875365135)
theorem q11EdgeS001G007082P02LogK_exact : logRed q11EdgeS001G007082P02LogArgument = q11EdgeS001G007082P02LogK := by
  have hBridge1 : q11EdgeS001G007082P02LogArgument = N3.frac (90950873663030196095186572786250543669237081) (25066467579220602928519400240028702025000000) := rfl
  have hInt2 : (25066467579220602928519400240028702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11503296645940676439592038465642266744062679 : Int) * 90950873663030196095186572786250543669237081 + (41738425115017353617618633383096757407896335 : Int) * 25066467579220602928519400240028702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G007082P02LogArgument.num = (90950873663030196095186572786250543669237081 : Int) ∧ q11EdgeS001G007082P02LogArgument.den = (25066467579220602928519400240028702025000000 : Nat) := N3.canonical hInt2 (-11503296645940676439592038465642266744062679) (41738425115017353617618633383096757407896335) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90950873663030196095186572786250543669237081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90950873663030196095186572786250543669237081 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90950873663030196095186572786250543669237081 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (90950873663030196095186572786250543669237081 : Int) * 1 * (100265870316882411714077600960114808100000000 : Int) = (90950873663030196095186572786250543669237081 : Int) * 25066467579220602928519400240028702025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G007082P02LogArgument / pow2z (2 : Int)) = N3.frac (90950873663030196095186572786250543669237081) (100265870316882411714077600960114808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (90950873663030196095186572786250543669237081 : Int) * 3 ≤ (4 : Int) * 100265870316882411714077600960114808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128210860278439058570750685481707601392288757 rfl
  have hBridge42 : (q11EdgeS001G007082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100265870316882411714077600960114808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100265870316882411714077600960114808099999999 rfl
  have hInt45 : (2 : Int) * 100265870316882411714077600960114808100000000 ≤ (90950873663030196095186572786250543669237081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72320880355325764857404516438522014807711243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G007082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G007082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G007082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90950873663030196095186572786250543669237081 : Int) - (Nat.log2 25066467579220602928519400240028702025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G007082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G007082P02LogDown_exact : rdn (q11EdgeS001G007082P02LogArgument / pow2z q11EdgeS001G007082P02LogK) = q11EdgeS001G007082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G007082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P02LogArgument = N3.frac (90950873663030196095186572786250543669237081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100265870316882411714077600960114808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90950873663030196095186572786250543669237081 : Int) * 1 * (100265870316882411714077600960114808100000000 : Int) = (90950873663030196095186572786250543669237081 : Int) * 25066467579220602928519400240028702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P02LogArgument / pow2z q11EdgeS001G007082P02LogK) = N3.frac (90950873663030196095186572786250543669237081) (100265870316882411714077600960114808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100265870316882411714077600960114808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997363737359 : Int) * 100265870316882411714077600960114808100000000 ≤ (90950873663030196095186572786250543669237081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88994840773270275700287281192748858468761856 rfl
  have hInt18 : (90950873663030196095186572786250543669237081 : Int) * 1099511627776 < ((997363737359 : Int)+1) * 100265870316882411714077600960114808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11271029543612136013790319767365949631238143 rfl
  have hBridge19 : (rdn (q11EdgeS001G007082P02LogArgument / pow2z q11EdgeS001G007082P02LogK)) = N3.frac (997363737359) 1099511627776 := root129_rdn_cert (997363737359 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P02LogDown = N3.frac (997363737359) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997363737359 : Int) * 1099511627776 = (997363737359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G007082P02LogArgument / pow2z q11EdgeS001G007082P02LogK)) = q11EdgeS001G007082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P02LogUp_exact : rup (q11EdgeS001G007082P02LogArgument / pow2z q11EdgeS001G007082P02LogK) = q11EdgeS001G007082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G007082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P02LogArgument = N3.frac (90950873663030196095186572786250543669237081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100265870316882411714077600960114808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90950873663030196095186572786250543669237081 : Int) * 1 * (100265870316882411714077600960114808100000000 : Int) = (90950873663030196095186572786250543669237081 : Int) * 25066467579220602928519400240028702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P02LogArgument / pow2z q11EdgeS001G007082P02LogK) = N3.frac (90950873663030196095186572786250543669237081) (100265870316882411714077600960114808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100265870316882411714077600960114808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997363737360 : Int)-1) * 100265870316882411714077600960114808100000000 < (90950873663030196095186572786250543669237081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88994840773270275700287281192748858468761855 rfl
  have hInt18 : (90950873663030196095186572786250543669237081 : Int) * 1099511627776 ≤ (997363737360 : Int) * 100265870316882411714077600960114808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11271029543612136013790319767365949631238144 rfl
  have hBridge19 : (rup (q11EdgeS001G007082P02LogArgument / pow2z q11EdgeS001G007082P02LogK)) = N3.frac (997363737360) 1099511627776 := root129_rup_cert (997363737360 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P02LogUp = N3.frac (62335233585) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997363737360 : Int) * 68719476736 = (62335233585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G007082P02LogArgument / pow2z q11EdgeS001G007082P02LogK)) = q11EdgeS001G007082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P02LogY_exact : logCoordinate q11EdgeS001G007082P02LogDown = q11EdgeS001G007082P02LogY := by
  have hBridge1 : q11EdgeS001G007082P02LogDown = N3.frac (997363737359) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((997363737359 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-102147890417 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G007082P02LogDown - (1 : Rat)) = N3.frac (-102147890417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((997363737359 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2096875365135 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G007082P02LogDown + (1 : Rat)) = N3.frac (2096875365135) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-102147890417 : Int) * 1099511627776 * (2096875365135 : Int) = (-102147890417 : Int) * 1099511627776 * (2096875365135 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G007082P02LogDown - (1 : Rat)) / (q11EdgeS001G007082P02LogDown + (1 : Rat))) = N3.frac (-102147890417) (2096875365135) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G007082P02LogDown = ((q11EdgeS001G007082P02LogDown - (1 : Rat)) / (q11EdgeS001G007082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G007082P02LogDown = N3.frac (-102147890417) (2096875365135) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G007082P02LogY = N3.frac (-102147890417) (2096875365135) := rfl
  have hInt23 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-102147890417 : Int) * 2096875365135 = (-102147890417 : Int) * 2096875365135 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G007082P02LogDown = q11EdgeS001G007082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G007082P02LogH0 : Rat := ((42212350781754406685752760854742522794987914515812606821611637419584437062045884836255172176867909672905620585298652210642356 : Rat) / 42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375)
def q11EdgeS001G007082P02LogH1 : Rat := ((3202197656503231240542129229220187320740048115952633744860843947450286076209773410899736379173301829 : Rat) / 9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375)
def q11EdgeS001G007082P02LogH2 : Rat := ((437091199926249000164548480581821873757312282572368528590409842805855058336 : Rat) / 2181750957804027803422345697786313155097215448385598545126693919863852359375)
def q11EdgeS001G007082P02LogH3 : Rat := ((71017324558540723448971208828112978898303274433149 : Rat) / 496203633770852204030366781262102211252840727699375)
def q11EdgeS001G007082P02LogH4 : Rat := ((1794802110728156528635388 : Rat) / 16121916422003478436416825)
def q11EdgeS001G007082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P02LogP1 : Rat := ((10434191516643440433889 : Rat) / 4396886296910039573568225)
def q11EdgeS001G007082P02LogP2 : Rat := ((108872352605993939689085940963411264579664321 : Rat) / 19332609107955280676507796672549436802058729650625)
def q11EdgeS001G007082P02LogP3 : Rat := ((1135994977958475330050593143410952638907271947060790023910212574369 : Rat) / 85003284070286797535935546666999213834956446040997345914027035838851390625)
def q11EdgeS001G007082P02LogP4 : Rat := ((11853189161963875390622525185538989458882220228139821008195489760481448716634213040391041 : Rat) / 373749774920995473262704062987376271327908117109079769331871959774726719106847403774362534562890625)
def q11EdgeS001G007082P02LogP5 : Rat := ((123678445798933439676657166526133336666282330753449877934013884725152507630910833829151185575019429303268388449 : Rat) / 1643335263823336564857140697530122323498353945004659502598630433510181263878607133409353747026867974519872877222701650390625)
def q11EdgeS001G007082P02LogP6 : Rat := ((1290484589946876850950456891886559148822771379810372619766897281566864267827477640714344744395509128914294069376048371513442355748161 : Rat) / 7225558302733873229735492865917970437340774686116788670706852528624977851584324539069441956708710397499517217486369474722705710862749303496337890625)
theorem q11EdgeS001G007082P02LogH6_exact : hsum (q11EdgeS001G007082P02LogY ^ 2) 6 0 = q11EdgeS001G007082P02LogH6 := by
  have hBridge1 : q11EdgeS001G007082P02LogY = N3.frac (-102147890417) (2096875365135) := rfl
  have hInt2 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102147890417 : Int) * (-102147890417 : Int) * (4396886296910039573568225 : Int) = (10434191516643440433889 : Int) * 2096875365135 * 2096875365135 := rfl
  have hBridge6 : (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) = N3.frac (10434191516643440433889) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P02LogY ^ 2) = (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) := pow_two q11EdgeS001G007082P02LogY
  have hBridge8 : (q11EdgeS001G007082P02LogY ^ 2) = N3.frac (10434191516643440433889) (4396886296910039573568225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G007082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G007082P02LogH5_exact : hsum (q11EdgeS001G007082P02LogY ^ 2) 5 1 = q11EdgeS001G007082P02LogH5 := by
  have hBridge1 : q11EdgeS001G007082P02LogY = N3.frac (-102147890417) (2096875365135) := rfl
  have hInt2 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102147890417 : Int) * (-102147890417 : Int) * (4396886296910039573568225 : Int) = (10434191516643440433889 : Int) * 2096875365135 * 2096875365135 := rfl
  have hBridge6 : (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) = N3.frac (10434191516643440433889) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P02LogY ^ 2) = (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) := pow_two q11EdgeS001G007082P02LogY
  have hBridge8 : (q11EdgeS001G007082P02LogY ^ 2) = N3.frac (10434191516643440433889) (4396886296910039573568225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10434191516643440433889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4396886296910039573568225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH6)) = q11EdgeS001G007082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P02LogY ^ 2) 5 0 q11EdgeS001G007082P02LogH6 q11EdgeS001G007082P02LogH5 q11EdgeS001G007082P02LogH6_exact hBridge32
theorem q11EdgeS001G007082P02LogH4_exact : hsum (q11EdgeS001G007082P02LogY ^ 2) 4 2 = q11EdgeS001G007082P02LogH4 := by
  have hBridge1 : q11EdgeS001G007082P02LogY = N3.frac (-102147890417) (2096875365135) := rfl
  have hInt2 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102147890417 : Int) * (-102147890417 : Int) * (4396886296910039573568225 : Int) = (10434191516643440433889 : Int) * 2096875365135 * 2096875365135 := rfl
  have hBridge6 : (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) = N3.frac (10434191516643440433889) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P02LogY ^ 2) = (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) := pow_two q11EdgeS001G007082P02LogY
  have hBridge8 : (q11EdgeS001G007082P02LogY ^ 2) = N3.frac (10434191516643440433889) (4396886296910039573568225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P02LogH4 = N3.frac (1794802110728156528635388) (16121916422003478436416825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48365749266010435309250475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10434191516643440433889 : Int) * (1 : Int) * (48365749266010435309250475 : Int) = (10434191516643440433889 : Int) * 4396886296910039573568225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH5) = N3.frac (10434191516643440433889) (48365749266010435309250475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48365749266010435309250475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16121916422003478436416825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48365749266010435309250475 + (10434191516643440433889 : Int) * 9) * (16121916422003478436416825 : Int) = (1794802110728156528635388 : Int) * 9 * 48365749266010435309250475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH5)) = N3.frac (1794802110728156528635388) (16121916422003478436416825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16121916422003478436416825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16121916422003478436416825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1794802110728156528635388 : Int) * 16121916422003478436416825 = (1794802110728156528635388 : Int) * 16121916422003478436416825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH5)) = q11EdgeS001G007082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P02LogY ^ 2) 4 1 q11EdgeS001G007082P02LogH5 q11EdgeS001G007082P02LogH4 q11EdgeS001G007082P02LogH5_exact hBridge32
theorem q11EdgeS001G007082P02LogH3_exact : hsum (q11EdgeS001G007082P02LogY ^ 2) 3 3 = q11EdgeS001G007082P02LogH3 := by
  have hBridge1 : q11EdgeS001G007082P02LogY = N3.frac (-102147890417) (2096875365135) := rfl
  have hInt2 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102147890417 : Int) * (-102147890417 : Int) * (4396886296910039573568225 : Int) = (10434191516643440433889 : Int) * 2096875365135 * 2096875365135 := rfl
  have hBridge6 : (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) = N3.frac (10434191516643440433889) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P02LogY ^ 2) = (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) := pow_two q11EdgeS001G007082P02LogY
  have hBridge8 : (q11EdgeS001G007082P02LogY ^ 2) = N3.frac (10434191516643440433889) (4396886296910039573568225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P02LogH3 = N3.frac (71017324558540723448971208828112978898303274433149) (496203633770852204030366781262102211252840727699375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P02LogH4 = N3.frac (1794802110728156528635388) (16121916422003478436416825) := rfl
  have hInt19 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16121916422003478436416825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70886233395836029147195254466014601607548675385625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10434191516643440433889 : Int) * (1794802110728156528635388 : Int) * (70886233395836029147195254466014601607548675385625 : Int) = (18727308957813471682279194585482470107799863932 : Int) * 4396886296910039573568225 * 16121916422003478436416825 := rfl
  have hBridge23 : ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH4) = N3.frac (18727308957813471682279194585482470107799863932) (70886233395836029147195254466014601607548675385625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70886233395836029147195254466014601607548675385625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (496203633770852204030366781262102211252840727699375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70886233395836029147195254466014601607548675385625 + (18727308957813471682279194585482470107799863932 : Int) * 7) * (496203633770852204030366781262102211252840727699375 : Int) = (71017324558540723448971208828112978898303274433149 : Int) * 7 * 70886233395836029147195254466014601607548675385625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH4)) = N3.frac (71017324558540723448971208828112978898303274433149) (496203633770852204030366781262102211252840727699375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (496203633770852204030366781262102211252840727699375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (496203633770852204030366781262102211252840727699375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71017324558540723448971208828112978898303274433149 : Int) * 496203633770852204030366781262102211252840727699375 = (71017324558540723448971208828112978898303274433149 : Int) * 496203633770852204030366781262102211252840727699375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH4)) = q11EdgeS001G007082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P02LogY ^ 2) 3 2 q11EdgeS001G007082P02LogH4 q11EdgeS001G007082P02LogH3 q11EdgeS001G007082P02LogH4_exact hBridge32
theorem q11EdgeS001G007082P02LogH2_exact : hsum (q11EdgeS001G007082P02LogY ^ 2) 2 4 = q11EdgeS001G007082P02LogH2 := by
  have hBridge1 : q11EdgeS001G007082P02LogY = N3.frac (-102147890417) (2096875365135) := rfl
  have hInt2 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102147890417 : Int) * (-102147890417 : Int) * (4396886296910039573568225 : Int) = (10434191516643440433889 : Int) * 2096875365135 * 2096875365135 := rfl
  have hBridge6 : (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) = N3.frac (10434191516643440433889) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P02LogY ^ 2) = (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) := pow_two q11EdgeS001G007082P02LogY
  have hBridge8 : (q11EdgeS001G007082P02LogY ^ 2) = N3.frac (10434191516643440433889) (4396886296910039573568225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P02LogH2 = N3.frac (437091199926249000164548480581821873757312282572368528590409842805855058336) (2181750957804027803422345697786313155097215448385598545126693919863852359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P02LogH3 = N3.frac (71017324558540723448971208828112978898303274433149) (496203633770852204030366781262102211252840727699375) := rfl
  have hInt19 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (496203633770852204030366781262102211252840727699375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2181750957804027803422345697786313155097215448385598545126693919863852359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10434191516643440433889 : Int) * (71017324558540723448971208828112978898303274433149 : Int) * (2181750957804027803422345697786313155097215448385598545126693919863852359375 : Int) = (741008365443439480079341024559242737869192895248819565071058833084586461 : Int) * 4396886296910039573568225 * 496203633770852204030366781262102211252840727699375 := rfl
  have hBridge23 : ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH3) = N3.frac (741008365443439480079341024559242737869192895248819565071058833084586461) (2181750957804027803422345697786313155097215448385598545126693919863852359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2181750957804027803422345697786313155097215448385598545126693919863852359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2181750957804027803422345697786313155097215448385598545126693919863852359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2181750957804027803422345697786313155097215448385598545126693919863852359375 + (741008365443439480079341024559242737869192895248819565071058833084586461 : Int) * 5) * (2181750957804027803422345697786313155097215448385598545126693919863852359375 : Int) = (437091199926249000164548480581821873757312282572368528590409842805855058336 : Int) * 5 * 2181750957804027803422345697786313155097215448385598545126693919863852359375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH3)) = N3.frac (437091199926249000164548480581821873757312282572368528590409842805855058336) (2181750957804027803422345697786313155097215448385598545126693919863852359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2181750957804027803422345697786313155097215448385598545126693919863852359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2181750957804027803422345697786313155097215448385598545126693919863852359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (437091199926249000164548480581821873757312282572368528590409842805855058336 : Int) * 2181750957804027803422345697786313155097215448385598545126693919863852359375 = (437091199926249000164548480581821873757312282572368528590409842805855058336 : Int) * 2181750957804027803422345697786313155097215448385598545126693919863852359375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH3)) = q11EdgeS001G007082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P02LogY ^ 2) 2 3 q11EdgeS001G007082P02LogH3 q11EdgeS001G007082P02LogH2 q11EdgeS001G007082P02LogH3_exact hBridge32
theorem q11EdgeS001G007082P02LogH1_exact : hsum (q11EdgeS001G007082P02LogY ^ 2) 1 5 = q11EdgeS001G007082P02LogH1 := by
  have hBridge1 : q11EdgeS001G007082P02LogY = N3.frac (-102147890417) (2096875365135) := rfl
  have hInt2 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102147890417 : Int) * (-102147890417 : Int) * (4396886296910039573568225 : Int) = (10434191516643440433889 : Int) * 2096875365135 * 2096875365135 := rfl
  have hBridge6 : (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) = N3.frac (10434191516643440433889) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P02LogY ^ 2) = (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) := pow_two q11EdgeS001G007082P02LogY
  have hBridge8 : (q11EdgeS001G007082P02LogY ^ 2) = N3.frac (10434191516643440433889) (4396886296910039573568225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P02LogH1 = N3.frac (3202197656503231240542129229220187320740048115952633744860843947450286076209773410899736379173301829) (9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P02LogH2 = N3.frac (437091199926249000164548480581821873757312282572368528590409842805855058336) (2181750957804027803422345697786313155097215448385598545126693919863852359375) := rfl
  have hInt19 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2181750957804027803422345697786313155097215448385598545126693919863852359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10434191516643440433889 : Int) * (437091199926249000164548480581821873757312282572368528590409842805855058336 : Int) * (9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375 : Int) = (4560693290269969294550023661523666045723114019395718354828291599846368295634511941301361246348704 : Int) * 4396886296910039573568225 * 2181750957804027803422345697786313155097215448385598545126693919863852359375 := rfl
  have hBridge23 : ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH2) = N3.frac (4560693290269969294550023661523666045723114019395718354828291599846368295634511941301361246348704) (9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375 + (4560693290269969294550023661523666045723114019395718354828291599846368295634511941301361246348704 : Int) * 3) * (9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375 : Int) = (3202197656503231240542129229220187320740048115952633744860843947450286076209773410899736379173301829 : Int) * 3 * 9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH2)) = N3.frac (3202197656503231240542129229220187320740048115952633744860843947450286076209773410899736379173301829) (9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3202197656503231240542129229220187320740048115952633744860843947450286076209773410899736379173301829 : Int) * 9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375 = (3202197656503231240542129229220187320740048115952633744860843947450286076209773410899736379173301829 : Int) * 9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH2)) = q11EdgeS001G007082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P02LogY ^ 2) 1 4 q11EdgeS001G007082P02LogH2 q11EdgeS001G007082P02LogH1 q11EdgeS001G007082P02LogH2_exact hBridge32
theorem q11EdgeS001G007082P02LogH0_exact : hsum (q11EdgeS001G007082P02LogY ^ 2) 0 6 = q11EdgeS001G007082P02LogH0 := by
  have hBridge1 : q11EdgeS001G007082P02LogY = N3.frac (-102147890417) (2096875365135) := rfl
  have hInt2 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102147890417 : Int) * (-102147890417 : Int) * (4396886296910039573568225 : Int) = (10434191516643440433889 : Int) * 2096875365135 * 2096875365135 := rfl
  have hBridge6 : (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) = N3.frac (10434191516643440433889) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P02LogY ^ 2) = (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) := pow_two q11EdgeS001G007082P02LogY
  have hBridge8 : (q11EdgeS001G007082P02LogY ^ 2) = N3.frac (10434191516643440433889) (4396886296910039573568225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P02LogH0 = N3.frac (42212350781754406685752760854742522794987914515812606821611637419584437062045884836255172176867909672905620585298652210642356) (42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P02LogH1 = N3.frac (3202197656503231240542129229220187320740048115952633744860843947450286076209773410899736379173301829) (9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375) := rfl
  have hInt19 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10434191516643440433889 : Int) * (3202197656503231240542129229220187320740048115952633744860843947450286076209773410899736379173301829 : Int) * (42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375 : Int) = (33412343622101521086149618136049825196829927359679588246789626156451289161635078748426003178298326895550069915976517282981 : Int) * 4396886296910039573568225 * 9592910889638883813742737616675990964082975005799714079518046967551319123742416696875305053780859375 := rfl
  have hBridge23 : ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH1) = N3.frac (33412343622101521086149618136049825196829927359679588246789626156451289161635078748426003178298326895550069915976517282981) (42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375 + (33412343622101521086149618136049825196829927359679588246789626156451289161635078748426003178298326895550069915976517282981 : Int) * 1) * (42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375 : Int) = (42212350781754406685752760854742522794987914515812606821611637419584437062045884836255172176867909672905620585298652210642356 : Int) * 1 * 42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH1)) = N3.frac (42212350781754406685752760854742522794987914515812606821611637419584437062045884836255172176867909672905620585298652210642356) (42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42212350781754406685752760854742522794987914515812606821611637419584437062045884836255172176867909672905620585298652210642356 : Int) * 42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375 = (42212350781754406685752760854742522794987914515812606821611637419584437062045884836255172176867909672905620585298652210642356 : Int) * 42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P02LogY ^ 2) * q11EdgeS001G007082P02LogH1)) = q11EdgeS001G007082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P02LogY ^ 2) 0 5 q11EdgeS001G007082P02LogH1 q11EdgeS001G007082P02LogH0 q11EdgeS001G007082P02LogH1_exact hBridge32
theorem q11EdgeS001G007082P02LogP0_exact : (q11EdgeS001G007082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P02LogP0 := by
  have hBridge1 : q11EdgeS001G007082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G007082P02LogP1_exact : (q11EdgeS001G007082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P02LogP1 := by
  have hBridge1 : q11EdgeS001G007082P02LogP1 = N3.frac (10434191516643440433889) (4396886296910039573568225) := rfl
  have hBridge2 : q11EdgeS001G007082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P02LogY = N3.frac (-102147890417) (2096875365135) := rfl
  have hInt4 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102147890417 : Int) * (-102147890417 : Int) * (4396886296910039573568225 : Int) = (10434191516643440433889 : Int) * 2096875365135 * 2096875365135 := rfl
  have hBridge8 : (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) = N3.frac (10434191516643440433889) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P02LogY ^ 2) = (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) := pow_two q11EdgeS001G007082P02LogY
  have hBridge10 : (q11EdgeS001G007082P02LogY ^ 2) = N3.frac (10434191516643440433889) (4396886296910039573568225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10434191516643440433889 : Int) * (4396886296910039573568225 : Int) = (10434191516643440433889 : Int) * 1 * 4396886296910039573568225 := rfl
  have hBridge15 : (q11EdgeS001G007082P02LogP0 * (q11EdgeS001G007082P02LogY ^ 2)) = N3.frac (10434191516643440433889) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10434191516643440433889 : Int) * 4396886296910039573568225 = (10434191516643440433889 : Int) * 4396886296910039573568225 := rfl
  have hBridge19 : (q11EdgeS001G007082P02LogP0 * (q11EdgeS001G007082P02LogY ^ 2)) = q11EdgeS001G007082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P02LogY ^ 2) 0 q11EdgeS001G007082P02LogP0 q11EdgeS001G007082P02LogP1 q11EdgeS001G007082P02LogP0_exact hBridge19
theorem q11EdgeS001G007082P02LogP2_exact : (q11EdgeS001G007082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P02LogP2 := by
  have hBridge1 : q11EdgeS001G007082P02LogP2 = N3.frac (108872352605993939689085940963411264579664321) (19332609107955280676507796672549436802058729650625) := rfl
  have hBridge2 : q11EdgeS001G007082P02LogP1 = N3.frac (10434191516643440433889) (4396886296910039573568225) := rfl
  have hBridge3 : q11EdgeS001G007082P02LogY = N3.frac (-102147890417) (2096875365135) := rfl
  have hInt4 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102147890417 : Int) * (-102147890417 : Int) * (4396886296910039573568225 : Int) = (10434191516643440433889 : Int) * 2096875365135 * 2096875365135 := rfl
  have hBridge8 : (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) = N3.frac (10434191516643440433889) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P02LogY ^ 2) = (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) := pow_two q11EdgeS001G007082P02LogY
  have hBridge10 : (q11EdgeS001G007082P02LogY ^ 2) = N3.frac (10434191516643440433889) (4396886296910039573568225) := hBridge9.trans hBridge8
  have hInt11 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19332609107955280676507796672549436802058729650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10434191516643440433889 : Int) * (10434191516643440433889 : Int) * (19332609107955280676507796672549436802058729650625 : Int) = (108872352605993939689085940963411264579664321 : Int) * 4396886296910039573568225 * 4396886296910039573568225 := rfl
  have hBridge15 : (q11EdgeS001G007082P02LogP1 * (q11EdgeS001G007082P02LogY ^ 2)) = N3.frac (108872352605993939689085940963411264579664321) (19332609107955280676507796672549436802058729650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19332609107955280676507796672549436802058729650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19332609107955280676507796672549436802058729650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108872352605993939689085940963411264579664321 : Int) * 19332609107955280676507796672549436802058729650625 = (108872352605993939689085940963411264579664321 : Int) * 19332609107955280676507796672549436802058729650625 := rfl
  have hBridge19 : (q11EdgeS001G007082P02LogP1 * (q11EdgeS001G007082P02LogY ^ 2)) = q11EdgeS001G007082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P02LogY ^ 2) 1 q11EdgeS001G007082P02LogP1 q11EdgeS001G007082P02LogP2 q11EdgeS001G007082P02LogP1_exact hBridge19
theorem q11EdgeS001G007082P02LogP3_exact : (q11EdgeS001G007082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P02LogP3 := by
  have hBridge1 : q11EdgeS001G007082P02LogP3 = N3.frac (1135994977958475330050593143410952638907271947060790023910212574369) (85003284070286797535935546666999213834956446040997345914027035838851390625) := rfl
  have hBridge2 : q11EdgeS001G007082P02LogP2 = N3.frac (108872352605993939689085940963411264579664321) (19332609107955280676507796672549436802058729650625) := rfl
  have hBridge3 : q11EdgeS001G007082P02LogY = N3.frac (-102147890417) (2096875365135) := rfl
  have hInt4 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102147890417 : Int) * (-102147890417 : Int) * (4396886296910039573568225 : Int) = (10434191516643440433889 : Int) * 2096875365135 * 2096875365135 := rfl
  have hBridge8 : (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) = N3.frac (10434191516643440433889) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P02LogY ^ 2) = (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) := pow_two q11EdgeS001G007082P02LogY
  have hBridge10 : (q11EdgeS001G007082P02LogY ^ 2) = N3.frac (10434191516643440433889) (4396886296910039573568225) := hBridge9.trans hBridge8
  have hInt11 : (19332609107955280676507796672549436802058729650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85003284070286797535935546666999213834956446040997345914027035838851390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108872352605993939689085940963411264579664321 : Int) * (10434191516643440433889 : Int) * (85003284070286797535935546666999213834956446040997345914027035838851390625 : Int) = (1135994977958475330050593143410952638907271947060790023910212574369 : Int) * 19332609107955280676507796672549436802058729650625 * 4396886296910039573568225 := rfl
  have hBridge15 : (q11EdgeS001G007082P02LogP2 * (q11EdgeS001G007082P02LogY ^ 2)) = N3.frac (1135994977958475330050593143410952638907271947060790023910212574369) (85003284070286797535935546666999213834956446040997345914027035838851390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85003284070286797535935546666999213834956446040997345914027035838851390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85003284070286797535935546666999213834956446040997345914027035838851390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1135994977958475330050593143410952638907271947060790023910212574369 : Int) * 85003284070286797535935546666999213834956446040997345914027035838851390625 = (1135994977958475330050593143410952638907271947060790023910212574369 : Int) * 85003284070286797535935546666999213834956446040997345914027035838851390625 := rfl
  have hBridge19 : (q11EdgeS001G007082P02LogP2 * (q11EdgeS001G007082P02LogY ^ 2)) = q11EdgeS001G007082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P02LogY ^ 2) 2 q11EdgeS001G007082P02LogP2 q11EdgeS001G007082P02LogP3 q11EdgeS001G007082P02LogP2_exact hBridge19
theorem q11EdgeS001G007082P02LogP4_exact : (q11EdgeS001G007082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P02LogP4 := by
  have hBridge1 : q11EdgeS001G007082P02LogP4 = N3.frac (11853189161963875390622525185538989458882220228139821008195489760481448716634213040391041) (373749774920995473262704062987376271327908117109079769331871959774726719106847403774362534562890625) := rfl
  have hBridge2 : q11EdgeS001G007082P02LogP3 = N3.frac (1135994977958475330050593143410952638907271947060790023910212574369) (85003284070286797535935546666999213834956446040997345914027035838851390625) := rfl
  have hBridge3 : q11EdgeS001G007082P02LogY = N3.frac (-102147890417) (2096875365135) := rfl
  have hInt4 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102147890417 : Int) * (-102147890417 : Int) * (4396886296910039573568225 : Int) = (10434191516643440433889 : Int) * 2096875365135 * 2096875365135 := rfl
  have hBridge8 : (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) = N3.frac (10434191516643440433889) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P02LogY ^ 2) = (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) := pow_two q11EdgeS001G007082P02LogY
  have hBridge10 : (q11EdgeS001G007082P02LogY ^ 2) = N3.frac (10434191516643440433889) (4396886296910039573568225) := hBridge9.trans hBridge8
  have hInt11 : (85003284070286797535935546666999213834956446040997345914027035838851390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (373749774920995473262704062987376271327908117109079769331871959774726719106847403774362534562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1135994977958475330050593143410952638907271947060790023910212574369 : Int) * (10434191516643440433889 : Int) * (373749774920995473262704062987376271327908117109079769331871959774726719106847403774362534562890625 : Int) = (11853189161963875390622525185538989458882220228139821008195489760481448716634213040391041 : Int) * 85003284070286797535935546666999213834956446040997345914027035838851390625 * 4396886296910039573568225 := rfl
  have hBridge15 : (q11EdgeS001G007082P02LogP3 * (q11EdgeS001G007082P02LogY ^ 2)) = N3.frac (11853189161963875390622525185538989458882220228139821008195489760481448716634213040391041) (373749774920995473262704062987376271327908117109079769331871959774726719106847403774362534562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (373749774920995473262704062987376271327908117109079769331871959774726719106847403774362534562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (373749774920995473262704062987376271327908117109079769331871959774726719106847403774362534562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11853189161963875390622525185538989458882220228139821008195489760481448716634213040391041 : Int) * 373749774920995473262704062987376271327908117109079769331871959774726719106847403774362534562890625 = (11853189161963875390622525185538989458882220228139821008195489760481448716634213040391041 : Int) * 373749774920995473262704062987376271327908117109079769331871959774726719106847403774362534562890625 := rfl
  have hBridge19 : (q11EdgeS001G007082P02LogP3 * (q11EdgeS001G007082P02LogY ^ 2)) = q11EdgeS001G007082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P02LogY ^ 2) 3 q11EdgeS001G007082P02LogP3 q11EdgeS001G007082P02LogP4 q11EdgeS001G007082P02LogP3_exact hBridge19
theorem q11EdgeS001G007082P02LogP5_exact : (q11EdgeS001G007082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P02LogP5 := by
  have hBridge1 : q11EdgeS001G007082P02LogP5 = N3.frac (123678445798933439676657166526133336666282330753449877934013884725152507630910833829151185575019429303268388449) (1643335263823336564857140697530122323498353945004659502598630433510181263878607133409353747026867974519872877222701650390625) := rfl
  have hBridge2 : q11EdgeS001G007082P02LogP4 = N3.frac (11853189161963875390622525185538989458882220228139821008195489760481448716634213040391041) (373749774920995473262704062987376271327908117109079769331871959774726719106847403774362534562890625) := rfl
  have hBridge3 : q11EdgeS001G007082P02LogY = N3.frac (-102147890417) (2096875365135) := rfl
  have hInt4 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102147890417 : Int) * (-102147890417 : Int) * (4396886296910039573568225 : Int) = (10434191516643440433889 : Int) * 2096875365135 * 2096875365135 := rfl
  have hBridge8 : (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) = N3.frac (10434191516643440433889) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P02LogY ^ 2) = (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) := pow_two q11EdgeS001G007082P02LogY
  have hBridge10 : (q11EdgeS001G007082P02LogY ^ 2) = N3.frac (10434191516643440433889) (4396886296910039573568225) := hBridge9.trans hBridge8
  have hInt11 : (373749774920995473262704062987376271327908117109079769331871959774726719106847403774362534562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1643335263823336564857140697530122323498353945004659502598630433510181263878607133409353747026867974519872877222701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11853189161963875390622525185538989458882220228139821008195489760481448716634213040391041 : Int) * (10434191516643440433889 : Int) * (1643335263823336564857140697530122323498353945004659502598630433510181263878607133409353747026867974519872877222701650390625 : Int) = (123678445798933439676657166526133336666282330753449877934013884725152507630910833829151185575019429303268388449 : Int) * 373749774920995473262704062987376271327908117109079769331871959774726719106847403774362534562890625 * 4396886296910039573568225 := rfl
  have hBridge15 : (q11EdgeS001G007082P02LogP4 * (q11EdgeS001G007082P02LogY ^ 2)) = N3.frac (123678445798933439676657166526133336666282330753449877934013884725152507630910833829151185575019429303268388449) (1643335263823336564857140697530122323498353945004659502598630433510181263878607133409353747026867974519872877222701650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1643335263823336564857140697530122323498353945004659502598630433510181263878607133409353747026867974519872877222701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1643335263823336564857140697530122323498353945004659502598630433510181263878607133409353747026867974519872877222701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123678445798933439676657166526133336666282330753449877934013884725152507630910833829151185575019429303268388449 : Int) * 1643335263823336564857140697530122323498353945004659502598630433510181263878607133409353747026867974519872877222701650390625 = (123678445798933439676657166526133336666282330753449877934013884725152507630910833829151185575019429303268388449 : Int) * 1643335263823336564857140697530122323498353945004659502598630433510181263878607133409353747026867974519872877222701650390625 := rfl
  have hBridge19 : (q11EdgeS001G007082P02LogP4 * (q11EdgeS001G007082P02LogY ^ 2)) = q11EdgeS001G007082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P02LogY ^ 2) 4 q11EdgeS001G007082P02LogP4 q11EdgeS001G007082P02LogP5 q11EdgeS001G007082P02LogP4_exact hBridge19
theorem q11EdgeS001G007082P02LogP6_exact : (q11EdgeS001G007082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P02LogP6 := by
  have hBridge1 : q11EdgeS001G007082P02LogP6 = N3.frac (1290484589946876850950456891886559148822771379810372619766897281566864267827477640714344744395509128914294069376048371513442355748161) (7225558302733873229735492865917970437340774686116788670706852528624977851584324539069441956708710397499517217486369474722705710862749303496337890625) := rfl
  have hBridge2 : q11EdgeS001G007082P02LogP5 = N3.frac (123678445798933439676657166526133336666282330753449877934013884725152507630910833829151185575019429303268388449) (1643335263823336564857140697530122323498353945004659502598630433510181263878607133409353747026867974519872877222701650390625) := rfl
  have hBridge3 : q11EdgeS001G007082P02LogY = N3.frac (-102147890417) (2096875365135) := rfl
  have hInt4 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102147890417 : Int) * (-102147890417 : Int) * (4396886296910039573568225 : Int) = (10434191516643440433889 : Int) * 2096875365135 * 2096875365135 := rfl
  have hBridge8 : (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) = N3.frac (10434191516643440433889) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P02LogY ^ 2) = (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) := pow_two q11EdgeS001G007082P02LogY
  have hBridge10 : (q11EdgeS001G007082P02LogY ^ 2) = N3.frac (10434191516643440433889) (4396886296910039573568225) := hBridge9.trans hBridge8
  have hInt11 : (1643335263823336564857140697530122323498353945004659502598630433510181263878607133409353747026867974519872877222701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7225558302733873229735492865917970437340774686116788670706852528624977851584324539069441956708710397499517217486369474722705710862749303496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123678445798933439676657166526133336666282330753449877934013884725152507630910833829151185575019429303268388449 : Int) * (10434191516643440433889 : Int) * (7225558302733873229735492865917970437340774686116788670706852528624977851584324539069441956708710397499517217486369474722705710862749303496337890625 : Int) = (1290484589946876850950456891886559148822771379810372619766897281566864267827477640714344744395509128914294069376048371513442355748161 : Int) * 1643335263823336564857140697530122323498353945004659502598630433510181263878607133409353747026867974519872877222701650390625 * 4396886296910039573568225 := rfl
  have hBridge15 : (q11EdgeS001G007082P02LogP5 * (q11EdgeS001G007082P02LogY ^ 2)) = N3.frac (1290484589946876850950456891886559148822771379810372619766897281566864267827477640714344744395509128914294069376048371513442355748161) (7225558302733873229735492865917970437340774686116788670706852528624977851584324539069441956708710397499517217486369474722705710862749303496337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7225558302733873229735492865917970437340774686116788670706852528624977851584324539069441956708710397499517217486369474722705710862749303496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7225558302733873229735492865917970437340774686116788670706852528624977851584324539069441956708710397499517217486369474722705710862749303496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1290484589946876850950456891886559148822771379810372619766897281566864267827477640714344744395509128914294069376048371513442355748161 : Int) * 7225558302733873229735492865917970437340774686116788670706852528624977851584324539069441956708710397499517217486369474722705710862749303496337890625 = (1290484589946876850950456891886559148822771379810372619766897281566864267827477640714344744395509128914294069376048371513442355748161 : Int) * 7225558302733873229735492865917970437340774686116788670706852528624977851584324539069441956708710397499517217486369474722705710862749303496337890625 := rfl
  have hBridge19 : (q11EdgeS001G007082P02LogP5 * (q11EdgeS001G007082P02LogY ^ 2)) = q11EdgeS001G007082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P02LogY ^ 2) 5 q11EdgeS001G007082P02LogP5 q11EdgeS001G007082P02LogP6 q11EdgeS001G007082P02LogP5_exact hBridge19
def q11EdgeS001G007082P02LogPositive : QI := ⟨((1417037953533 : Rat) / 1099511627776), ((1417037953535 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G007082P02LogPositive_exact : logPos q11EdgeS001G007082P02LogArgument q11EdgeS001G007082P02LogK = q11EdgeS001G007082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G007082P02LogArgument q11EdgeS001G007082P02LogK q11EdgeS001G007082P02LogDown q11EdgeS001G007082P02LogUp q11EdgeS001G007082P02LogY q11EdgeS001G007082P02LogH0 q11EdgeS001G007082P02LogP6 q11EdgeS001G007082P02LogPositive
    q11EdgeS001G007082P02LogDown_exact q11EdgeS001G007082P02LogUp_exact q11EdgeS001G007082P02LogY_exact q11EdgeS001G007082P02LogH0_exact q11EdgeS001G007082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P02LogDown = N3.frac (997363737359) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082P02LogUp = N3.frac (62335233585) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G007082P02LogY = N3.frac (-102147890417) (2096875365135) := rfl
  have hBridge7 : q11EdgeS001G007082P02LogH0 = N3.frac (42212350781754406685752760854742522794987914515812606821611637419584437062045884836255172176867909672905620585298652210642356) (42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375) := rfl
  have hBridge8 : q11EdgeS001G007082P02LogP6 = N3.frac (1290484589946876850950456891886559148822771379810372619766897281566864267827477640714344744395509128914294069376048371513442355748161) (7225558302733873229735492865917970437340774686116788670706852528624977851584324539069441956708710397499517217486369474722705710862749303496337890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (997363737359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997363737358 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G007082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2096875365135 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2096875365134 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-102147890417 : Int) * 1 < (0 : Int) * 2096875365135 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102147890416 rfl
  have hBridge16 : q11EdgeS001G007082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G007082P02LogY) = N3.frac (102147890417) (2096875365135) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-102147890417) (2096875365135))
  have hInt18 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88443976938465363999599546737302291886835188321079902997221500571518006720844246392362493590181167921321105437330145728766228747900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-102147890417 : Int) * (42212350781754406685752760854742522794987914515812606821611637419584437062045884836255172176867909672905620585298652210642356 : Int) * (88443976938465363999599546737302291886835188321079902997221500571518006720844246392362493590181167921321105437330145728766228747900390625 : Int) = (-4311902581898613417143125170945446473212550048800589775321092206467647726692496474079595316172170579551817645530466127230490181866702452 : Int) * 2096875365135 * 42178938438132305164666611236606472969791084588452927233364847793427985772884249757506746173689611346010070515382675693359375 := rfl
  have hBridge22 : (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogH0) = N3.frac (-4311902581898613417143125170945446473212550048800589775321092206467647726692496474079595316172170579551817645530466127230490181866702452) (88443976938465363999599546737302291886835188321079902997221500571518006720844246392362493590181167921321105437330145728766228747900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (88443976938465363999599546737302291886835188321079902997221500571518006720844246392362493590181167921321105437330145728766228747900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88443976938465363999599546737302291886835188321079902997221500571518006720844246392362493590181167921321105437330145728766228747900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4311902581898613417143125170945446473212550048800589775321092206467647726692496474079595316172170579551817645530466127230490181866702452 : Int) * (88443976938465363999599546737302291886835188321079902997221500571518006720844246392362493590181167921321105437330145728766228747900390625 : Int) = (-8623805163797226834286250341890892946425100097601179550642184412935295453384992948159190632344341159103635291060932254460980363733404904 : Int) * 1 * 88443976938465363999599546737302291886835188321079902997221500571518006720844246392362493590181167921321105437330145728766228747900390625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogH0)) = N3.frac (-8623805163797226834286250341890892946425100097601179550642184412935295453384992948159190632344341159103635291060932254460980363733404904) (88443976938465363999599546737302291886835188321079902997221500571518006720844246392362493590181167921321105437330145728766228747900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7225558302733873229735492865917970437340774686116788670706852528624977851584324539069441956708710397499517217486369474722705710862749303496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15151095204349321297334413342690931857757072558374906259142062674507098472022168356103576676094265977591771156402950199194691690340477181638850446539632568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102147890417 : Int) * (1290484589946876850950456891886559148822771379810372619766897281566864267827477640714344744395509128914294069376048371513442355748161 : Int) * (15151095204349321297334413342690931857757072558374906259142062674507098472022168356103576676094265977591771156402950199194691690340477181638850446539632568359375 : Int) = (131820278478720756422281312888510660329137245459113828603886231601587245288354124705206584550472341407260436783537584617846414197409479877273137 : Int) * 2096875365135 * 7225558302733873229735492865917970437340774686116788670706852528624977851584324539069441956708710397499517217486369474722705710862749303496337890625 := rfl
  have hBridge32 : ((-q11EdgeS001G007082P02LogY) * q11EdgeS001G007082P02LogP6) = N3.frac (131820278478720756422281312888510660329137245459113828603886231601587245288354124705206584550472341407260436783537584617846414197409479877273137) (15151095204349321297334413342690931857757072558374906259142062674507098472022168356103576676094265977591771156402950199194691690340477181638850446539632568359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2096875365135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-102147890417 : Int) * (-102147890417 : Int) * (4396886296910039573568225 : Int) = (10434191516643440433889 : Int) * 2096875365135 * 2096875365135 := rfl
  have hBridge37 : (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) = N3.frac (10434191516643440433889) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G007082P02LogY ^ 2) = (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogY) := pow_two q11EdgeS001G007082P02LogY
  have hBridge39 : (q11EdgeS001G007082P02LogY ^ 2) = N3.frac (10434191516643440433889) (4396886296910039573568225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4396886296910039573568225 - (10434191516643440433889 : Int) * 1) * (4396886296910039573568225 : Int) = (4386452105393396133134336 : Int) * 1 * 4396886296910039573568225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G007082P02LogY ^ 2)) = N3.frac (4386452105393396133134336) (4396886296910039573568225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15151095204349321297334413342690931857757072558374906259142062674507098472022168356103576676094265977591771156402950199194691690340477181638850446539632568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4396886296910039573568225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15115140344847910516061661591458613453568454290515305211121073314855188371858907009722364775659940120356483253056066694134269935254212980300928620953600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4386452105393396133134336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (131820278478720756422281312888510660329137245459113828603886231601587245288354124705206584550472341407260436783537584617846414197409479877273137 : Int) * 4396886296910039573568225 * (15115140344847910516061661591458613453568454290515305211121073314855188371858907009722364775659940120356483253056066694134269935254212980300928620953600000000000 : Int) = (131820278478720756422281312888510660329137245459113828603886231601587245288354124705206584550472341407260436783537584617846414197409479877273137 : Int) * 15151095204349321297334413342690931857757072558374906259142062674507098472022168356103576676094265977591771156402950199194691690340477181638850446539632568359375 * (4386452105393396133134336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G007082P02LogY) * q11EdgeS001G007082P02LogP6) / ((1 : Rat) - (q11EdgeS001G007082P02LogY ^ 2))) = N3.frac (131820278478720756422281312888510660329137245459113828603886231601587245288354124705206584550472341407260436783537584617846414197409479877273137) (15115140344847910516061661591458613453568454290515305211121073314855188371858907009722364775659940120356483253056066694134269935254212980300928620953600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15115140344847910516061661591458613453568454290515305211121073314855188371858907009722364775659940120356483253056066694134269935254212980300928620953600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7557570172423955258030830795729306726784227145257652605560536657427594185929453504861182387829970060178241626528033347067134967627106490150464310476800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (131820278478720756422281312888510660329137245459113828603886231601587245288354124705206584550472341407260436783537584617846414197409479877273137 : Int) * (7557570172423955258030830795729306726784227145257652605560536657427594185929453504861182387829970060178241626528033347067134967627106490150464310476800000000000 : Int) = (131820278478720756422281312888510660329137245459113828603886231601587245288354124705206584550472341407260436783537584617846414197409479877273137 : Int) * 1 * 15115140344847910516061661591458613453568454290515305211121073314855188371858907009722364775659940120356483253056066694134269935254212980300928620953600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G007082P02LogY) * q11EdgeS001G007082P02LogP6) / ((1 : Rat) - (q11EdgeS001G007082P02LogY ^ 2)))) = N3.frac (131820278478720756422281312888510660329137245459113828603886231601587245288354124705206584550472341407260436783537584617846414197409479877273137) (7557570172423955258030830795729306726784227145257652605560536657427594185929453504861182387829970060178241626528033347067134967627106490150464310476800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G007082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G007082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G007082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G007082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((62335233585 : Int) * 1099511627776 - (997363737359 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G007082P02LogUp - q11EdgeS001G007082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997363737359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (997363737359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (997363737359 : Int) = (1 : Int) * 1099511627776 * (997363737359 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G007082P02LogUp - q11EdgeS001G007082P02LogDown) / q11EdgeS001G007082P02LogDown) = N3.frac (1) (997363737359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (88443976938465363999599546737302291886835188321079902997221500571518006720844246392362493590181167921321105437330145728766228747900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7557570172423955258030830795729306726784227145257652605560536657427594185929453504861182387829970060178241626528033347067134967627106490150464310476800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (10580598241393537361243163114021029417497918003360713647784751320398631860301234906805655342961958084249538277139246685893988954677949086210650034667520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8623805163797226834286250341890892946425100097601179550642184412935295453384992948159190632344341159103635291060932254460980363733404904 : Int) * 7557570172423955258030830795729306726784227145257652605560536657427594185929453504861182387829970060178241626528033347067134967627106490150464310476800000000000 - (131820278478720756422281312888510660329137245459113828603886231601587245288354124705206584550472341407260436783537584617846414197409479877273137 : Int) * 88443976938465363999599546737302291886835188321079902997221500571518006720844246392362493590181167921321105437330145728766228747900390625) * (10580598241393537361243163114021029417497918003360713647784751320398631860301234906805655342961958084249538277139246685893988954677949086210650034667520000000000 : Int) = (-1031670226833839831223639609517064009614470283922031689095304173070929528380748440096686625343241982872298802611384277106551745778125992342753915745071653087403 : Int) * 88443976938465363999599546737302291886835188321079902997221500571518006720844246392362493590181167921321105437330145728766228747900390625 * 7557570172423955258030830795729306726784227145257652605560536657427594185929453504861182387829970060178241626528033347067134967627106490150464310476800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P02LogY) * q11EdgeS001G007082P02LogP6) / ((1 : Rat) - (q11EdgeS001G007082P02LogY ^ 2))))) = N3.frac (-1031670226833839831223639609517064009614470283922031689095304173070929528380748440096686625343241982872298802611384277106551745778125992342753915745071653087403) (10580598241393537361243163114021029417497918003360713647784751320398631860301234906805655342961958084249538277139246685893988954677949086210650034667520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G007082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10580598241393537361243163114021029417497918003360713647784751320398631860301234906805655342961958084249538277139246685893988954677949086210650034667520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (516630773505543816466951323926808077026265527507847346083239810566339446303771235683869889793064359582496986188439779584667429427634232725129396224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1031670226833839831223639609517064009614470283922031689095304173070929528380748440096686625343241982872298802611384277106551745778125992342753915745071653087403 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 10580598241393537361243163114021029417497918003360713647784751320398631860301234906805655342961958084249538277139246685893988954677949086210650034667520000000000) * (516630773505543816466951323926808077026265527507847346083239810566339446303771235683869889793064359582496986188439779584667429427634232725129396224000000000000000000000 : Int) = (665827805297121692641854525098692936551249604117717218119821405036219796909237492863418827643836615433585287552805413469786028625420573789710604520444603589111793273441 : Int) * 10580598241393537361243163114021029417497918003360713647784751320398631860301234906805655342961958084249538277139246685893988954677949086210650034667520000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P02LogY) * q11EdgeS001G007082P02LogP6) / ((1 : Rat) - (q11EdgeS001G007082P02LogY ^ 2))))) + ((q11EdgeS001G007082P02LogK : Rat) * L2.lo)) = N3.frac (665827805297121692641854525098692936551249604117717218119821405036219796909237492863418827643836615433585287552805413469786028625420573789710604520444603589111793273441) (516630773505543816466951323926808077026265527507847346083239810566339446303771235683869889793064359582496986188439779584667429427634232725129396224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (88443976938465363999599546737302291886835188321079902997221500571518006720844246392362493590181167921321105437330145728766228747900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7557570172423955258030830795729306726784227145257652605560536657427594185929453504861182387829970060178241626528033347067134967627106490150464310476800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (52902991206967686806215815570105147087489590016803568238923756601993159301506174534028276714809790421247691385696233429469944773389745431053250173337600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8623805163797226834286250341890892946425100097601179550642184412935295453384992948159190632344341159103635291060932254460980363733404904 : Int) * 7557570172423955258030830795729306726784227145257652605560536657427594185929453504861182387829970060178241626528033347067134967627106490150464310476800000000000 + (131820278478720756422281312888510660329137245459113828603886231601587245288354124705206584550472341407260436783537584617846414197409479877273137 : Int) * 88443976938465363999599546737302291886835188321079902997221500571518006720844246392362493590181167921321105437330145728766228747900390625) * (52902991206967686806215815570105147087489590016803568238923756601993159301506174534028276714809790421247691385696233429469944773389745431053250173337600000000000 : Int) = (-5158351134169197310634299345494730136133970980460913837555084437761047187496499778261999089758464041469310306444141683886643759364445311863970814992639983613097 : Int) * 88443976938465363999599546737302291886835188321079902997221500571518006720844246392362493590181167921321105437330145728766228747900390625 * 7557570172423955258030830795729306726784227145257652605560536657427594185929453504861182387829970060178241626528033347067134967627106490150464310476800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P02LogY) * q11EdgeS001G007082P02LogP6) / ((1 : Rat) - (q11EdgeS001G007082P02LogY ^ 2))))) = N3.frac (-5158351134169197310634299345494730136133970980460913837555084437761047187496499778261999089758464041469310306444141683886643759364445311863970814992639983613097) (52902991206967686806215815570105147087489590016803568238923756601993159301506174534028276714809790421247691385696233429469944773389745431053250173337600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (52902991206967686806215815570105147087489590016803568238923756601993159301506174534028276714809790421247691385696233429469944773389745431053250173337600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997363737359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (52902991206967686806215815570105147087489590016803568238923756601993159301506174534028276714809790421247691385696233429469944773389745431053250173337600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5158351134169197310634299345494730136133970980460913837555084437761047187496499778261999089758464041469310306444141683886643759364445311863970814992639983613097 : Int) * 997363737359 + (1 : Int) * 52902991206967686806215815570105147087489590016803568238923756601993159301506174534028276714809790421247691385696233429469944773389745431053250173337600000000000) * (52902991206967686806215815570105147087489590016803568238923756601993159301506174534028276714809790421247691385696233429469944773389745431053250173337600000000000 : Int) = (-5158351134116154484606702041480950473891089326200112217757295673027246172969982463058582526824011040977533690703098467739853254154035648250090419626239983613097 : Int) * 52902991206967686806215815570105147087489590016803568238923756601993159301506174534028276714809790421247691385696233429469944773389745431053250173337600000000000 * 997363737359 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P02LogY) * q11EdgeS001G007082P02LogP6) / ((1 : Rat) - (q11EdgeS001G007082P02LogY ^ 2))))) + ((q11EdgeS001G007082P02LogUp - q11EdgeS001G007082P02LogDown) / q11EdgeS001G007082P02LogDown)) = N3.frac (-5158351134116154484606702041480950473891089326200112217757295673027246172969982463058582526824011040977533690703098467739853254154035648250090419626239983613097) (52902991206967686806215815570105147087489590016803568238923756601993159301506174534028276714809790421247691385696233429469944773389745431053250173337600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G007082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (52902991206967686806215815570105147087489590016803568238923756601993159301506174534028276714809790421247691385696233429469944773389745431053250173337600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (516630773505543816466951323926808077026265527507847346083239810566339446303771235683869889793064359582496986188439779584667429427634232725129396224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5158351134116154484606702041480950473891089326200112217757295673027246172969982463058582526824011040977533690703098467739853254154035648250090419626239983613097 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 52902991206967686806215815570105147087489590016803568238923756601993159301506174534028276714809790421247691385696233429469944773389745431053250173337600000000000) * (516630773505543816466951323926808077026265527507847346083239810566339446303771235683869889793064359582496986188439779584667429427634232725129396224000000000000000000000 : Int) = (665827805297639707013117239830317008307047394396528316966444494610057771571460219920341063176016412527843264855378094120522365124522007191298681167377199025498751284639 : Int) * 52902991206967686806215815570105147087489590016803568238923756601993159301506174534028276714809790421247691385696233429469944773389745431053250173337600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P02LogY) * q11EdgeS001G007082P02LogP6) / ((1 : Rat) - (q11EdgeS001G007082P02LogY ^ 2))))) + ((q11EdgeS001G007082P02LogUp - q11EdgeS001G007082P02LogDown) / q11EdgeS001G007082P02LogDown)) + ((q11EdgeS001G007082P02LogK : Rat) * L2.hi)) = N3.frac (665827805297639707013117239830317008307047394396528316966444494610057771571460219920341063176016412527843264855378094120522365124522007191298681167377199025498751284639) (516630773505543816466951323926808077026265527507847346083239810566339446303771235683869889793064359582496986188439779584667429427634232725129396224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (516630773505543816466951323926808077026265527507847346083239810566339446303771235683869889793064359582496986188439779584667429427634232725129396224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417037953533 : Int) * 516630773505543816466951323926808077026265527507847346083239810566339446303771235683869889793064359582496986188439779584667429427634232725129396224000000000000000000000 ≤ (665827805297121692641854525098692936551249604117717218119821405036219796909237492863418827643836615433585287552805413469786028625420573789710604520444603589111793273441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293221487614580293886222771303604481162129924227931026381194412083516635565206056918218849431115942303240554682425627824192201652610568366172304107359692119521378697216 rfl
  have hInt115 : (665827805297121692641854525098692936551249604117717218119821405036219796909237492863418827643836615433585287552805413469786028625420573789710604520444603589111793273441 : Int) * 1099511627776 < ((1417037953533 : Int)+1) * 516630773505543816466951323926808077026265527507847346083239810566339446303771235683869889793064359582496986188439779584667429427634232725129396224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223409285890963522580728552623203595864135603279916319702045398482822810738565178765651040361948417279256431506014151760475227775023664358957092116640307880478621302783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P02LogY) * q11EdgeS001G007082P02LogP6) / ((1 : Rat) - (q11EdgeS001G007082P02LogY ^ 2))))) + ((q11EdgeS001G007082P02LogK : Rat) * L2.lo))) = N3.frac (1417037953533) 1099511627776 := root129_rdn_cert (1417037953533 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (516630773505543816466951323926808077026265527507847346083239810566339446303771235683869889793064359582496986188439779584667429427634232725129396224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417037953535 : Int)-1) * 516630773505543816466951323926808077026265527507847346083239810566339446303771235683869889793064359582496986188439779584667429427634232725129396224000000000000000000000 < (665827805297639707013117239830317008307047394396528316966444494610057771571460219920341063176016412527843264855378094120522365124522007191298681167377199025498751284639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346153538667465148523989567699051159095324571585873058374800266060731589879759819870223292247035109545693343332914125357422972939939193142952953497652955228797994532863 rfl
  have hInt119 : (665827805297639707013117239830317008307047394396528316966444494610057771571460219920341063176016412527843264855378094120522365124522007191298681167377199025498751284639 : Int) * 1099511627776 ≤ (1417037953535 : Int) * 516630773505543816466951323926808077026265527507847346083239810566339446303771235683869889793064359582496986188439779584667429427634232725129396224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170477234838078667942961756227756917930940955921974287708439544505607856424011415813646597546029250036803642855525654227244456487695039582176442726347044771202005467136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P02LogY) * q11EdgeS001G007082P02LogP6) / ((1 : Rat) - (q11EdgeS001G007082P02LogY ^ 2))))) + ((q11EdgeS001G007082P02LogUp - q11EdgeS001G007082P02LogDown) / q11EdgeS001G007082P02LogDown)) + ((q11EdgeS001G007082P02LogK : Rat) * L2.hi))) = N3.frac (1417037953535) 1099511627776 := root129_rup_cert (1417037953535 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G007082P02LogPositive.lo = N3.frac (1417037953533) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G007082P02LogPositive.hi = N3.frac (1417037953535) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417037953533 : Int) * 1099511627776 = (1417037953533 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P02LogY) * q11EdgeS001G007082P02LogP6) / ((1 : Rat) - (q11EdgeS001G007082P02LogY ^ 2))))) + ((q11EdgeS001G007082P02LogK : Rat) * L2.lo))) = q11EdgeS001G007082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417037953535 : Int) * 1099511627776 = (1417037953535 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G007082P02LogY * q11EdgeS001G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P02LogY) * q11EdgeS001G007082P02LogP6) / ((1 : Rat) - (q11EdgeS001G007082P02LogY ^ 2))))) + ((q11EdgeS001G007082P02LogUp - q11EdgeS001G007082P02LogDown) / q11EdgeS001G007082P02LogDown)) + ((q11EdgeS001G007082P02LogK : Rat) * L2.hi))) = q11EdgeS001G007082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G007082P02LogValue : QI := ⟨((1417037953533 : Rat) / 1099511627776), ((1417037953535 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G007082P02LogValue_exact : logI q11EdgeS001G007082P02LogArgument = q11EdgeS001G007082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G007082P02LogArgument q11EdgeS001G007082P02LogK q11EdgeS001G007082P02LogPositive q11EdgeS001G007082P02LogValue q11EdgeS001G007082P02LogK_exact q11EdgeS001G007082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P02LogArgument = N3.frac (90950873663030196095186572786250543669237081) (25066467579220602928519400240028702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25066467579220602928519400240028702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25066467579220602928519400240028702024999999 rfl
  have hInt7 : (0 : Int) * 25066467579220602928519400240028702025000000 < (90950873663030196095186572786250543669237081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90950873663030196095186572786250543669237080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G007082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P02LogPositive.lo = N3.frac (1417037953533) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G007082P02LogPositive.hi = N3.frac (1417037953535) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G007082P02LogValue.lo = N3.frac (1417037953533) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G007082P02LogValue.hi = N3.frac (1417037953535) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1417037953533 : Int) * 1099511627776 = (1417037953533 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G007082P02LogPositive.lo = q11EdgeS001G007082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1417037953535 : Int) * 1099511627776 = (1417037953535 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G007082P02LogPositive.hi = q11EdgeS001G007082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G007082P02AtanMagnitude : Rat := ((9527681146730783721509 : Rat) / 417331557950000000000)
def q11EdgeS001G007082P02AtanReduced : Rat := ((417331557950000000000 : Rat) / 9527681146730783721509)
def q11EdgeS001G007082P02AtanRatio : Rat := ((417331557950000000000 : Rat) / 9527681146730783721509)
def q11EdgeS001G007082P02AtanDown : Rat := ((3010051013 : Rat) / 68719476736)
def q11EdgeS001G007082P02AtanUp : Rat := ((48160816209 : Rat) / 1099511627776)
def q11EdgeS001G007082P02AtanIndex : Nat := 0
theorem q11EdgeS001G007082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G007082P02AtanArgument = q11EdgeS001G007082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G007082P02AtanArgument = N3.frac (9527681146730783721509) (417331557950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (0 : Int) * 417331557950000000000 ≤ (9527681146730783721509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9527681146730783721509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G007082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G007082P02AtanMagnitude = N3.frac (9527681146730783721509) (417331557950000000000) := rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9527681146730783721509 : Int) * 417331557950000000000 = (9527681146730783721509 : Int) * 417331557950000000000 := rfl
  have hBridge11 : q11EdgeS001G007082P02AtanArgument = q11EdgeS001G007082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G007082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G007082P02AtanMagnitude = q11EdgeS001G007082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G007082P02AtanMagnitude = N3.frac (9527681146730783721509) (417331557950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (1 : Int) * 417331557950000000000 < (9527681146730783721509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9110349588780783721508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G007082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9527681146730783721509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9527681146730783721509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 417331557950000000000 * (9527681146730783721509 : Int) = (417331557950000000000 : Int) * 1 * (9527681146730783721509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G007082P02AtanMagnitude) = N3.frac (417331557950000000000) (9527681146730783721509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G007082P02AtanReduced = N3.frac (417331557950000000000) (9527681146730783721509) := rfl
  have hInt14 : (9527681146730783721509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9527681146730783721509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (417331557950000000000 : Int) * 9527681146730783721509 = (417331557950000000000 : Int) * 9527681146730783721509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G007082P02AtanMagnitude) = q11EdgeS001G007082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G007082P02AtanIndex_exact : atIdx q11EdgeS001G007082P02AtanReduced = q11EdgeS001G007082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G007082P02AtanReduced = N3.frac (417331557950000000000) (9527681146730783721509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9527681146730783721509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9527681146730783721508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (417331557950000000000 : Int) * 8 < (1 : Int) * 9527681146730783721509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6189028683130783721508 rfl
  have hBridge13 : q11EdgeS001G007082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G007082P02AtanIndex]
theorem q11EdgeS001G007082P02AtanRatio_exact : (q11EdgeS001G007082P02AtanReduced - (q11EdgeS001G007082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G007082P02AtanReduced * ((q11EdgeS001G007082P02AtanIndex : Rat) / 4)) = q11EdgeS001G007082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G007082P02AtanReduced = N3.frac (417331557950000000000) (9527681146730783721509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G007082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G007082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G007082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G007082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9527681146730783721509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9527681146730783721509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((417331557950000000000 : Int) * 1 - (0 : Int) * 9527681146730783721509) * (9527681146730783721509 : Int) = (417331557950000000000 : Int) * 9527681146730783721509 * 1 := rfl
  have hBridge16 : (q11EdgeS001G007082P02AtanReduced - ((q11EdgeS001G007082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (417331557950000000000) (9527681146730783721509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9527681146730783721509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (417331557950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9527681146730783721509 * 1 := rfl
  have hBridge22 : (q11EdgeS001G007082P02AtanReduced * ((q11EdgeS001G007082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G007082P02AtanReduced * ((q11EdgeS001G007082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9527681146730783721509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9527681146730783721509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (417331557950000000000 : Int) * 1 * (9527681146730783721509 : Int) = (417331557950000000000 : Int) * 9527681146730783721509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P02AtanReduced - ((q11EdgeS001G007082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P02AtanReduced * ((q11EdgeS001G007082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (417331557950000000000) (9527681146730783721509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G007082P02AtanRatio = N3.frac (417331557950000000000) (9527681146730783721509) := rfl
  have hInt35 : (9527681146730783721509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9527681146730783721509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (417331557950000000000 : Int) * 9527681146730783721509 = (417331557950000000000 : Int) * 9527681146730783721509 := rfl
  have hBridge38 : ((q11EdgeS001G007082P02AtanReduced - ((q11EdgeS001G007082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P02AtanReduced * ((q11EdgeS001G007082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G007082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G007082P02AtanDown_exact : rdn q11EdgeS001G007082P02AtanRatio = q11EdgeS001G007082P02AtanDown := by
  have hBridge1 : q11EdgeS001G007082P02AtanRatio = N3.frac (417331557950000000000) (9527681146730783721509) := rfl
  have hInt2 : 0 < (9527681146730783721509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48160816208 : Int) * 9527681146730783721509 ≤ (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7770618751806794582128 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 < ((48160816208 : Int)+1) * 9527681146730783721509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1757062394923989139380 rfl
  have hBridge5 : (rdn q11EdgeS001G007082P02AtanRatio) = N3.frac (48160816208) 1099511627776 := root129_rdn_cert (48160816208 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P02AtanDown = N3.frac (3010051013) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48160816208 : Int) * 68719476736 = (3010051013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G007082P02AtanRatio) = q11EdgeS001G007082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G007082P02AtanUp_exact : rup q11EdgeS001G007082P02AtanRatio = q11EdgeS001G007082P02AtanUp := by
  have hBridge1 : q11EdgeS001G007082P02AtanRatio = N3.frac (417331557950000000000) (9527681146730783721509) := rfl
  have hInt2 : 0 < (9527681146730783721509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48160816209 : Int)-1) * 9527681146730783721509 < (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7770618751806794582127 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 ≤ (48160816209 : Int) * 9527681146730783721509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757062394923989139381 rfl
  have hBridge5 : (rup q11EdgeS001G007082P02AtanRatio) = N3.frac (48160816209) 1099511627776 := root129_rup_cert (48160816209 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P02AtanUp = N3.frac (48160816209) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48160816209 : Int) * 1099511627776 = (48160816209 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G007082P02AtanRatio) = q11EdgeS001G007082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G007082P02AtanH0 : Rat := ((8132501658844112851839605583391375557224820412647020943901136997717992864453669187168282348239926455933168529693 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS001G007082P02AtanH1 : Rat := ((573748001535662220002126699651804116302485507826448033056287083600072911324705909924441563 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS001G007082P02AtanH2 : Rat := ((72881550496611131205050845178816100301727693533756557296706827587693 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS001G007082P02AtanH3 : Rat := ((2204484381049373681050044493836545853184886479 : Rat) / (693 * 2 ^ 144))
def q11EdgeS001G007082P02AtanH4 : Rat := ((51864487647658336415135 : Rat) / (99 * 2 ^ 72))
def q11EdgeS001G007082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P02AtanP1 : Rat := ((9060407100862326169 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G007082P02AtanP2 : Rat := ((82090976833356462288990406221742216561 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G007082P02AtanP3 : Rat := ((743777669417667605316226957900415421173970713212615484809 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G007082P02AtanP4 : Rat := ((6738928477454667384903826241580071001094924098833116795776238137385422666721 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G007082P02AtanP5 : Rat := ((61057435429333612679449546293571755433167969212150853835072817008088937780303149323739283721849 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G007082P02AtanP6 : Rat := ((553205221524377236972276817774855769570262524931641672782579974274767069422740270012535783197330142014566109766481 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G007082P02AtanH6_exact : hsum (-q11EdgeS001G007082P02AtanDown ^ 2) 6 0 = q11EdgeS001G007082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G007082P02AtanDown = N3.frac (3010051013) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3010051013 : Int) * (3010051013 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9060407100862326169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P02AtanDown ^ 2) = (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) := pow_two q11EdgeS001G007082P02AtanDown
  have hBridge8 : (q11EdgeS001G007082P02AtanDown ^ 2) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P02AtanDown ^ 2)) = N3.frac (-9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G007082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G007082P02AtanH5_exact : hsum (-q11EdgeS001G007082P02AtanDown ^ 2) 5 1 = q11EdgeS001G007082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G007082P02AtanDown = N3.frac (3010051013) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3010051013 : Int) * (3010051013 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9060407100862326169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P02AtanDown ^ 2) = (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) := pow_two q11EdgeS001G007082P02AtanDown
  have hBridge8 : (q11EdgeS001G007082P02AtanDown ^ 2) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P02AtanDown ^ 2)) = N3.frac (-9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9060407100862326169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH6)) = q11EdgeS001G007082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P02AtanDown ^ 2) 5 0 q11EdgeS001G007082P02AtanH6 q11EdgeS001G007082P02AtanH5 q11EdgeS001G007082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_68359204a8d9b386 : q11EdgeS001G007082P02AtanH4 = N3.frac (51864487647658336415135) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P02AtanH4_exact : hsum (-q11EdgeS001G007082P02AtanDown ^ 2) 4 2 = q11EdgeS001G007082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G007082P02AtanDown = N3.frac (3010051013) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3010051013 : Int) * (3010051013 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9060407100862326169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P02AtanDown ^ 2) = (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) := pow_two q11EdgeS001G007082P02AtanDown
  have hBridge8 : (q11EdgeS001G007082P02AtanDown ^ 2) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P02AtanDown ^ 2)) = N3.frac (-9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P02AtanH4 = N3.frac (51864487647658336415135) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_68359204a8d9b386
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9060407100862326169 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-9060407100862326169 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH5) = N3.frac (-9060407100862326169) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-9060407100862326169 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51864487647658336415135 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH5)) = N3.frac (51864487647658336415135) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51864487647658336415135 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51864487647658336415135 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH5)) = q11EdgeS001G007082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P02AtanDown ^ 2) 4 1 q11EdgeS001G007082P02AtanH5 q11EdgeS001G007082P02AtanH4 q11EdgeS001G007082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bfda9d6d031d2028 : q11EdgeS001G007082P02AtanH3 = N3.frac (2204484381049373681050044493836545853184886479) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P02AtanH3_exact : hsum (-q11EdgeS001G007082P02AtanDown ^ 2) 3 3 = q11EdgeS001G007082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G007082P02AtanDown = N3.frac (3010051013) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3010051013 : Int) * (3010051013 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9060407100862326169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P02AtanDown ^ 2) = (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) := pow_two q11EdgeS001G007082P02AtanDown
  have hBridge8 : (q11EdgeS001G007082P02AtanDown ^ 2) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P02AtanDown ^ 2)) = N3.frac (-9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P02AtanH3 = N3.frac (2204484381049373681050044493836545853184886479) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_bfda9d6d031d2028
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P02AtanH4 = N3.frac (51864487647658336415135) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_68359204a8d9b386
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9060407100862326169 : Int) * (51864487647658336415135 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-469913372165429994570230736520276558167815 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH4) = N3.frac (-469913372165429994570230736520276558167815) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-469913372165429994570230736520276558167815 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2204484381049373681050044493836545853184886479 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH4)) = N3.frac (2204484381049373681050044493836545853184886479) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2204484381049373681050044493836545853184886479 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2204484381049373681050044493836545853184886479 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH4)) = q11EdgeS001G007082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P02AtanDown ^ 2) 3 2 q11EdgeS001G007082P02AtanH4 q11EdgeS001G007082P02AtanH3 q11EdgeS001G007082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bdede9da70c926c6 : q11EdgeS001G007082P02AtanH2 = N3.frac (72881550496611131205050845178816100301727693533756557296706827587693) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P02AtanH2_exact : hsum (-q11EdgeS001G007082P02AtanDown ^ 2) 2 4 = q11EdgeS001G007082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G007082P02AtanDown = N3.frac (3010051013) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3010051013 : Int) * (3010051013 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9060407100862326169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P02AtanDown ^ 2) = (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) := pow_two q11EdgeS001G007082P02AtanDown
  have hBridge8 : (q11EdgeS001G007082P02AtanDown ^ 2) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P02AtanDown ^ 2)) = N3.frac (-9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P02AtanH2 = N3.frac (72881550496611131205050845178816100301727693533756557296706827587693) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_bdede9da70c926c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P02AtanH3 = N3.frac (2204484381049373681050044493836545853184886479) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_bfda9d6d031d2028
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9060407100862326169 : Int) * (2204484381049373681050044493836545853184886479 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-19973525939799835321269601193501859053321515764795360506135968951 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH3) = N3.frac (-19973525939799835321269601193501859053321515764795360506135968951) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-19973525939799835321269601193501859053321515764795360506135968951 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72881550496611131205050845178816100301727693533756557296706827587693 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH3)) = N3.frac (72881550496611131205050845178816100301727693533756557296706827587693) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72881550496611131205050845178816100301727693533756557296706827587693 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72881550496611131205050845178816100301727693533756557296706827587693 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH3)) = q11EdgeS001G007082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P02AtanDown ^ 2) 2 3 q11EdgeS001G007082P02AtanH3 q11EdgeS001G007082P02AtanH2 q11EdgeS001G007082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e5443fd30cde3b62 : q11EdgeS001G007082P02AtanH1 = N3.frac (573748001535662220002126699651804116302485507826448033056287083600072911324705909924441563) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P02AtanH1_exact : hsum (-q11EdgeS001G007082P02AtanDown ^ 2) 1 5 = q11EdgeS001G007082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G007082P02AtanDown = N3.frac (3010051013) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3010051013 : Int) * (3010051013 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9060407100862326169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P02AtanDown ^ 2) = (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) := pow_two q11EdgeS001G007082P02AtanDown
  have hBridge8 : (q11EdgeS001G007082P02AtanDown ^ 2) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P02AtanDown ^ 2)) = N3.frac (-9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P02AtanH1 = N3.frac (573748001535662220002126699651804116302485507826448033056287083600072911324705909924441563) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_e5443fd30cde3b62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P02AtanH2 = N3.frac (72881550496611131205050845178816100301727693533756557296706827587693) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_bdede9da70c926c6
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9060407100862326169 : Int) * (72881550496611131205050845178816100301727693533756557296706827587693 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-660336517641351687339796957773954013541346344488580587448809711526307724770138816238117 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH2) = N3.frac (-660336517641351687339796957773954013541346344488580587448809711526307724770138816238117) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-660336517641351687339796957773954013541346344488580587448809711526307724770138816238117 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (573748001535662220002126699651804116302485507826448033056287083600072911324705909924441563 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH2)) = N3.frac (573748001535662220002126699651804116302485507826448033056287083600072911324705909924441563) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (573748001535662220002126699651804116302485507826448033056287083600072911324705909924441563 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (573748001535662220002126699651804116302485507826448033056287083600072911324705909924441563 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH2)) = q11EdgeS001G007082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P02AtanDown ^ 2) 1 4 q11EdgeS001G007082P02AtanH2 q11EdgeS001G007082P02AtanH1 q11EdgeS001G007082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aad9cf6e7849def7 : q11EdgeS001G007082P02AtanH0 = N3.frac (8132501658844112851839605583391375557224820412647020943901136997717992864453669187168282348239926455933168529693) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P02AtanH0_exact : hsum (-q11EdgeS001G007082P02AtanDown ^ 2) 0 6 = q11EdgeS001G007082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G007082P02AtanDown = N3.frac (3010051013) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3010051013 : Int) * (3010051013 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9060407100862326169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P02AtanDown ^ 2) = (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) := pow_two q11EdgeS001G007082P02AtanDown
  have hBridge8 : (q11EdgeS001G007082P02AtanDown ^ 2) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P02AtanDown ^ 2)) = N3.frac (-9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P02AtanH0 = N3.frac (8132501658844112851839605583391375557224820412647020943901136997717992864453669187168282348239926455933168529693) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_aad9cf6e7849def7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P02AtanH1 = N3.frac (573748001535662220002126699651804116302485507826448033056287083600072911324705909924441563) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_e5443fd30cde3b62
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9060407100862326169 : Int) * (573748001535662220002126699651804116302485507826448033056287083600072911324705909924441563 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-5198390467219282797444684483677242631919619320307408099626218641111407568449069433434681163297100072486162147 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH1) = N3.frac (-5198390467219282797444684483677242631919619320307408099626218641111407568449069433434681163297100072486162147) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-5198390467219282797444684483677242631919619320307408099626218641111407568449069433434681163297100072486162147 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8132501658844112851839605583391375557224820412647020943901136997717992864453669187168282348239926455933168529693 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH1)) = N3.frac (8132501658844112851839605583391375557224820412647020943901136997717992864453669187168282348239926455933168529693) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8132501658844112851839605583391375557224820412647020943901136997717992864453669187168282348239926455933168529693 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8132501658844112851839605583391375557224820412647020943901136997717992864453669187168282348239926455933168529693 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P02AtanDown ^ 2)) * q11EdgeS001G007082P02AtanH1)) = q11EdgeS001G007082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P02AtanDown ^ 2) 0 5 q11EdgeS001G007082P02AtanH1 q11EdgeS001G007082P02AtanH0 q11EdgeS001G007082P02AtanH1_exact hBridge33
theorem q11EdgeS001G007082P02AtanP0_exact : (q11EdgeS001G007082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G007082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ce646567b796b5ab : q11EdgeS001G007082P02AtanP1 = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P02AtanP1_exact : (q11EdgeS001G007082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G007082P02AtanP1 = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ce646567b796b5ab
  have hBridge2 : q11EdgeS001G007082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P02AtanDown = N3.frac (3010051013) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3010051013 : Int) * (3010051013 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9060407100862326169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P02AtanDown ^ 2) = (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) := pow_two q11EdgeS001G007082P02AtanDown
  have hBridge10 : (q11EdgeS001G007082P02AtanDown ^ 2) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9060407100862326169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9060407100862326169 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P02AtanP0 * (q11EdgeS001G007082P02AtanDown ^ 2)) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9060407100862326169 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (9060407100862326169 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P02AtanP0 * (q11EdgeS001G007082P02AtanDown ^ 2)) = q11EdgeS001G007082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P02AtanDown ^ 2) 0 q11EdgeS001G007082P02AtanP0 q11EdgeS001G007082P02AtanP1 q11EdgeS001G007082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_54a2b367844b74ce : q11EdgeS001G007082P02AtanP2 = N3.frac (82090976833356462288990406221742216561) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P02AtanP2_exact : (q11EdgeS001G007082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G007082P02AtanP2 = N3.frac (82090976833356462288990406221742216561) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_54a2b367844b74ce
  have hBridge2 : q11EdgeS001G007082P02AtanP1 = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ce646567b796b5ab
  have hBridge3 : q11EdgeS001G007082P02AtanDown = N3.frac (3010051013) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3010051013 : Int) * (3010051013 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9060407100862326169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P02AtanDown ^ 2) = (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) := pow_two q11EdgeS001G007082P02AtanDown
  have hBridge10 : (q11EdgeS001G007082P02AtanDown ^ 2) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9060407100862326169 : Int) * (9060407100862326169 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (82090976833356462288990406221742216561 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P02AtanP1 * (q11EdgeS001G007082P02AtanDown ^ 2)) = N3.frac (82090976833356462288990406221742216561) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82090976833356462288990406221742216561 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (82090976833356462288990406221742216561 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P02AtanP1 * (q11EdgeS001G007082P02AtanDown ^ 2)) = q11EdgeS001G007082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P02AtanDown ^ 2) 1 q11EdgeS001G007082P02AtanP1 q11EdgeS001G007082P02AtanP2 q11EdgeS001G007082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_21cfad56abb6bd0d : q11EdgeS001G007082P02AtanP3 = N3.frac (743777669417667605316226957900415421173970713212615484809) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P02AtanP3_exact : (q11EdgeS001G007082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G007082P02AtanP3 = N3.frac (743777669417667605316226957900415421173970713212615484809) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_21cfad56abb6bd0d
  have hBridge2 : q11EdgeS001G007082P02AtanP2 = N3.frac (82090976833356462288990406221742216561) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_54a2b367844b74ce
  have hBridge3 : q11EdgeS001G007082P02AtanDown = N3.frac (3010051013) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3010051013 : Int) * (3010051013 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9060407100862326169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P02AtanDown ^ 2) = (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) := pow_two q11EdgeS001G007082P02AtanDown
  have hBridge10 : (q11EdgeS001G007082P02AtanDown ^ 2) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82090976833356462288990406221742216561 : Int) * (9060407100862326169 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (743777669417667605316226957900415421173970713212615484809 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P02AtanP2 * (q11EdgeS001G007082P02AtanDown ^ 2)) = N3.frac (743777669417667605316226957900415421173970713212615484809) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (743777669417667605316226957900415421173970713212615484809 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (743777669417667605316226957900415421173970713212615484809 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P02AtanP2 * (q11EdgeS001G007082P02AtanDown ^ 2)) = q11EdgeS001G007082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P02AtanDown ^ 2) 2 q11EdgeS001G007082P02AtanP2 q11EdgeS001G007082P02AtanP3 q11EdgeS001G007082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c7a78330d7319ce1 : q11EdgeS001G007082P02AtanP4 = N3.frac (6738928477454667384903826241580071001094924098833116795776238137385422666721) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P02AtanP4_exact : (q11EdgeS001G007082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G007082P02AtanP4 = N3.frac (6738928477454667384903826241580071001094924098833116795776238137385422666721) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c7a78330d7319ce1
  have hBridge2 : q11EdgeS001G007082P02AtanP3 = N3.frac (743777669417667605316226957900415421173970713212615484809) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_21cfad56abb6bd0d
  have hBridge3 : q11EdgeS001G007082P02AtanDown = N3.frac (3010051013) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3010051013 : Int) * (3010051013 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9060407100862326169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P02AtanDown ^ 2) = (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) := pow_two q11EdgeS001G007082P02AtanDown
  have hBridge10 : (q11EdgeS001G007082P02AtanDown ^ 2) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (743777669417667605316226957900415421173970713212615484809 : Int) * (9060407100862326169 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (6738928477454667384903826241580071001094924098833116795776238137385422666721 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P02AtanP3 * (q11EdgeS001G007082P02AtanDown ^ 2)) = N3.frac (6738928477454667384903826241580071001094924098833116795776238137385422666721) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6738928477454667384903826241580071001094924098833116795776238137385422666721 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (6738928477454667384903826241580071001094924098833116795776238137385422666721 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P02AtanP3 * (q11EdgeS001G007082P02AtanDown ^ 2)) = q11EdgeS001G007082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P02AtanDown ^ 2) 3 q11EdgeS001G007082P02AtanP3 q11EdgeS001G007082P02AtanP4 q11EdgeS001G007082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_351bc8e5dbdf9e54 : q11EdgeS001G007082P02AtanP5 = N3.frac (61057435429333612679449546293571755433167969212150853835072817008088937780303149323739283721849) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P02AtanP5_exact : (q11EdgeS001G007082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G007082P02AtanP5 = N3.frac (61057435429333612679449546293571755433167969212150853835072817008088937780303149323739283721849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_351bc8e5dbdf9e54
  have hBridge2 : q11EdgeS001G007082P02AtanP4 = N3.frac (6738928477454667384903826241580071001094924098833116795776238137385422666721) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c7a78330d7319ce1
  have hBridge3 : q11EdgeS001G007082P02AtanDown = N3.frac (3010051013) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3010051013 : Int) * (3010051013 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9060407100862326169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P02AtanDown ^ 2) = (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) := pow_two q11EdgeS001G007082P02AtanDown
  have hBridge10 : (q11EdgeS001G007082P02AtanDown ^ 2) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6738928477454667384903826241580071001094924098833116795776238137385422666721 : Int) * (9060407100862326169 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (61057435429333612679449546293571755433167969212150853835072817008088937780303149323739283721849 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P02AtanP4 * (q11EdgeS001G007082P02AtanDown ^ 2)) = N3.frac (61057435429333612679449546293571755433167969212150853835072817008088937780303149323739283721849) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61057435429333612679449546293571755433167969212150853835072817008088937780303149323739283721849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (61057435429333612679449546293571755433167969212150853835072817008088937780303149323739283721849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P02AtanP4 * (q11EdgeS001G007082P02AtanDown ^ 2)) = q11EdgeS001G007082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P02AtanDown ^ 2) 4 q11EdgeS001G007082P02AtanP4 q11EdgeS001G007082P02AtanP5 q11EdgeS001G007082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_98674aed94bbba69 : q11EdgeS001G007082P02AtanP6 = N3.frac (553205221524377236972276817774855769570262524931641672782579974274767069422740270012535783197330142014566109766481) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P02AtanP6_exact : (q11EdgeS001G007082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G007082P02AtanP6 = N3.frac (553205221524377236972276817774855769570262524931641672782579974274767069422740270012535783197330142014566109766481) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_98674aed94bbba69
  have hBridge2 : q11EdgeS001G007082P02AtanP5 = N3.frac (61057435429333612679449546293571755433167969212150853835072817008088937780303149323739283721849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_351bc8e5dbdf9e54
  have hBridge3 : q11EdgeS001G007082P02AtanDown = N3.frac (3010051013) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3010051013 : Int) * (3010051013 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9060407100862326169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P02AtanDown ^ 2) = (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanDown) := pow_two q11EdgeS001G007082P02AtanDown
  have hBridge10 : (q11EdgeS001G007082P02AtanDown ^ 2) = N3.frac (9060407100862326169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61057435429333612679449546293571755433167969212150853835072817008088937780303149323739283721849 : Int) * (9060407100862326169 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (553205221524377236972276817774855769570262524931641672782579974274767069422740270012535783197330142014566109766481 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P02AtanP5 * (q11EdgeS001G007082P02AtanDown ^ 2)) = N3.frac (553205221524377236972276817774855769570262524931641672782579974274767069422740270012535783197330142014566109766481) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (553205221524377236972276817774855769570262524931641672782579974274767069422740270012535783197330142014566109766481 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (553205221524377236972276817774855769570262524931641672782579974274767069422740270012535783197330142014566109766481 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P02AtanP5 * (q11EdgeS001G007082P02AtanDown ^ 2)) = q11EdgeS001G007082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P02AtanDown ^ 2) 5 q11EdgeS001G007082P02AtanP5 q11EdgeS001G007082P02AtanP6 q11EdgeS001G007082P02AtanP5_exact hBridge19
def q11EdgeS001G007082P02AtanSeries : QI := ⟨((1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787 : Rat) / (45045 * 2 ^ 468)), ((1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS001G007082P02AtanShifted : QI := ⟨((1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787 : Rat) / (45045 * 2 ^ 468)), ((1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS001G007082P02AtanPositive : QI := ⟨((999907955820548641091853122239321968024656766483103548528139764247156454885259701458204252460018398614266154536477608527237375293870697018269779016760246867767 : Rat) / (859165191650390625 * 2 ^ 468)), ((999907955821144186637512025839969544775316591026222148613708718806826984425682132789491976185150463335552917980724252532217166239164639457675980241917923616969 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS001G007082P02AtanValue : QI := ⟨((1678978775263 : Rat) / 1099511627776), ((1678978775265 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5ddba4a58df6dd3a : q11EdgeS001G007082P02AtanSeries.lo = N3.frac (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b63f1ecb55523c99 : q11EdgeS001G007082P02AtanSeries.hi = N3.frac (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P02AtanSeries_exact : atser q11EdgeS001G007082P02AtanRatio = q11EdgeS001G007082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G007082P02AtanRatio q11EdgeS001G007082P02AtanDown q11EdgeS001G007082P02AtanUp q11EdgeS001G007082P02AtanH0 q11EdgeS001G007082P02AtanP6 q11EdgeS001G007082P02AtanSeries
    q11EdgeS001G007082P02AtanDown_exact q11EdgeS001G007082P02AtanUp_exact q11EdgeS001G007082P02AtanH0_exact q11EdgeS001G007082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P02AtanDown = N3.frac (3010051013) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G007082P02AtanUp = N3.frac (48160816209) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G007082P02AtanH0 = N3.frac (8132501658844112851839605583391375557224820412647020943901136997717992864453669187168282348239926455933168529693) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_aad9cf6e7849def7
  have hBridge7 : q11EdgeS001G007082P02AtanP6 = N3.frac (553205221524377236972276817774855769570262524931641672782579974274767069422740270012535783197330142014566109766481) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_98674aed94bbba69
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (3010051013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3010051013 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G007082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3010051013 : Int) * (8132501658844112851839605583391375557224820412647020943901136997717992864453669187168282348239926455933168529693 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (24479244856427902298766123699807665971488010151831243403621833591832823109975538628402774883789609395727133793102135229009 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanH0) = N3.frac (24479244856427902298766123699807665971488010151831243403621833591832823109975538628402774883789609395727133793102135229009) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3010051013 : Int) * (553205221524377236972276817774855769570262524931641672782579974274767069422740270012535783197330142014566109766481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1665175937446341106342542888259621015123863287846425772912219380319276557654960674987126856911871972866378579458065327495253 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanP6) = N3.frac (1665175937446341106342542888259621015123863287846425772912219380319276557654960674987126856911871972866378579458065327495253) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1665175937446341106342542888259621015123863287846425772912219380319276557654960674987126856911871972866378579458065327495253 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (1665175937446341106342542888259621015123863287846425772912219380319276557654960674987126856911871972866378579458065327495253 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanP6) / (13 : Rat)) = N3.frac (1665175937446341106342542888259621015123863287846425772912219380319276557654960674987126856911871972866378579458065327495253) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((24479244856427902298766123699807665971488010151831243403621833591832823109975538628402774883789609395727133793102135229009 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (1665175937446341106342542888259621015123863287846425772912219380319276557654960674987126856911871972866378579458065327495253 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanH0) - ((q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanP6) / (13 : Rat))) = N3.frac (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((24479244856427902298766123699807665971488010151831243403621833591832823109975538628402774883789609395727133793102135229009 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (1665175937446341106342542888259621015123863287846425772912219380319276557654960674987126856911871972866378579458065327495253 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1502799550667405726233969601112817283338783918058431363820286057015891507673055924788106377063222634670341491132081391745849784360400841914046077 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanH0) + ((q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanP6) / (13 : Rat))) = N3.frac (1502799550667405726233969601112817283338783918058431363820286057015891507673055924788106377063222634670341491132081391745849784360400841914046077) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48160816209 : Int) * 68719476736 - (3010051013 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G007082P02AtanUp - q11EdgeS001G007082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1502799550667405726233969601112817283338783918058431363820286057015891507673055924788106377063222634670341491132081391745849784360400841914046077 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanH0) + ((q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P02AtanUp - q11EdgeS001G007082P02AtanDown)) = N3.frac (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G007082P02AtanSeries.lo = N3.frac (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5ddba4a58df6dd3a
  have hBridge52 : q11EdgeS001G007082P02AtanSeries.hi = N3.frac (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b63f1ecb55523c99
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanH0) - ((q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanP6) / (13 : Rat))) = q11EdgeS001G007082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanH0) + ((q11EdgeS001G007082P02AtanDown * q11EdgeS001G007082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P02AtanUp - q11EdgeS001G007082P02AtanDown)) = q11EdgeS001G007082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_54d8bae0714259cd : q11EdgeS001G007082P02AtanShifted.lo = N3.frac (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9cc6d039b76f4a0a : q11EdgeS001G007082P02AtanShifted.hi = N3.frac (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P02AtanShifted_exact : atanS q11EdgeS001G007082P02AtanReduced = q11EdgeS001G007082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G007082P02AtanReduced q11EdgeS001G007082P02AtanRatio q11EdgeS001G007082P02AtanIndex q11EdgeS001G007082P02AtanSeries q11EdgeS001G007082P02AtanShifted
    q11EdgeS001G007082P02AtanIndex_exact q11EdgeS001G007082P02AtanRatio_exact q11EdgeS001G007082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P02AtanSeries.lo = N3.frac (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5ddba4a58df6dd3a
  have hBridge5 : q11EdgeS001G007082P02AtanSeries.hi = N3.frac (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b63f1ecb55523c99
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G007082P02AtanSeries.lo) = N3.frac (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G007082P02AtanSeries.hi) = N3.frac (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G007082P02AtanShifted.lo = N3.frac (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_54d8bae0714259cd
  have hBridge17 : q11EdgeS001G007082P02AtanShifted.hi = N3.frac (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9cc6d039b76f4a0a
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G007082P02AtanSeries.lo) = q11EdgeS001G007082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G007082P02AtanSeries.hi) = q11EdgeS001G007082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G007082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9a275f248076c620 : q11EdgeS001G007082P02AtanPositive.lo = N3.frac (999907955820548641091853122239321968024656766483103548528139764247156454885259701458204252460018398614266154536477608527237375293870697018269779016760246867767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b12c87044ca92b87 : q11EdgeS001G007082P02AtanPositive.hi = N3.frac (999907955821144186637512025839969544775316591026222148613708718806826984425682132789491976185150463335552917980724252532217166239164639457675980241917923616969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G007082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P02AtanPositive_exact : atanP q11EdgeS001G007082P02AtanMagnitude = q11EdgeS001G007082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G007082P02AtanMagnitude q11EdgeS001G007082P02AtanReduced q11EdgeS001G007082P02AtanShifted q11EdgeS001G007082P02AtanPositive
    q11EdgeS001G007082P02AtanReduced_exact q11EdgeS001G007082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P02AtanMagnitude = N3.frac (9527681146730783721509) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (1 : Int) * 417331557950000000000 < (9527681146730783721509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9110349588780783721508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G007082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G007082P02AtanShifted.lo = N3.frac (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_54d8bae0714259cd
  have hBridge24 : q11EdgeS001G007082P02AtanShifted.hi = N3.frac (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9cc6d039b76f4a0a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (1502799550698629452826887627450244700069965219413754940835361971423030070850252328990632478610681546451081732955930638520288890333659877148841597 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (999907955820548641091853122239321968024656766483103548528139764247156454885259701458204252460018398614266154536477608527237375293870697018269779016760246867767 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P02AtanShifted.hi) = N3.frac (999907955820548641091853122239321968024656766483103548528139764247156454885259701458204252460018398614266154536477608527237375293870697018269779016760246867767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (1502799550667405714694300354609673416384961702419257729011913472240160901391375619175519832514345157009552372732808619781846228716008122371942787 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (999907955821144186637512025839969544775316591026222148613708718806826984425682132789491976185150463335552917980724252532217166239164639457675980241917923616969 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P02AtanShifted.lo) = N3.frac (999907955821144186637512025839969544775316591026222148613708718806826984425682132789491976185150463335552917980724252532217166239164639457675980241917923616969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G007082P02AtanPositive.lo = N3.frac (999907955820548641091853122239321968024656766483103548528139764247156454885259701458204252460018398614266154536477608527237375293870697018269779016760246867767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9a275f248076c620
  have hBridge46 : q11EdgeS001G007082P02AtanPositive.hi = N3.frac (999907955821144186637512025839969544775316591026222148613708718806826984425682132789491976185150463335552917980724252532217166239164639457675980241917923616969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b12c87044ca92b87
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (999907955820548641091853122239321968024656766483103548528139764247156454885259701458204252460018398614266154536477608527237375293870697018269779016760246867767 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (999907955820548641091853122239321968024656766483103548528139764247156454885259701458204252460018398614266154536477608527237375293870697018269779016760246867767 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P02AtanShifted.hi) = q11EdgeS001G007082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (999907955821144186637512025839969544775316591026222148613708718806826984425682132789491976185150463335552917980724252532217166239164639457675980241917923616969 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (999907955821144186637512025839969544775316591026222148613708718806826984425682132789491976185150463335552917980724252532217166239164639457675980241917923616969 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P02AtanShifted.lo) = q11EdgeS001G007082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G007082P02AtanValue_exact : atanI q11EdgeS001G007082P02AtanArgument = q11EdgeS001G007082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G007082P02AtanArgument q11EdgeS001G007082P02AtanMagnitude q11EdgeS001G007082P02AtanPositive q11EdgeS001G007082P02AtanValue
    q11EdgeS001G007082P02AtanMagnitude_exact q11EdgeS001G007082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P02AtanArgument = N3.frac (9527681146730783721509) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (0 : Int) * 417331557950000000000 ≤ (9527681146730783721509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9527681146730783721509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G007082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P02AtanPositive.lo = N3.frac (999907955820548641091853122239321968024656766483103548528139764247156454885259701458204252460018398614266154536477608527237375293870697018269779016760246867767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9a275f248076c620
  have hBridge10 : q11EdgeS001G007082P02AtanPositive.hi = N3.frac (999907955821144186637512025839969544775316591026222148613708718806826984425682132789491976185150463335552917980724252532217166239164639457675980241917923616969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b12c87044ca92b87
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1678978775263 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (999907955820548641091853122239321968024656766483103548528139764247156454885259701458204252460018398614266154536477608527237375293870697018269779016760246867767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2285155542363092481838298503280994527179268262461946977007727773454672736893585248464579021339450812743154615195683076800522323038413550667819506099596296192 rfl
  have hInt13 : (999907955820548641091853122239321968024656766483103548528139764247156454885259701458204252460018398614266154536477608527237375293870697018269779016760246867767 : Int) * 1099511627776 < ((1678978775263 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 652523851175549155214047520023022290472016233580742893530586792668383261924466603876100938566690145400947801099889516623520800284180530039732180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS001G007082P02AtanPositive.lo) = N3.frac (1678978775263) 1099511627776 := root129_rdn_cert (1678978775263 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1678978775265 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (999907955821144186637512025839969544775316591026222148613708718806826984425682132789491976185150463335552917980724252532217166239164639457675980241917923616969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2285401146618073201437040804854274978871245925551221463334464577377401803281227349629943707102886465331970840632275620807618059780025901990464283618725330943 rfl
  have hInt17 : (999907955821144186637512025839969544775316591026222148613708718806826984425682132789491976185150463335552917980724252532217166239164639457675980241917923616969 : Int) * 1099511627776 ≤ (1678978775265 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 652523605571294174494448777721449010020324255917653619044260055864460532858078961774935573880926709748358984874452924079513704547438917688409535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS001G007082P02AtanPositive.hi) = N3.frac (1678978775265) 1099511627776 := root129_rup_cert (1678978775265 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G007082P02AtanValue.lo = N3.frac (1678978775263) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G007082P02AtanValue.hi = N3.frac (1678978775265) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678978775263 : Int) * 1099511627776 = (1678978775263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G007082P02AtanPositive.lo) = q11EdgeS001G007082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678978775265 : Int) * 1099511627776 = (1678978775265 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G007082P02AtanPositive.hi) = q11EdgeS001G007082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G007082P02 : EV := ⟨⟨((-18878436089 : Rat) / 34359738368), ((-604109954845 : Rat) / 1099511627776)⟩, ⟨((1417037953533 : Rat) / 2199023255552), ((1417037953535 : Rat) / 2199023255552)⟩, ⟨((1678978775263 : Rat) / 1099511627776), ((1678978775265 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G007082P02AtU_exact : edge q11EdgeS001G007082P02U q11EdgeS001G007082Y = q11EdgeS001G007082P02 := by
  refine q11Edge082_exact q11EdgeS001G007082P02U q11EdgeS001G007082Y q11EdgeS001G007082P02LogArgument q11EdgeS001G007082P02AtanArgument q11EdgeS001G007082P02LogValue q11EdgeS001G007082P02AtanValue q11EdgeS001G007082P02
    q11EdgeS001G007082P02LogArgument_exact q11EdgeS001G007082P02AtanArgument_exact q11EdgeS001G007082P02LogValue_exact q11EdgeS001G007082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P02U = N3.frac (9527681146730783721509) (5006642345846226205000) := rfl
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
  have hInt18 : (0 : Int) * 5006642345846226205000 ≤ (9527681146730783721509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9527681146730783721509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G007082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001328469169245241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001328469169245240 rfl
  have hInt22 : (0 : Int) * 1001328469169245241 ≤ (83466311590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83466311590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G007082P02LogValue.lo = N3.frac (1417037953533) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G007082P02LogValue.hi = N3.frac (1417037953535) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1417037953533 : Int) * (2199023255552 : Int) = (1417037953533 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P02LogValue.lo) = N3.frac (1417037953533) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1417037953535 : Int) * (2199023255552 : Int) = (1417037953535 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P02LogValue.hi) = N3.frac (1417037953535) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G007082P02AtanValue.lo = N3.frac (1678978775263) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G007082P02AtanValue.hi = N3.frac (1678978775265) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1417037953533 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-781985302019 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P02LogValue.lo) - (1 : Rat)) = N3.frac (-781985302019) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9527681146730783721509 : Int) * (-781985302019 : Int) * (11009722950747270653692514140160000 : Int) = (-7450506619067004162948784151426671 : Int) * 5006642345846226205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7450506619067004162948784151426671) (11009722950747270653692514140160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83466311590000000 : Int) * (1678978775263 : Int) * (8601346055271305198197276672 : Int) = (1094829418821079235923203125 : Int) * 1001328469169245241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G007082Y * q11EdgeS001G007082P02AtanValue.lo) = N3.frac (1094829418821079235923203125) (8601346055271305198197276672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7450506619067004162948784151426671 : Int) * 8601346055271305198197276672 + (1094829418821079235923203125 : Int) * 11009722950747270653692514140160000) * (11009722950747270653692514140160000 : Int) = (-6049124962976022740967084151426671 : Int) * 11009722950747270653692514140160000 * 8601346055271305198197276672 := rfl
  have hBridge57 : ((q11EdgeS001G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P02AtanValue.lo)) = N3.frac (-6049124962976022740967084151426671) (11009722950747270653692514140160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1417037953535 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-781985302017 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P02LogValue.hi) - (1 : Rat)) = N3.frac (-781985302017) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9527681146730783721509 : Int) * (-781985302017 : Int) * (11009722950747270653692514140160000 : Int) = (-7450506619047948800655322583983653 : Int) * 5006642345846226205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7450506619047948800655322583983653) (11009722950747270653692514140160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (83466311590000000 : Int) * (1678978775265 : Int) * (8601346055271305198197276672 : Int) = (1094829418822383397041796875 : Int) * 1001328469169245241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G007082Y * q11EdgeS001G007082P02AtanValue.hi) = N3.frac (1094829418822383397041796875) (8601346055271305198197276672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7450506619047948800655322583983653 : Int) * 8601346055271305198197276672 + (1094829418822383397041796875 : Int) * 11009722950747270653692514140160000) * (11009722950747270653692514140160000 : Int) = (-6049124962955298052441822583983653 : Int) * 11009722950747270653692514140160000 * 8601346055271305198197276672 := rfl
  have hBridge77 : ((q11EdgeS001G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P02AtanValue.hi)) = N3.frac (-6049124962955298052441822583983653) (11009722950747270653692514140160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11009722950747270653692514140160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-604109954848 : Int) * 11009722950747270653692514140160000 ≤ (-6049124962976022740967084151426671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2720505282308265916148439584866304 rfl
  have hInt80 : (-6049124962976022740967084151426671 : Int) * 1099511627776 < ((-604109954848 : Int)+1) * 11009722950747270653692514140160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8289217668439004737544074555293695 rfl
  have hBridge81 : (rdn ((q11EdgeS001G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P02AtanValue.lo))) = N3.frac (-604109954848) 1099511627776 := root129_rdn_cert (-604109954848 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11009722950747270653692514140160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-604109954845 : Int)-1) * 11009722950747270653692514140160000 < (-6049124962955298052441822583983653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3488095396374659524209338610614271 rfl
  have hInt84 : (-6049124962955298052441822583983653 : Int) * 1099511627776 ≤ (-604109954845 : Int) * 11009722950747270653692514140160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7521627554372611129483175529545728 rfl
  have hBridge85 : (rup ((q11EdgeS001G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P02AtanValue.hi))) = N3.frac (-604109954845) 1099511627776 := root129_rup_cert (-604109954845 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G007082P02.g.lo = N3.frac (-18878436089) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-604109954848 : Int) * 34359738368 = (-18878436089 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P02AtanValue.lo))) = q11EdgeS001G007082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G007082P02.g.hi = N3.frac (-604109954845) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-604109954845 : Int) * 1099511627776 = (-604109954845 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P02AtanValue.hi))) = q11EdgeS001G007082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G007082P02.l.lo = N3.frac (1417037953533) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1417037953533 : Int) * 2199023255552 = (1417037953533 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P02LogValue.lo) = q11EdgeS001G007082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G007082P02.l.hi = N3.frac (1417037953535) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1417037953535 : Int) * 2199023255552 = (1417037953535 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P02LogValue.hi) = q11EdgeS001G007082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G007082P02.a.lo = N3.frac (1678978775263) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1678978775263 : Int) * 1099511627776 = (1678978775263 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G007082P02AtanValue.lo = q11EdgeS001G007082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G007082P02.a.hi = N3.frac (1678978775265) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1678978775265 : Int) * 1099511627776 = (1678978775265 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G007082P02AtanValue.hi = q11EdgeS001G007082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G007082P02_exact : edge (q11EdgeS001G007082X - pinnedEdge 2) q11EdgeS001G007082Y = q11EdgeS001G007082P02 := by
  rw [q11EdgeS001G007082P02U_exact]
  exact q11EdgeS001G007082P02AtU_exact

end Li2Lean.P0.Q11Data
end
