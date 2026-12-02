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
def q11EdgeS001G007082E0U : Rat := ((12031002319653896824009 : Rat) / 5006642345846226205000)
def q11EdgeS001G007082E0LogArgument : Rat := ((144919182444778420381708108810191057118832081 : Rat) / 25066467579220602928519400240028702025000000)
def q11EdgeS001G007082E0AtanArgument : Rat := ((255978772758593549447 : Rat) / 8879394850000000000)
theorem q11EdgeS001G007082E0U_exact : q11EdgeS001G007082X = q11EdgeS001G007082E0U := by
  have hBridge1 : q11EdgeS001G007082X = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : q11EdgeS001G007082E0U = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031002319653896824009 : Int) * 5006642345846226205000 = (12031002319653896824009 : Int) * 5006642345846226205000 := rfl
  have hBridge6 : q11EdgeS001G007082X = q11EdgeS001G007082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G007082E0LogArgument_exact : q11EdgeS001G007082E0U ^ 2 + q11EdgeS001G007082Y ^ 2 = q11EdgeS001G007082E0LogArgument := by
  have hBridge1 : q11EdgeS001G007082E0U = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hInt2 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031002319653896824009 : Int) * (12031002319653896824009 : Int) * (25066467579220602928519400240028702025000000 : Int) = (144745016815517446173505608810191057118832081 : Int) * 5006642345846226205000 * 5006642345846226205000 := rfl
  have hBridge6 : (q11EdgeS001G007082E0U * q11EdgeS001G007082E0U) = N3.frac (144745016815517446173505608810191057118832081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082E0U ^ 2) = (q11EdgeS001G007082E0U * q11EdgeS001G007082E0U) := pow_two q11EdgeS001G007082E0U
  have hBridge8 : (q11EdgeS001G007082E0U ^ 2) = N3.frac (144745016815517446173505608810191057118832081) (25066467579220602928519400240028702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144745016815517446173505608810191057118832081 : Int) * 1002658703168824117140776009601148081 + (6966625170438968328100000000000000 : Int) * 25066467579220602928519400240028702025000000) * (25066467579220602928519400240028702025000000 : Int) = (144919182444778420381708108810191057118832081 : Int) * 25066467579220602928519400240028702025000000 * 1002658703168824117140776009601148081 := rfl
  have hBridge21 : ((q11EdgeS001G007082E0U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = N3.frac (144919182444778420381708108810191057118832081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G007082E0LogArgument = N3.frac (144919182444778420381708108810191057118832081) (25066467579220602928519400240028702025000000) := rfl
  have hInt23 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144919182444778420381708108810191057118832081 : Int) * 25066467579220602928519400240028702025000000 = (144919182444778420381708108810191057118832081 : Int) * 25066467579220602928519400240028702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G007082E0U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = q11EdgeS001G007082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G007082E0AtanArgument_exact : q11EdgeS001G007082E0U / q11EdgeS001G007082Y = q11EdgeS001G007082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G007082E0U = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8879394850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83466311590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031002319653896824009 : Int) * 1001328469169245241 * (8879394850000000000 : Int) = (255978772758593549447 : Int) * 5006642345846226205000 * (83466311590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G007082E0U / q11EdgeS001G007082Y) = N3.frac (255978772758593549447) (8879394850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G007082E0AtanArgument = N3.frac (255978772758593549447) (8879394850000000000) := rfl
  have hInt10 : (8879394850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8879394850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (255978772758593549447 : Int) * 8879394850000000000 = (255978772758593549447 : Int) * 8879394850000000000 := rfl
  have hBridge13 : (q11EdgeS001G007082E0U / q11EdgeS001G007082Y) = q11EdgeS001G007082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G007082E0LogK : Int := 3
def q11EdgeS001G007082E0LogDown : Rat := ((198647263623 : Rat) / 274877906944)
def q11EdgeS001G007082E0LogUp : Rat := ((794589054493 : Rat) / 1099511627776)
def q11EdgeS001G007082E0LogY : Rat := ((-76230643321 : Rat) / 473525170567)
theorem q11EdgeS001G007082E0LogK_exact : logRed q11EdgeS001G007082E0LogArgument = q11EdgeS001G007082E0LogK := by
  have hBridge1 : q11EdgeS001G007082E0LogArgument = N3.frac (144919182444778420381708108810191057118832081) (25066467579220602928519400240028702025000000) := rfl
  have hInt2 : (25066467579220602928519400240028702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10011599668688039759044705739685286532542321 : Int) * 144919182444778420381708108810191057118832081 + (-57881025093197336848260752940995235558099889 : Int) * 25066467579220602928519400240028702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G007082E0LogArgument.num = (144919182444778420381708108810191057118832081 : Int) ∧ q11EdgeS001G007082E0LogArgument.den = (25066467579220602928519400240028702025000000 : Nat) := N3.canonical hInt2 (10011599668688039759044705739685286532542321) (-57881025093197336848260752940995235558099889) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144919182444778420381708108810191057118832081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144919182444778420381708108810191057118832081 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144919182444778420381708108810191057118832081 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (144919182444778420381708108810191057118832081 : Int) * 1 * (100265870316882411714077600960114808100000000 : Int) = (144919182444778420381708108810191057118832081 : Int) * 25066467579220602928519400240028702025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G007082E0LogArgument / pow2z (2 : Int)) = N3.frac (144919182444778420381708108810191057118832081) (100265870316882411714077600960114808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100265870316882411714077600960114808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100265870316882411714077600960114808099999999 rfl
  have hInt41 : (4 : Int) * 100265870316882411714077600960114808100000000 < (144919182444778420381708108810191057118832081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33694066066805614288813922590113938956496242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G007082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G007082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G007082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144919182444778420381708108810191057118832081 : Int) - (Nat.log2 25066467579220602928519400240028702025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G007082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G007082E0LogDown_exact : rdn (q11EdgeS001G007082E0LogArgument / pow2z q11EdgeS001G007082E0LogK) = q11EdgeS001G007082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G007082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G007082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082E0LogArgument = N3.frac (144919182444778420381708108810191057118832081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200531740633764823428155201920229616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144919182444778420381708108810191057118832081 : Int) * 1 * (200531740633764823428155201920229616200000000 : Int) = (144919182444778420381708108810191057118832081 : Int) * 25066467579220602928519400240028702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082E0LogArgument / pow2z q11EdgeS001G007082E0LogK) = N3.frac (144919182444778420381708108810191057118832081) (200531740633764823428155201920229616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200531740633764823428155201920229616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794589054492 : Int) * 200531740633764823428155201920229616200000000 ≤ (144919182444778420381708108810191057118832081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7276327462725987565102286391208073919481856 rfl
  have hInt18 : (144919182444778420381708108810191057118832081 : Int) * 1099511627776 < ((794589054492 : Int)+1) * 200531740633764823428155201920229616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193255413171038835863052915529021542280518143 rfl
  have hBridge19 : (rdn (q11EdgeS001G007082E0LogArgument / pow2z q11EdgeS001G007082E0LogK)) = N3.frac (794589054492) 1099511627776 := root129_rdn_cert (794589054492 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082E0LogDown = N3.frac (198647263623) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794589054492 : Int) * 274877906944 = (198647263623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G007082E0LogArgument / pow2z q11EdgeS001G007082E0LogK)) = q11EdgeS001G007082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082E0LogUp_exact : rup (q11EdgeS001G007082E0LogArgument / pow2z q11EdgeS001G007082E0LogK) = q11EdgeS001G007082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G007082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G007082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082E0LogArgument = N3.frac (144919182444778420381708108810191057118832081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200531740633764823428155201920229616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144919182444778420381708108810191057118832081 : Int) * 1 * (200531740633764823428155201920229616200000000 : Int) = (144919182444778420381708108810191057118832081 : Int) * 25066467579220602928519400240028702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082E0LogArgument / pow2z q11EdgeS001G007082E0LogK) = N3.frac (144919182444778420381708108810191057118832081) (200531740633764823428155201920229616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200531740633764823428155201920229616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794589054493 : Int)-1) * 200531740633764823428155201920229616200000000 < (144919182444778420381708108810191057118832081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7276327462725987565102286391208073919481855 rfl
  have hInt18 : (144919182444778420381708108810191057118832081 : Int) * 1099511627776 ≤ (794589054493 : Int) * 200531740633764823428155201920229616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193255413171038835863052915529021542280518144 rfl
  have hBridge19 : (rup (q11EdgeS001G007082E0LogArgument / pow2z q11EdgeS001G007082E0LogK)) = N3.frac (794589054493) 1099511627776 := root129_rup_cert (794589054493 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082E0LogUp = N3.frac (794589054493) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794589054493 : Int) * 1099511627776 = (794589054493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G007082E0LogArgument / pow2z q11EdgeS001G007082E0LogK)) = q11EdgeS001G007082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082E0LogY_exact : logCoordinate q11EdgeS001G007082E0LogDown = q11EdgeS001G007082E0LogY := by
  have hBridge1 : q11EdgeS001G007082E0LogDown = N3.frac (198647263623) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((198647263623 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-76230643321 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G007082E0LogDown - (1 : Rat)) = N3.frac (-76230643321) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((198647263623 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (473525170567 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G007082E0LogDown + (1 : Rat)) = N3.frac (473525170567) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-76230643321 : Int) * 274877906944 * (473525170567 : Int) = (-76230643321 : Int) * 274877906944 * (473525170567 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G007082E0LogDown - (1 : Rat)) / (q11EdgeS001G007082E0LogDown + (1 : Rat))) = N3.frac (-76230643321) (473525170567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G007082E0LogDown = ((q11EdgeS001G007082E0LogDown - (1 : Rat)) / (q11EdgeS001G007082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G007082E0LogDown = N3.frac (-76230643321) (473525170567) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G007082E0LogY = N3.frac (-76230643321) (473525170567) := rfl
  have hInt23 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-76230643321 : Int) * 473525170567 = (-76230643321 : Int) * 473525170567 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G007082E0LogDown = q11EdgeS001G007082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G007082E0LogH0 : Rat := ((283028699247169015295233710037131403585520988105113516954184139485891795000107241147136438462372328476106040328624960756 : Rat) / 280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255)
def q11EdgeS001G007082E0LogH1 : Rat := ((423696941248289412932252087592980012387532306354055907243861376530108108097535913538112709037061 : Rat) / 1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295)
def q11EdgeS001G007082E0LogH2 : Rat := ((1137161269116157877787241803145342101632434034809114088353386158342705056 : Rat) / 5580377950556394053007470477173315243367544123668439006404781272063618655)
def q11EdgeS001G007082E0LogH3 : Rat := ((5079915132006737025326652894302347154128336672655 : Rat) / 34842195347174545436313227534175025377704933864853)
def q11EdgeS001G007082E0LogH4 : Rat := ((2518786957595772571297748 : Rat) / 22198382628890137867047411)
def q11EdgeS001G007082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082E0LogP1 : Rat := ((5811110981133521909041 : Rat) / 224226087160506443101489)
def q11EdgeS001G007082E0LogP2 : Rat := ((33769010835050603624682304658635953077539681 : Rat) / 50277338163311032375632362964177525797554017121)
def q11EdgeS001G007082E0LogP3 : Rat := ((196235469685579445207191913389993818995444225004288658306550155921 : Rat) / 11273490809204836470722162580148111602762715401350381831120770246593169)
def q11EdgeS001G007082E0LogP4 : Rat := ((1140346092777765065925376599627327939145241829554918516183361843369100387514388129581761 : Rat) / 2527810732787931974427715848572112550711179428562554754492957544592281803159221275844361128641)
def q11EdgeS001G007082E0LogP5 : Rat := ((6626677702033576554512277378814561397684124505215546294807140473130582824504135266240316268334327013614601201 : Rat) / 566801109695370497001670207074483394191287698687521348395676694942843362634953230371567574446601492196800700547646449)
def q11EdgeS001G007082E0LogP6 : Rat := ((38508359562719969404005390284786692979072763648977142345902746583093028879296627709967218466777850114888354101156686131189411358241 : Rat) / 127091595025225918621110552859544835392792243477930642978795730393778132868158280809975833783001291149391375516669395585087052848450997462561)
theorem q11EdgeS001G007082E0LogH6_exact : hsum (q11EdgeS001G007082E0LogY ^ 2) 6 0 = q11EdgeS001G007082E0LogH6 := by
  have hBridge1 : q11EdgeS001G007082E0LogY = N3.frac (-76230643321) (473525170567) := rfl
  have hInt2 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76230643321 : Int) * (-76230643321 : Int) * (224226087160506443101489 : Int) = (5811110981133521909041 : Int) * 473525170567 * 473525170567 := rfl
  have hBridge6 : (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) = N3.frac (5811110981133521909041) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082E0LogY ^ 2) = (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) := pow_two q11EdgeS001G007082E0LogY
  have hBridge8 : (q11EdgeS001G007082E0LogY ^ 2) = N3.frac (5811110981133521909041) (224226087160506443101489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G007082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G007082E0LogH5_exact : hsum (q11EdgeS001G007082E0LogY ^ 2) 5 1 = q11EdgeS001G007082E0LogH5 := by
  have hBridge1 : q11EdgeS001G007082E0LogY = N3.frac (-76230643321) (473525170567) := rfl
  have hInt2 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76230643321 : Int) * (-76230643321 : Int) * (224226087160506443101489 : Int) = (5811110981133521909041 : Int) * 473525170567 * 473525170567 := rfl
  have hBridge6 : (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) = N3.frac (5811110981133521909041) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082E0LogY ^ 2) = (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) := pow_two q11EdgeS001G007082E0LogY
  have hBridge8 : (q11EdgeS001G007082E0LogY ^ 2) = N3.frac (5811110981133521909041) (224226087160506443101489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5811110981133521909041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 224226087160506443101489 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH6)) = q11EdgeS001G007082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082E0LogY ^ 2) 5 0 q11EdgeS001G007082E0LogH6 q11EdgeS001G007082E0LogH5 q11EdgeS001G007082E0LogH6_exact hBridge32
theorem q11EdgeS001G007082E0LogH4_exact : hsum (q11EdgeS001G007082E0LogY ^ 2) 4 2 = q11EdgeS001G007082E0LogH4 := by
  have hBridge1 : q11EdgeS001G007082E0LogY = N3.frac (-76230643321) (473525170567) := rfl
  have hInt2 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76230643321 : Int) * (-76230643321 : Int) * (224226087160506443101489 : Int) = (5811110981133521909041 : Int) * 473525170567 * 473525170567 := rfl
  have hBridge6 : (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) = N3.frac (5811110981133521909041) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082E0LogY ^ 2) = (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) := pow_two q11EdgeS001G007082E0LogY
  have hBridge8 : (q11EdgeS001G007082E0LogY ^ 2) = N3.frac (5811110981133521909041) (224226087160506443101489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082E0LogH4 = N3.frac (2518786957595772571297748) (22198382628890137867047411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2466486958765570874116379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5811110981133521909041 : Int) * (1 : Int) * (2466486958765570874116379 : Int) = (5811110981133521909041 : Int) * 224226087160506443101489 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH5) = N3.frac (5811110981133521909041) (2466486958765570874116379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2466486958765570874116379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22198382628890137867047411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2466486958765570874116379 + (5811110981133521909041 : Int) * 9) * (22198382628890137867047411 : Int) = (2518786957595772571297748 : Int) * 9 * 2466486958765570874116379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH5)) = N3.frac (2518786957595772571297748) (22198382628890137867047411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22198382628890137867047411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22198382628890137867047411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2518786957595772571297748 : Int) * 22198382628890137867047411 = (2518786957595772571297748 : Int) * 22198382628890137867047411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH5)) = q11EdgeS001G007082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082E0LogY ^ 2) 4 1 q11EdgeS001G007082E0LogH5 q11EdgeS001G007082E0LogH4 q11EdgeS001G007082E0LogH5_exact hBridge32
theorem q11EdgeS001G007082E0LogH3_exact : hsum (q11EdgeS001G007082E0LogY ^ 2) 3 3 = q11EdgeS001G007082E0LogH3 := by
  have hBridge1 : q11EdgeS001G007082E0LogY = N3.frac (-76230643321) (473525170567) := rfl
  have hInt2 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76230643321 : Int) * (-76230643321 : Int) * (224226087160506443101489 : Int) = (5811110981133521909041 : Int) * 473525170567 * 473525170567 := rfl
  have hBridge6 : (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) = N3.frac (5811110981133521909041) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082E0LogY ^ 2) = (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) := pow_two q11EdgeS001G007082E0LogY
  have hBridge8 : (q11EdgeS001G007082E0LogY ^ 2) = N3.frac (5811110981133521909041) (224226087160506443101489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082E0LogH3 = N3.frac (5079915132006737025326652894302347154128336672655) (34842195347174545436313227534175025377704933864853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082E0LogH4 = N3.frac (2518786957595772571297748) (22198382628890137867047411) := rfl
  have hInt19 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22198382628890137867047411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4977456478167792205187603933453575053957847694979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5811110981133521909041 : Int) * (2518786957595772571297748 : Int) * (4977456478167792205187603933453575053957847694979 : Int) = (14636950548420688591292708692681728595784139668 : Int) * 224226087160506443101489 * 22198382628890137867047411 := rfl
  have hBridge23 : ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH4) = N3.frac (14636950548420688591292708692681728595784139668) (4977456478167792205187603933453575053957847694979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4977456478167792205187603933453575053957847694979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34842195347174545436313227534175025377704933864853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4977456478167792205187603933453575053957847694979 + (14636950548420688591292708692681728595784139668 : Int) * 7) * (34842195347174545436313227534175025377704933864853 : Int) = (5079915132006737025326652894302347154128336672655 : Int) * 7 * 4977456478167792205187603933453575053957847694979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH4)) = N3.frac (5079915132006737025326652894302347154128336672655) (34842195347174545436313227534175025377704933864853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34842195347174545436313227534175025377704933864853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34842195347174545436313227534175025377704933864853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5079915132006737025326652894302347154128336672655 : Int) * 34842195347174545436313227534175025377704933864853 = (5079915132006737025326652894302347154128336672655 : Int) * 34842195347174545436313227534175025377704933864853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH4)) = q11EdgeS001G007082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082E0LogY ^ 2) 3 2 q11EdgeS001G007082E0LogH4 q11EdgeS001G007082E0LogH3 q11EdgeS001G007082E0LogH4_exact hBridge32
theorem q11EdgeS001G007082E0LogH2_exact : hsum (q11EdgeS001G007082E0LogY ^ 2) 2 4 = q11EdgeS001G007082E0LogH2 := by
  have hBridge1 : q11EdgeS001G007082E0LogY = N3.frac (-76230643321) (473525170567) := rfl
  have hInt2 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76230643321 : Int) * (-76230643321 : Int) * (224226087160506443101489 : Int) = (5811110981133521909041 : Int) * 473525170567 * 473525170567 := rfl
  have hBridge6 : (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) = N3.frac (5811110981133521909041) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082E0LogY ^ 2) = (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) := pow_two q11EdgeS001G007082E0LogY
  have hBridge8 : (q11EdgeS001G007082E0LogY ^ 2) = N3.frac (5811110981133521909041) (224226087160506443101489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082E0LogH2 = N3.frac (1137161269116157877787241803145342101632434034809114088353386158342705056) (5580377950556394053007470477173315243367544123668439006404781272063618655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082E0LogH3 = N3.frac (5079915132006737025326652894302347154128336672655) (34842195347174545436313227534175025377704933864853) := rfl
  have hInt19 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34842195347174545436313227534175025377704933864853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1116075590111278810601494095434663048673508824733687801280956254412723731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5811110981133521909041 : Int) * (5079915132006737025326652894302347154128336672655 : Int) * (1116075590111278810601494095434663048673508824733687801280956254412723731 : Int) = (4217135800975813437149541542135810591785042015085257414485980785996265 : Int) * 224226087160506443101489 * 34842195347174545436313227534175025377704933864853 := rfl
  have hBridge23 : ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH3) = N3.frac (4217135800975813437149541542135810591785042015085257414485980785996265) (1116075590111278810601494095434663048673508824733687801280956254412723731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1116075590111278810601494095434663048673508824733687801280956254412723731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5580377950556394053007470477173315243367544123668439006404781272063618655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1116075590111278810601494095434663048673508824733687801280956254412723731 + (4217135800975813437149541542135810591785042015085257414485980785996265 : Int) * 5) * (5580377950556394053007470477173315243367544123668439006404781272063618655 : Int) = (1137161269116157877787241803145342101632434034809114088353386158342705056 : Int) * 5 * 1116075590111278810601494095434663048673508824733687801280956254412723731 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH3)) = N3.frac (1137161269116157877787241803145342101632434034809114088353386158342705056) (5580377950556394053007470477173315243367544123668439006404781272063618655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5580377950556394053007470477173315243367544123668439006404781272063618655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5580377950556394053007470477173315243367544123668439006404781272063618655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1137161269116157877787241803145342101632434034809114088353386158342705056 : Int) * 5580377950556394053007470477173315243367544123668439006404781272063618655 = (1137161269116157877787241803145342101632434034809114088353386158342705056 : Int) * 5580377950556394053007470477173315243367544123668439006404781272063618655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH3)) = q11EdgeS001G007082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082E0LogY ^ 2) 2 3 q11EdgeS001G007082E0LogH3 q11EdgeS001G007082E0LogH2 q11EdgeS001G007082E0LogH3_exact hBridge32
theorem q11EdgeS001G007082E0LogH1_exact : hsum (q11EdgeS001G007082E0LogY ^ 2) 1 5 = q11EdgeS001G007082E0LogH1 := by
  have hBridge1 : q11EdgeS001G007082E0LogY = N3.frac (-76230643321) (473525170567) := rfl
  have hInt2 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76230643321 : Int) * (-76230643321 : Int) * (224226087160506443101489 : Int) = (5811110981133521909041 : Int) * 473525170567 * 473525170567 := rfl
  have hBridge6 : (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) = N3.frac (5811110981133521909041) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082E0LogY ^ 2) = (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) := pow_two q11EdgeS001G007082E0LogY
  have hBridge8 : (q11EdgeS001G007082E0LogY ^ 2) = N3.frac (5811110981133521909041) (224226087160506443101489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082E0LogH1 = N3.frac (423696941248289412932252087592980012387532306354055907243861376530108108097535913538112709037061) (1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082E0LogH2 = N3.frac (1137161269116157877787241803145342101632434034809114088353386158342705056) (5580377950556394053007470477173315243367544123668439006404781272063618655) := rfl
  have hInt19 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5580377950556394053007470477173315243367544123668439006404781272063618655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5811110981133521909041 : Int) * (1137161269116157877787241803145342101632434034809114088353386158342705056 : Int) * (1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295 : Int) = (6608170338280637151678972578581441520187700641234372752523381672381610576264403023793122811296 : Int) * 224226087160506443101489 * 5580377950556394053007470477173315243367544123668439006404781272063618655 := rfl
  have hBridge23 : ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH2) = N3.frac (6608170338280637151678972578581441520187700641234372752523381672381610576264403023793122811296) (1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295 + (6608170338280637151678972578581441520187700641234372752523381672381610576264403023793122811296 : Int) * 3) * (1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295 : Int) = (423696941248289412932252087592980012387532306354055907243861376530108108097535913538112709037061 : Int) * 3 * 1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH2)) = N3.frac (423696941248289412932252087592980012387532306354055907243861376530108108097535913538112709037061) (1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (423696941248289412932252087592980012387532306354055907243861376530108108097535913538112709037061 : Int) * 1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295 = (423696941248289412932252087592980012387532306354055907243861376530108108097535913538112709037061 : Int) * 1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH2)) = q11EdgeS001G007082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082E0LogY ^ 2) 1 4 q11EdgeS001G007082E0LogH2 q11EdgeS001G007082E0LogH1 q11EdgeS001G007082E0LogH2_exact hBridge32
theorem q11EdgeS001G007082E0LogH0_exact : hsum (q11EdgeS001G007082E0LogY ^ 2) 0 6 = q11EdgeS001G007082E0LogH0 := by
  have hBridge1 : q11EdgeS001G007082E0LogY = N3.frac (-76230643321) (473525170567) := rfl
  have hInt2 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76230643321 : Int) * (-76230643321 : Int) * (224226087160506443101489 : Int) = (5811110981133521909041 : Int) * 473525170567 * 473525170567 := rfl
  have hBridge6 : (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) = N3.frac (5811110981133521909041) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082E0LogY ^ 2) = (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) := pow_two q11EdgeS001G007082E0LogY
  have hBridge8 : (q11EdgeS001G007082E0LogY ^ 2) = N3.frac (5811110981133521909041) (224226087160506443101489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082E0LogH0 = N3.frac (283028699247169015295233710037131403585520988105113516954184139485891795000107241147136438462372328476106040328624960756) (280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082E0LogH1 = N3.frac (423696941248289412932252087592980012387532306354055907243861376530108108097535913538112709037061) (1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295) := rfl
  have hInt19 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5811110981133521909041 : Int) * (423696941248289412932252087592980012387532306354055907243861376530108108097535913538112709037061 : Int) * (280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255 : Int) = (2462149947960619279406957535262123460833577254790449498324175489184330495805392113210489111304589838689693557539968501 : Int) * 224226087160506443101489 * 1251266312730026327341719345043195712602033817138464603474013984573179492563814531542958758677295 := rfl
  have hBridge23 : ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH1) = N3.frac (2462149947960619279406957535262123460833577254790449498324175489184330495805392113210489111304589838689693557539968501) (280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255 + (2462149947960619279406957535262123460833577254790449498324175489184330495805392113210489111304589838689693557539968501 : Int) * 1) * (280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255 : Int) = (283028699247169015295233710037131403585520988105113516954184139485891795000107241147136438462372328476106040328624960756 : Int) * 1 * 280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH1)) = N3.frac (283028699247169015295233710037131403585520988105113516954184139485891795000107241147136438462372328476106040328624960756) (280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283028699247169015295233710037131403585520988105113516954184139485891795000107241147136438462372328476106040328624960756 : Int) * 280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255 = (283028699247169015295233710037131403585520988105113516954184139485891795000107241147136438462372328476106040328624960756 : Int) * 280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082E0LogY ^ 2) * q11EdgeS001G007082E0LogH1)) = q11EdgeS001G007082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082E0LogY ^ 2) 0 5 q11EdgeS001G007082E0LogH1 q11EdgeS001G007082E0LogH0 q11EdgeS001G007082E0LogH1_exact hBridge32
theorem q11EdgeS001G007082E0LogP0_exact : (q11EdgeS001G007082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G007082E0LogP0 := by
  have hBridge1 : q11EdgeS001G007082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G007082E0LogP1_exact : (q11EdgeS001G007082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G007082E0LogP1 := by
  have hBridge1 : q11EdgeS001G007082E0LogP1 = N3.frac (5811110981133521909041) (224226087160506443101489) := rfl
  have hBridge2 : q11EdgeS001G007082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082E0LogY = N3.frac (-76230643321) (473525170567) := rfl
  have hInt4 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76230643321 : Int) * (-76230643321 : Int) * (224226087160506443101489 : Int) = (5811110981133521909041 : Int) * 473525170567 * 473525170567 := rfl
  have hBridge8 : (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) = N3.frac (5811110981133521909041) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082E0LogY ^ 2) = (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) := pow_two q11EdgeS001G007082E0LogY
  have hBridge10 : (q11EdgeS001G007082E0LogY ^ 2) = N3.frac (5811110981133521909041) (224226087160506443101489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5811110981133521909041 : Int) * (224226087160506443101489 : Int) = (5811110981133521909041 : Int) * 1 * 224226087160506443101489 := rfl
  have hBridge15 : (q11EdgeS001G007082E0LogP0 * (q11EdgeS001G007082E0LogY ^ 2)) = N3.frac (5811110981133521909041) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5811110981133521909041 : Int) * 224226087160506443101489 = (5811110981133521909041 : Int) * 224226087160506443101489 := rfl
  have hBridge19 : (q11EdgeS001G007082E0LogP0 * (q11EdgeS001G007082E0LogY ^ 2)) = q11EdgeS001G007082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082E0LogY ^ 2) 0 q11EdgeS001G007082E0LogP0 q11EdgeS001G007082E0LogP1 q11EdgeS001G007082E0LogP0_exact hBridge19
theorem q11EdgeS001G007082E0LogP2_exact : (q11EdgeS001G007082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G007082E0LogP2 := by
  have hBridge1 : q11EdgeS001G007082E0LogP2 = N3.frac (33769010835050603624682304658635953077539681) (50277338163311032375632362964177525797554017121) := rfl
  have hBridge2 : q11EdgeS001G007082E0LogP1 = N3.frac (5811110981133521909041) (224226087160506443101489) := rfl
  have hBridge3 : q11EdgeS001G007082E0LogY = N3.frac (-76230643321) (473525170567) := rfl
  have hInt4 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76230643321 : Int) * (-76230643321 : Int) * (224226087160506443101489 : Int) = (5811110981133521909041 : Int) * 473525170567 * 473525170567 := rfl
  have hBridge8 : (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) = N3.frac (5811110981133521909041) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082E0LogY ^ 2) = (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) := pow_two q11EdgeS001G007082E0LogY
  have hBridge10 : (q11EdgeS001G007082E0LogY ^ 2) = N3.frac (5811110981133521909041) (224226087160506443101489) := hBridge9.trans hBridge8
  have hInt11 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50277338163311032375632362964177525797554017121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5811110981133521909041 : Int) * (5811110981133521909041 : Int) * (50277338163311032375632362964177525797554017121 : Int) = (33769010835050603624682304658635953077539681 : Int) * 224226087160506443101489 * 224226087160506443101489 := rfl
  have hBridge15 : (q11EdgeS001G007082E0LogP1 * (q11EdgeS001G007082E0LogY ^ 2)) = N3.frac (33769010835050603624682304658635953077539681) (50277338163311032375632362964177525797554017121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50277338163311032375632362964177525797554017121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50277338163311032375632362964177525797554017121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33769010835050603624682304658635953077539681 : Int) * 50277338163311032375632362964177525797554017121 = (33769010835050603624682304658635953077539681 : Int) * 50277338163311032375632362964177525797554017121 := rfl
  have hBridge19 : (q11EdgeS001G007082E0LogP1 * (q11EdgeS001G007082E0LogY ^ 2)) = q11EdgeS001G007082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082E0LogY ^ 2) 1 q11EdgeS001G007082E0LogP1 q11EdgeS001G007082E0LogP2 q11EdgeS001G007082E0LogP1_exact hBridge19
theorem q11EdgeS001G007082E0LogP3_exact : (q11EdgeS001G007082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G007082E0LogP3 := by
  have hBridge1 : q11EdgeS001G007082E0LogP3 = N3.frac (196235469685579445207191913389993818995444225004288658306550155921) (11273490809204836470722162580148111602762715401350381831120770246593169) := rfl
  have hBridge2 : q11EdgeS001G007082E0LogP2 = N3.frac (33769010835050603624682304658635953077539681) (50277338163311032375632362964177525797554017121) := rfl
  have hBridge3 : q11EdgeS001G007082E0LogY = N3.frac (-76230643321) (473525170567) := rfl
  have hInt4 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76230643321 : Int) * (-76230643321 : Int) * (224226087160506443101489 : Int) = (5811110981133521909041 : Int) * 473525170567 * 473525170567 := rfl
  have hBridge8 : (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) = N3.frac (5811110981133521909041) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082E0LogY ^ 2) = (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) := pow_two q11EdgeS001G007082E0LogY
  have hBridge10 : (q11EdgeS001G007082E0LogY ^ 2) = N3.frac (5811110981133521909041) (224226087160506443101489) := hBridge9.trans hBridge8
  have hInt11 : (50277338163311032375632362964177525797554017121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11273490809204836470722162580148111602762715401350381831120770246593169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33769010835050603624682304658635953077539681 : Int) * (5811110981133521909041 : Int) * (11273490809204836470722162580148111602762715401350381831120770246593169 : Int) = (196235469685579445207191913389993818995444225004288658306550155921 : Int) * 50277338163311032375632362964177525797554017121 * 224226087160506443101489 := rfl
  have hBridge15 : (q11EdgeS001G007082E0LogP2 * (q11EdgeS001G007082E0LogY ^ 2)) = N3.frac (196235469685579445207191913389993818995444225004288658306550155921) (11273490809204836470722162580148111602762715401350381831120770246593169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11273490809204836470722162580148111602762715401350381831120770246593169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11273490809204836470722162580148111602762715401350381831120770246593169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (196235469685579445207191913389993818995444225004288658306550155921 : Int) * 11273490809204836470722162580148111602762715401350381831120770246593169 = (196235469685579445207191913389993818995444225004288658306550155921 : Int) * 11273490809204836470722162580148111602762715401350381831120770246593169 := rfl
  have hBridge19 : (q11EdgeS001G007082E0LogP2 * (q11EdgeS001G007082E0LogY ^ 2)) = q11EdgeS001G007082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082E0LogY ^ 2) 2 q11EdgeS001G007082E0LogP2 q11EdgeS001G007082E0LogP3 q11EdgeS001G007082E0LogP2_exact hBridge19
theorem q11EdgeS001G007082E0LogP4_exact : (q11EdgeS001G007082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G007082E0LogP4 := by
  have hBridge1 : q11EdgeS001G007082E0LogP4 = N3.frac (1140346092777765065925376599627327939145241829554918516183361843369100387514388129581761) (2527810732787931974427715848572112550711179428562554754492957544592281803159221275844361128641) := rfl
  have hBridge2 : q11EdgeS001G007082E0LogP3 = N3.frac (196235469685579445207191913389993818995444225004288658306550155921) (11273490809204836470722162580148111602762715401350381831120770246593169) := rfl
  have hBridge3 : q11EdgeS001G007082E0LogY = N3.frac (-76230643321) (473525170567) := rfl
  have hInt4 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76230643321 : Int) * (-76230643321 : Int) * (224226087160506443101489 : Int) = (5811110981133521909041 : Int) * 473525170567 * 473525170567 := rfl
  have hBridge8 : (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) = N3.frac (5811110981133521909041) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082E0LogY ^ 2) = (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) := pow_two q11EdgeS001G007082E0LogY
  have hBridge10 : (q11EdgeS001G007082E0LogY ^ 2) = N3.frac (5811110981133521909041) (224226087160506443101489) := hBridge9.trans hBridge8
  have hInt11 : (11273490809204836470722162580148111602762715401350381831120770246593169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2527810732787931974427715848572112550711179428562554754492957544592281803159221275844361128641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (196235469685579445207191913389993818995444225004288658306550155921 : Int) * (5811110981133521909041 : Int) * (2527810732787931974427715848572112550711179428562554754492957544592281803159221275844361128641 : Int) = (1140346092777765065925376599627327939145241829554918516183361843369100387514388129581761 : Int) * 11273490809204836470722162580148111602762715401350381831120770246593169 * 224226087160506443101489 := rfl
  have hBridge15 : (q11EdgeS001G007082E0LogP3 * (q11EdgeS001G007082E0LogY ^ 2)) = N3.frac (1140346092777765065925376599627327939145241829554918516183361843369100387514388129581761) (2527810732787931974427715848572112550711179428562554754492957544592281803159221275844361128641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2527810732787931974427715848572112550711179428562554754492957544592281803159221275844361128641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2527810732787931974427715848572112550711179428562554754492957544592281803159221275844361128641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1140346092777765065925376599627327939145241829554918516183361843369100387514388129581761 : Int) * 2527810732787931974427715848572112550711179428562554754492957544592281803159221275844361128641 = (1140346092777765065925376599627327939145241829554918516183361843369100387514388129581761 : Int) * 2527810732787931974427715848572112550711179428562554754492957544592281803159221275844361128641 := rfl
  have hBridge19 : (q11EdgeS001G007082E0LogP3 * (q11EdgeS001G007082E0LogY ^ 2)) = q11EdgeS001G007082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082E0LogY ^ 2) 3 q11EdgeS001G007082E0LogP3 q11EdgeS001G007082E0LogP4 q11EdgeS001G007082E0LogP3_exact hBridge19
theorem q11EdgeS001G007082E0LogP5_exact : (q11EdgeS001G007082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G007082E0LogP5 := by
  have hBridge1 : q11EdgeS001G007082E0LogP5 = N3.frac (6626677702033576554512277378814561397684124505215546294807140473130582824504135266240316268334327013614601201) (566801109695370497001670207074483394191287698687521348395676694942843362634953230371567574446601492196800700547646449) := rfl
  have hBridge2 : q11EdgeS001G007082E0LogP4 = N3.frac (1140346092777765065925376599627327939145241829554918516183361843369100387514388129581761) (2527810732787931974427715848572112550711179428562554754492957544592281803159221275844361128641) := rfl
  have hBridge3 : q11EdgeS001G007082E0LogY = N3.frac (-76230643321) (473525170567) := rfl
  have hInt4 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76230643321 : Int) * (-76230643321 : Int) * (224226087160506443101489 : Int) = (5811110981133521909041 : Int) * 473525170567 * 473525170567 := rfl
  have hBridge8 : (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) = N3.frac (5811110981133521909041) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082E0LogY ^ 2) = (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) := pow_two q11EdgeS001G007082E0LogY
  have hBridge10 : (q11EdgeS001G007082E0LogY ^ 2) = N3.frac (5811110981133521909041) (224226087160506443101489) := hBridge9.trans hBridge8
  have hInt11 : (2527810732787931974427715848572112550711179428562554754492957544592281803159221275844361128641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (566801109695370497001670207074483394191287698687521348395676694942843362634953230371567574446601492196800700547646449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1140346092777765065925376599627327939145241829554918516183361843369100387514388129581761 : Int) * (5811110981133521909041 : Int) * (566801109695370497001670207074483394191287698687521348395676694942843362634953230371567574446601492196800700547646449 : Int) = (6626677702033576554512277378814561397684124505215546294807140473130582824504135266240316268334327013614601201 : Int) * 2527810732787931974427715848572112550711179428562554754492957544592281803159221275844361128641 * 224226087160506443101489 := rfl
  have hBridge15 : (q11EdgeS001G007082E0LogP4 * (q11EdgeS001G007082E0LogY ^ 2)) = N3.frac (6626677702033576554512277378814561397684124505215546294807140473130582824504135266240316268334327013614601201) (566801109695370497001670207074483394191287698687521348395676694942843362634953230371567574446601492196800700547646449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (566801109695370497001670207074483394191287698687521348395676694942843362634953230371567574446601492196800700547646449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (566801109695370497001670207074483394191287698687521348395676694942843362634953230371567574446601492196800700547646449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6626677702033576554512277378814561397684124505215546294807140473130582824504135266240316268334327013614601201 : Int) * 566801109695370497001670207074483394191287698687521348395676694942843362634953230371567574446601492196800700547646449 = (6626677702033576554512277378814561397684124505215546294807140473130582824504135266240316268334327013614601201 : Int) * 566801109695370497001670207074483394191287698687521348395676694942843362634953230371567574446601492196800700547646449 := rfl
  have hBridge19 : (q11EdgeS001G007082E0LogP4 * (q11EdgeS001G007082E0LogY ^ 2)) = q11EdgeS001G007082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082E0LogY ^ 2) 4 q11EdgeS001G007082E0LogP4 q11EdgeS001G007082E0LogP5 q11EdgeS001G007082E0LogP4_exact hBridge19
theorem q11EdgeS001G007082E0LogP6_exact : (q11EdgeS001G007082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G007082E0LogP6 := by
  have hBridge1 : q11EdgeS001G007082E0LogP6 = N3.frac (38508359562719969404005390284786692979072763648977142345902746583093028879296627709967218466777850114888354101156686131189411358241) (127091595025225918621110552859544835392792243477930642978795730393778132868158280809975833783001291149391375516669395585087052848450997462561) := rfl
  have hBridge2 : q11EdgeS001G007082E0LogP5 = N3.frac (6626677702033576554512277378814561397684124505215546294807140473130582824504135266240316268334327013614601201) (566801109695370497001670207074483394191287698687521348395676694942843362634953230371567574446601492196800700547646449) := rfl
  have hBridge3 : q11EdgeS001G007082E0LogY = N3.frac (-76230643321) (473525170567) := rfl
  have hInt4 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76230643321 : Int) * (-76230643321 : Int) * (224226087160506443101489 : Int) = (5811110981133521909041 : Int) * 473525170567 * 473525170567 := rfl
  have hBridge8 : (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) = N3.frac (5811110981133521909041) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082E0LogY ^ 2) = (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) := pow_two q11EdgeS001G007082E0LogY
  have hBridge10 : (q11EdgeS001G007082E0LogY ^ 2) = N3.frac (5811110981133521909041) (224226087160506443101489) := hBridge9.trans hBridge8
  have hInt11 : (566801109695370497001670207074483394191287698687521348395676694942843362634953230371567574446601492196800700547646449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127091595025225918621110552859544835392792243477930642978795730393778132868158280809975833783001291149391375516669395585087052848450997462561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6626677702033576554512277378814561397684124505215546294807140473130582824504135266240316268334327013614601201 : Int) * (5811110981133521909041 : Int) * (127091595025225918621110552859544835392792243477930642978795730393778132868158280809975833783001291149391375516669395585087052848450997462561 : Int) = (38508359562719969404005390284786692979072763648977142345902746583093028879296627709967218466777850114888354101156686131189411358241 : Int) * 566801109695370497001670207074483394191287698687521348395676694942843362634953230371567574446601492196800700547646449 * 224226087160506443101489 := rfl
  have hBridge15 : (q11EdgeS001G007082E0LogP5 * (q11EdgeS001G007082E0LogY ^ 2)) = N3.frac (38508359562719969404005390284786692979072763648977142345902746583093028879296627709967218466777850114888354101156686131189411358241) (127091595025225918621110552859544835392792243477930642978795730393778132868158280809975833783001291149391375516669395585087052848450997462561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127091595025225918621110552859544835392792243477930642978795730393778132868158280809975833783001291149391375516669395585087052848450997462561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127091595025225918621110552859544835392792243477930642978795730393778132868158280809975833783001291149391375516669395585087052848450997462561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38508359562719969404005390284786692979072763648977142345902746583093028879296627709967218466777850114888354101156686131189411358241 : Int) * 127091595025225918621110552859544835392792243477930642978795730393778132868158280809975833783001291149391375516669395585087052848450997462561 = (38508359562719969404005390284786692979072763648977142345902746583093028879296627709967218466777850114888354101156686131189411358241 : Int) * 127091595025225918621110552859544835392792243477930642978795730393778132868158280809975833783001291149391375516669395585087052848450997462561 := rfl
  have hBridge19 : (q11EdgeS001G007082E0LogP5 * (q11EdgeS001G007082E0LogY ^ 2)) = q11EdgeS001G007082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082E0LogY ^ 2) 5 q11EdgeS001G007082E0LogP5 q11EdgeS001G007082E0LogP6 q11EdgeS001G007082E0LogP5_exact hBridge19
def q11EdgeS001G007082E0LogPositive : QI := ⟨((1929252827021 : Rat) / 1099511627776), ((1929252827243 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G007082E0LogPositive_exact : logPos q11EdgeS001G007082E0LogArgument q11EdgeS001G007082E0LogK = q11EdgeS001G007082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G007082E0LogArgument q11EdgeS001G007082E0LogK q11EdgeS001G007082E0LogDown q11EdgeS001G007082E0LogUp q11EdgeS001G007082E0LogY q11EdgeS001G007082E0LogH0 q11EdgeS001G007082E0LogP6 q11EdgeS001G007082E0LogPositive
    q11EdgeS001G007082E0LogDown_exact q11EdgeS001G007082E0LogUp_exact q11EdgeS001G007082E0LogY_exact q11EdgeS001G007082E0LogH0_exact q11EdgeS001G007082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082E0LogDown = N3.frac (198647263623) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G007082E0LogUp = N3.frac (794589054493) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G007082E0LogY = N3.frac (-76230643321) (473525170567) := rfl
  have hBridge7 : q11EdgeS001G007082E0LogH0 = N3.frac (283028699247169015295233710037131403585520988105113516954184139485891795000107241147136438462372328476106040328624960756) (280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255) := rfl
  have hBridge8 : q11EdgeS001G007082E0LogP6 = N3.frac (38508359562719969404005390284786692979072763648977142345902746583093028879296627709967218466777850114888354101156686131189411358241) (127091595025225918621110552859544835392792243477930642978795730393778132868158280809975833783001291149391375516669395585087052848450997462561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (198647263623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198647263622 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G007082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (473525170567 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473525170566 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-76230643321 : Int) * 1 < (0 : Int) * 473525170567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76230643320 rfl
  have hBridge16 : q11EdgeS001G007082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G007082E0LogY) = N3.frac (76230643321) (473525170567) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-76230643321) (473525170567))
  have hInt18 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (132855323112302270041472846209969344857380109250456837024090736195207381155801631169043269336111753901853551772972040661202748958585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-76230643321 : Int) * (283028699247169015295233710037131403585520988105113516954184139485891795000107241147136438462372328476106040328624960756 : Int) * (132855323112302270041472846209969344857380109250456837024090736195207381155801631169043269336111753901853551772972040661202748958585 : Int) = (-21575459821917522423973754461176101692735950964200392167150297435704329736253626256636692720947370651562291031265051009768258510676 : Int) * 473525170567 * 280566549299208396015826752501869280124687410850323067455859963996707464504301849033925949351067738637416346771084992255 := rfl
  have hBridge22 : (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogH0) = N3.frac (-21575459821917522423973754461176101692735950964200392167150297435704329736253626256636692720947370651562291031265051009768258510676) (132855323112302270041472846209969344857380109250456837024090736195207381155801631169043269336111753901853551772972040661202748958585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (132855323112302270041472846209969344857380109250456837024090736195207381155801631169043269336111753901853551772972040661202748958585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132855323112302270041472846209969344857380109250456837024090736195207381155801631169043269336111753901853551772972040661202748958585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21575459821917522423973754461176101692735950964200392167150297435704329736253626256636692720947370651562291031265051009768258510676 : Int) * (132855323112302270041472846209969344857380109250456837024090736195207381155801631169043269336111753901853551772972040661202748958585 : Int) = (-43150919643835044847947508922352203385471901928400784334300594871408659472507252513273385441894741303124582062530102019536517021352 : Int) * 1 * 132855323112302270041472846209969344857380109250456837024090736195207381155801631169043269336111753901853551772972040661202748958585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogH0)) = N3.frac (-43150919643835044847947508922352203385471901928400784334300594871408659472507252513273385441894741303124582062530102019536517021352) (132855323112302270041472846209969344857380109250456837024090736195207381155801631169043269336111753901853551772972040661202748958585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (127091595025225918621110552859544835392792243477930642978795730393778132868158280809975833783001291149391375516669395585087052848450997462561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60181069211952191782770635989779637773355885535281701016730229198965136441949438843697289607243727256696778569769623296177143461606101775200481721642087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76230643321 : Int) * (38508359562719969404005390284786692979072763648977142345902746583093028879296627709967218466777850114888354101156686131189411358241 : Int) * (60181069211952191782770635989779637773355885535281701016730229198965136441949438843697289607243727256696778569769623296177143461606101775200481721642087 : Int) = (2935517022702525516240767855560973005054830763030910984652357480530016173459213588316636067543426780251252993222022894001047430742015824958361 : Int) * 473525170567 * 127091595025225918621110552859544835392792243477930642978795730393778132868158280809975833783001291149391375516669395585087052848450997462561 := rfl
  have hBridge32 : ((-q11EdgeS001G007082E0LogY) * q11EdgeS001G007082E0LogP6) = N3.frac (2935517022702525516240767855560973005054830763030910984652357480530016173459213588316636067543426780251252993222022894001047430742015824958361) (60181069211952191782770635989779637773355885535281701016730229198965136441949438843697289607243727256696778569769623296177143461606101775200481721642087) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (473525170567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-76230643321 : Int) * (-76230643321 : Int) * (224226087160506443101489 : Int) = (5811110981133521909041 : Int) * 473525170567 * 473525170567 := rfl
  have hBridge37 : (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) = N3.frac (5811110981133521909041) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G007082E0LogY ^ 2) = (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogY) := pow_two q11EdgeS001G007082E0LogY
  have hBridge39 : (q11EdgeS001G007082E0LogY ^ 2) = N3.frac (5811110981133521909041) (224226087160506443101489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 224226087160506443101489 - (5811110981133521909041 : Int) * 1) * (224226087160506443101489 : Int) = (218414976179372921192448 : Int) * 1 * 224226087160506443101489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G007082E0LogY ^ 2)) = N3.frac (218414976179372921192448) (224226087160506443101489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (60181069211952191782770635989779637773355885535281701016730229198965136441949438843697289607243727256696778569769623296177143461606101775200481721642087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (224226087160506443101489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (58621398450255339431260648776137915655692418181326640667311798534065801135665158970745863400072793885291686955582019030978300325775756573855042643165184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (218414976179372921192448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2935517022702525516240767855560973005054830763030910984652357480530016173459213588316636067543426780251252993222022894001047430742015824958361 : Int) * 224226087160506443101489 * (58621398450255339431260648776137915655692418181326640667311798534065801135665158970745863400072793885291686955582019030978300325775756573855042643165184 : Int) = (2935517022702525516240767855560973005054830763030910984652357480530016173459213588316636067543426780251252993222022894001047430742015824958361 : Int) * 60181069211952191782770635989779637773355885535281701016730229198965136441949438843697289607243727256696778569769623296177143461606101775200481721642087 * (218414976179372921192448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G007082E0LogY) * q11EdgeS001G007082E0LogP6) / ((1 : Rat) - (q11EdgeS001G007082E0LogY ^ 2))) = N3.frac (2935517022702525516240767855560973005054830763030910984652357480530016173459213588316636067543426780251252993222022894001047430742015824958361) (58621398450255339431260648776137915655692418181326640667311798534065801135665158970745863400072793885291686955582019030978300325775756573855042643165184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (58621398450255339431260648776137915655692418181326640667311798534065801135665158970745863400072793885291686955582019030978300325775756573855042643165184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (29310699225127669715630324388068957827846209090663320333655899267032900567832579485372931700036396942645843477791009515489150162887878286927521321582592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2935517022702525516240767855560973005054830763030910984652357480530016173459213588316636067543426780251252993222022894001047430742015824958361 : Int) * (29310699225127669715630324388068957827846209090663320333655899267032900567832579485372931700036396942645843477791009515489150162887878286927521321582592 : Int) = (2935517022702525516240767855560973005054830763030910984652357480530016173459213588316636067543426780251252993222022894001047430742015824958361 : Int) * 1 * 58621398450255339431260648776137915655692418181326640667311798534065801135665158970745863400072793885291686955582019030978300325775756573855042643165184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G007082E0LogY) * q11EdgeS001G007082E0LogP6) / ((1 : Rat) - (q11EdgeS001G007082E0LogY ^ 2)))) = N3.frac (2935517022702525516240767855560973005054830763030910984652357480530016173459213588316636067543426780251252993222022894001047430742015824958361) (29310699225127669715630324388068957827846209090663320333655899267032900567832579485372931700036396942645843477791009515489150162887878286927521321582592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G007082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G007082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G007082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G007082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((794589054493 : Int) * 274877906944 - (198647263623 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G007082E0LogUp - q11EdgeS001G007082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794589054492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (198647263623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (794589054492 : Int) = (1 : Int) * 1099511627776 * (198647263623 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G007082E0LogUp - q11EdgeS001G007082E0LogDown) / q11EdgeS001G007082E0LogDown) = N3.frac (1) (794589054492) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (132855323112302270041472846209969344857380109250456837024090736195207381155801631169043269336111753901853551772972040661202748958585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (29310699225127669715630324388068957827846209090663320333655899267032900567832579485372931700036396942645843477791009515489150162887878286927521321582592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-43150919643835044847947508922352203385471901928400784334300594871408659472507252513273385441894741303124582062530102019536517021352 : Int) * 29310699225127669715630324388068957827846209090663320333655899267032900567832579485372931700036396942645843477791009515489150162887878286927521321582592 - (2935517022702525516240767855560973005054830763030910984652357480530016173459213588316636067543426780251252993222022894001047430742015824958361 : Int) * 132855323112302270041472846209969344857380109250456837024090736195207381155801631169043269336111753901853551772972040661202748958585) * (4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680 : Int) = (-1570801181505404704925693148628802463994001098749552388934686734580281948049038624221327731719862195510354805374807513488061863307547120288081150604321181 : Int) * 132855323112302270041472846209969344857380109250456837024090736195207381155801631169043269336111753901853551772972040661202748958585 * 29310699225127669715630324388068957827846209090663320333655899267032900567832579485372931700036396942645843477791009515489150162887878286927521321582592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082E0LogY) * q11EdgeS001G007082E0LogP6) / ((1 : Rat) - (q11EdgeS001G007082E0LogY ^ 2))))) = N3.frac (-1570801181505404704925693148628802463994001098749552388934686734580281948049038624221327731719862195510354805374807513488061863307547120288081150604321181) (4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G007082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (461222207274061727817440369036805919799292039867348466401407564073603495949971734532025692988014745286613862403442055707522370994234077200225927168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1570801181505404704925693148628802463994001098749552388934686734580281948049038624221327731719862195510354805374807513488061863307547120288081150604321181 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680) * (461222207274061727817440369036805919799292039867348466401407564073603495949971734532025692988014745286613862403442055707522370994234077200225927168000000000000000000000 : Int) = (809281343452722089807981356179294632198434738666597016474537913340368445954542075536708404256413967156528372201854542342216211830635372301444635993361478634425132045043 : Int) * 4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082E0LogY) * q11EdgeS001G007082E0LogP6) / ((1 : Rat) - (q11EdgeS001G007082E0LogY ^ 2))))) + ((q11EdgeS001G007082E0LogK : Rat) * L2.lo)) = N3.frac (809281343452722089807981356179294632198434738666597016474537913340368445954542075536708404256413967156528372201854542342216211830635372301444635993361478634425132045043) (461222207274061727817440369036805919799292039867348466401407564073603495949971734532025692988014745286613862403442055707522370994234077200225927168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (132855323112302270041472846209969344857380109250456837024090736195207381155801631169043269336111753901853551772972040661202748958585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (29310699225127669715630324388068957827846209090663320333655899267032900567832579485372931700036396942645843477791009515489150162887878286927521321582592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-43150919643835044847947508922352203385471901928400784334300594871408659472507252513273385441894741303124582062530102019536517021352 : Int) * 29310699225127669715630324388068957827846209090663320333655899267032900567832579485372931700036396942645843477791009515489150162887878286927521321582592 + (2935517022702525516240767855560973005054830763030910984652357480530016173459213588316636067543426780251252993222022894001047430742015824958361 : Int) * 132855323112302270041472846209969344857380109250456837024090736195207381155801631169043269336111753901853551772972040661202748958585) * (4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680 : Int) = (-1570801180536684087433859728269349071658880007081458237134486109645003979474133286979787247575372293221023967891894025724794308287201468143215928368062051 : Int) * 132855323112302270041472846209969344857380109250456837024090736195207381155801631169043269336111753901853551772972040661202748958585 * 29310699225127669715630324388068957827846209090663320333655899267032900567832579485372931700036396942645843477791009515489150162887878286927521321582592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082E0LogY) * q11EdgeS001G007082E0LogP6) / ((1 : Rat) - (q11EdgeS001G007082E0LogY ^ 2))))) = N3.frac (-1570801180536684087433859728269349071658880007081458237134486109645003979474133286979787247575372293221023967891894025724794308287201468143215928368062051) (4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794589054492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1570801180536684087433859728269349071658880007081458237134486109645003979474133286979787247575372293221023967891894025724794308287201468143215928368062051 : Int) * 794589054492 + (1 : Int) * 4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680) * (4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680 : Int) = (-1570801180530597588576613315628339082985345544304658308030788838305504548262453509123766184252337678934010425333924304139233159152670822566656774944743011 : Int) * 4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680 * 794589054492 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082E0LogY) * q11EdgeS001G007082E0LogP6) / ((1 : Rat) - (q11EdgeS001G007082E0LogY ^ 2))))) + ((q11EdgeS001G007082E0LogUp - q11EdgeS001G007082E0LogDown) / q11EdgeS001G007082E0LogDown)) = N3.frac (-1570801180530597588576613315628339082985345544304658308030788838305504548262453509123766184252337678934010425333924304139233159152670822566656774944743011) (4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G007082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (461222207274061727817440369036805919799292039867348466401407564073603495949971734532025692988014745286613862403442055707522370994234077200225927168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1570801180530597588576613315628339082985345544304658308030788838305504548262453509123766184252337678934010425333924304139233159152670822566656774944743011 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680) * (461222207274061727817440369036805919799292039867348466401407564073603495949971734532025692988014745286613862403442055707522370994234077200225927168000000000000000000000 : Int) = (809281343545686940840580674599409299854178582223667578363106960293060071869282140656904063250001617781910221608325911688399835781248665704268227701564572139524344982797 : Int) * 4836265372146065503079003524031378041594624499959447855053223379060428593692375615086533730506005495536564173835516570055709776876499917343041018061127680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082E0LogY) * q11EdgeS001G007082E0LogP6) / ((1 : Rat) - (q11EdgeS001G007082E0LogY ^ 2))))) + ((q11EdgeS001G007082E0LogUp - q11EdgeS001G007082E0LogDown) / q11EdgeS001G007082E0LogDown)) + ((q11EdgeS001G007082E0LogK : Rat) * L2.hi)) = N3.frac (809281343545686940840580674599409299854178582223667578363106960293060071869282140656904063250001617781910221608325911688399835781248665704268227701564572139524344982797) (461222207274061727817440369036805919799292039867348466401407564073603495949971734532025692988014745286613862403442055707522370994234077200225927168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (461222207274061727817440369036805919799292039867348466401407564073603495949971734532025692988014745286613862403442055707522370994234077200225927168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1929252827021 : Int) * 461222207274061727817440369036805919799292039867348466401407564073603495949971734532025692988014745286613862403442055707522370994234077200225927168000000000000000000000 ≤ (809281343452722089807981356179294632198434738666597016474537913340368445954542075536708404256413967156528372201854542342216211830635372301444635993361478634425132045043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101366545869372057008941583107836122151386706299892391682196058954346743094309746095103902143283754540185481768360137011463094334144428639829696783022564848968681914368 rfl
  have hInt115 : (809281343452722089807981356179294632198434738666597016474537913340368445954542075536708404256413967156528372201854542342216211830635372301444635993361478634425132045043 : Int) * 1099511627776 < ((1929252827021 : Int)+1) * 461222207274061727817440369036805919799292039867348466401407564073603495949971734532025692988014745286613862403442055707522370994234077200225927168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359855661404689670808498785928969797647905333567456074719211505119256752855661988436921790844730990746428380635081918696059276660089648560396230384977435151031318085631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082E0LogY) * q11EdgeS001G007082E0LogP6) / ((1 : Rat) - (q11EdgeS001G007082E0LogY ^ 2))))) + ((q11EdgeS001G007082E0LogK : Rat) * L2.lo))) = N3.frac (1929252827021) 1099511627776 := root129_rdn_cert (1929252827021 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (461222207274061727817440369036805919799292039867348466401407564073603495949971734532025692988014745286613862403442055707522370994234077200225927168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1929252827243 : Int)-1) * 461222207274061727817440369036805919799292039867348466401407564073603495949971734532025692988014745286613862403442055707522370994234077200225927168000000000000000000000 < (809281343545686940840580674599409299854178582223667578363106960293060071869282140656904063250001617781910221608325911688399835781248665704268227701564572139524344982797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387193423108361245843038880713899272033189351807382859294066472767888130381126526165997437037206668673156668769731048982501167451262761051099544445391538415308187369471 rfl
  have hInt119 : (809281343545686940840580674599409299854178582223667578363106960293060071869282140656904063250001617781910221608325911688399835781248665704268227701564572139524344982797 : Int) * 1099511627776 ≤ (1929252827243 : Int) * 461222207274061727817440369036805919799292039867348466401407564073603495949971734532025692988014745286613862403442055707522370994234077200225927168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74028784165700481974401488322906647766102688059965607107341091305715365568845208366028255950808076613457193633711006725021203542971316149126382722608461584691812630528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082E0LogY) * q11EdgeS001G007082E0LogP6) / ((1 : Rat) - (q11EdgeS001G007082E0LogY ^ 2))))) + ((q11EdgeS001G007082E0LogUp - q11EdgeS001G007082E0LogDown) / q11EdgeS001G007082E0LogDown)) + ((q11EdgeS001G007082E0LogK : Rat) * L2.hi))) = N3.frac (1929252827243) 1099511627776 := root129_rup_cert (1929252827243 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G007082E0LogPositive.lo = N3.frac (1929252827021) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G007082E0LogPositive.hi = N3.frac (1929252827243) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1929252827021 : Int) * 1099511627776 = (1929252827021 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082E0LogY) * q11EdgeS001G007082E0LogP6) / ((1 : Rat) - (q11EdgeS001G007082E0LogY ^ 2))))) + ((q11EdgeS001G007082E0LogK : Rat) * L2.lo))) = q11EdgeS001G007082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1929252827243 : Int) * 1099511627776 = (1929252827243 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G007082E0LogY * q11EdgeS001G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082E0LogY) * q11EdgeS001G007082E0LogP6) / ((1 : Rat) - (q11EdgeS001G007082E0LogY ^ 2))))) + ((q11EdgeS001G007082E0LogUp - q11EdgeS001G007082E0LogDown) / q11EdgeS001G007082E0LogDown)) + ((q11EdgeS001G007082E0LogK : Rat) * L2.hi))) = q11EdgeS001G007082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G007082E0LogValue : QI := ⟨((1929252827021 : Rat) / 1099511627776), ((1929252827243 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G007082E0LogValue_exact : logI q11EdgeS001G007082E0LogArgument = q11EdgeS001G007082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G007082E0LogArgument q11EdgeS001G007082E0LogK q11EdgeS001G007082E0LogPositive q11EdgeS001G007082E0LogValue q11EdgeS001G007082E0LogK_exact q11EdgeS001G007082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082E0LogArgument = N3.frac (144919182444778420381708108810191057118832081) (25066467579220602928519400240028702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25066467579220602928519400240028702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25066467579220602928519400240028702024999999 rfl
  have hInt7 : (0 : Int) * 25066467579220602928519400240028702025000000 < (144919182444778420381708108810191057118832081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144919182444778420381708108810191057118832080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G007082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082E0LogPositive.lo = N3.frac (1929252827021) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G007082E0LogPositive.hi = N3.frac (1929252827243) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G007082E0LogValue.lo = N3.frac (1929252827021) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G007082E0LogValue.hi = N3.frac (1929252827243) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1929252827021 : Int) * 1099511627776 = (1929252827021 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G007082E0LogPositive.lo = q11EdgeS001G007082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1929252827243 : Int) * 1099511627776 = (1929252827243 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G007082E0LogPositive.hi = q11EdgeS001G007082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G007082E0AtanMagnitude : Rat := ((255978772758593549447 : Rat) / 8879394850000000000)
def q11EdgeS001G007082E0AtanReduced : Rat := ((8879394850000000000 : Rat) / 255978772758593549447)
def q11EdgeS001G007082E0AtanRatio : Rat := ((8879394850000000000 : Rat) / 255978772758593549447)
def q11EdgeS001G007082E0AtanDown : Rat := ((38139873005 : Rat) / 1099511627776)
def q11EdgeS001G007082E0AtanUp : Rat := ((19069936503 : Rat) / 549755813888)
def q11EdgeS001G007082E0AtanIndex : Nat := 0
theorem q11EdgeS001G007082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G007082E0AtanArgument = q11EdgeS001G007082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G007082E0AtanArgument = N3.frac (255978772758593549447) (8879394850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8879394850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8879394849999999999 rfl
  have hInt5 : (0 : Int) * 8879394850000000000 ≤ (255978772758593549447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255978772758593549447 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G007082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G007082E0AtanMagnitude = N3.frac (255978772758593549447) (8879394850000000000) := rfl
  have hInt8 : (8879394850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8879394850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (255978772758593549447 : Int) * 8879394850000000000 = (255978772758593549447 : Int) * 8879394850000000000 := rfl
  have hBridge11 : q11EdgeS001G007082E0AtanArgument = q11EdgeS001G007082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G007082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G007082E0AtanMagnitude = q11EdgeS001G007082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G007082E0AtanMagnitude = N3.frac (255978772758593549447) (8879394850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8879394850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8879394849999999999 rfl
  have hInt5 : (1 : Int) * 8879394850000000000 < (255978772758593549447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247099377908593549446 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G007082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8879394850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (255978772758593549447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (255978772758593549447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8879394850000000000 * (255978772758593549447 : Int) = (8879394850000000000 : Int) * 1 * (255978772758593549447 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G007082E0AtanMagnitude) = N3.frac (8879394850000000000) (255978772758593549447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G007082E0AtanReduced = N3.frac (8879394850000000000) (255978772758593549447) := rfl
  have hInt14 : (255978772758593549447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (255978772758593549447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8879394850000000000 : Int) * 255978772758593549447 = (8879394850000000000 : Int) * 255978772758593549447 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G007082E0AtanMagnitude) = q11EdgeS001G007082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G007082E0AtanIndex_exact : atIdx q11EdgeS001G007082E0AtanReduced = q11EdgeS001G007082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G007082E0AtanReduced = N3.frac (8879394850000000000) (255978772758593549447) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (255978772758593549447 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255978772758593549446 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8879394850000000000 : Int) * 8 < (1 : Int) * 255978772758593549447 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184943613958593549446 rfl
  have hBridge13 : q11EdgeS001G007082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G007082E0AtanIndex]
theorem q11EdgeS001G007082E0AtanRatio_exact : (q11EdgeS001G007082E0AtanReduced - (q11EdgeS001G007082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G007082E0AtanReduced * ((q11EdgeS001G007082E0AtanIndex : Rat) / 4)) = q11EdgeS001G007082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G007082E0AtanReduced = N3.frac (8879394850000000000) (255978772758593549447) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G007082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G007082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G007082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G007082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (255978772758593549447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (255978772758593549447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8879394850000000000 : Int) * 1 - (0 : Int) * 255978772758593549447) * (255978772758593549447 : Int) = (8879394850000000000 : Int) * 255978772758593549447 * 1 := rfl
  have hBridge16 : (q11EdgeS001G007082E0AtanReduced - ((q11EdgeS001G007082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (8879394850000000000) (255978772758593549447) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (255978772758593549447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8879394850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 255978772758593549447 * 1 := rfl
  have hBridge22 : (q11EdgeS001G007082E0AtanReduced * ((q11EdgeS001G007082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G007082E0AtanReduced * ((q11EdgeS001G007082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (255978772758593549447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (255978772758593549447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8879394850000000000 : Int) * 1 * (255978772758593549447 : Int) = (8879394850000000000 : Int) * 255978772758593549447 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082E0AtanReduced - ((q11EdgeS001G007082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082E0AtanReduced * ((q11EdgeS001G007082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8879394850000000000) (255978772758593549447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G007082E0AtanRatio = N3.frac (8879394850000000000) (255978772758593549447) := rfl
  have hInt35 : (255978772758593549447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (255978772758593549447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8879394850000000000 : Int) * 255978772758593549447 = (8879394850000000000 : Int) * 255978772758593549447 := rfl
  have hBridge38 : ((q11EdgeS001G007082E0AtanReduced - ((q11EdgeS001G007082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082E0AtanReduced * ((q11EdgeS001G007082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G007082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G007082E0AtanDown_exact : rdn q11EdgeS001G007082E0AtanRatio = q11EdgeS001G007082E0AtanDown := by
  have hBridge1 : q11EdgeS001G007082E0AtanRatio = N3.frac (8879394850000000000) (255978772758593549447) := rfl
  have hInt2 : 0 < (255978772758593549447 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38139873005 : Int) * 255978772758593549447 ≤ (8879394850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200819855279232021765 rfl
  have hInt4 : (8879394850000000000 : Int) * 1099511627776 < ((38139873005 : Int)+1) * 255978772758593549447 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55158917479361527681 rfl
  have hBridge5 : (rdn q11EdgeS001G007082E0AtanRatio) = N3.frac (38139873005) 1099511627776 := root129_rdn_cert (38139873005 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082E0AtanDown = N3.frac (38139873005) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38139873005 : Int) * 1099511627776 = (38139873005 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G007082E0AtanRatio) = q11EdgeS001G007082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G007082E0AtanUp_exact : rup q11EdgeS001G007082E0AtanRatio = q11EdgeS001G007082E0AtanUp := by
  have hBridge1 : q11EdgeS001G007082E0AtanRatio = N3.frac (8879394850000000000) (255978772758593549447) := rfl
  have hInt2 : 0 < (255978772758593549447 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38139873006 : Int)-1) * 255978772758593549447 < (8879394850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200819855279232021764 rfl
  have hInt4 : (8879394850000000000 : Int) * 1099511627776 ≤ (38139873006 : Int) * 255978772758593549447 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55158917479361527682 rfl
  have hBridge5 : (rup q11EdgeS001G007082E0AtanRatio) = N3.frac (38139873006) 1099511627776 := root129_rup_cert (38139873006 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082E0AtanUp = N3.frac (19069936503) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38139873006 : Int) * 549755813888 = (19069936503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G007082E0AtanRatio) = q11EdgeS001G007082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G007082E0AtanH0 : Rat := ((1788781940062362454518031667021174576731448057613518287885671637253363760262269370532601402489043465871272629657940650814793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G007082E0AtanH1 : Rat := ((493057089225087121037063709764702330870879843073535365966041824567851859078141615161789662315746591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G007082E0AtanH2 : Rat := ((1223373643039776728563128636868016601218043097585500815010209920155826004893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G007082E0AtanH3 : Rat := ((144553385988624662553738755022742276843847004945199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G007082E0AtanH4 : Rat := ((13285092166545383172197711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G007082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082E0AtanP1 : Rat := ((1454649912837527730025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G007082E0AtanP2 : Rat := ((2116006368918227022258304714160829286500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G007082E0AtanP3 : Rat := ((3078048480110552484002590386522848571911032769289408831993765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G007082E0AtanP4 : Rat := ((4477482953302499877579641896502822313764078206905415111508102062288800118858125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G007082E0AtanP5 : Rat := ((6513170187752997690406312657366461455198947510888826618294795450417134586107321559485817828436972666015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G007082E0AtanP6 : Rat := ((9474382445910882210701017162317676067411098996346483425649624719763522358832731898329130596132773398197526907626038867431640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G007082E0AtanH6_exact : hsum (-q11EdgeS001G007082E0AtanDown ^ 2) 6 0 = q11EdgeS001G007082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G007082E0AtanDown = N3.frac (38139873005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38139873005 : Int) * (38139873005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1454649912837527730025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082E0AtanDown ^ 2) = (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) := pow_two q11EdgeS001G007082E0AtanDown
  have hBridge8 : (q11EdgeS001G007082E0AtanDown ^ 2) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082E0AtanDown ^ 2)) = N3.frac (-1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G007082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G007082E0AtanH5_exact : hsum (-q11EdgeS001G007082E0AtanDown ^ 2) 5 1 = q11EdgeS001G007082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G007082E0AtanDown = N3.frac (38139873005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38139873005 : Int) * (38139873005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1454649912837527730025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082E0AtanDown ^ 2) = (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) := pow_two q11EdgeS001G007082E0AtanDown
  have hBridge8 : (q11EdgeS001G007082E0AtanDown ^ 2) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082E0AtanDown ^ 2)) = N3.frac (-1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1454649912837527730025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH6)) = q11EdgeS001G007082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082E0AtanDown ^ 2) 5 0 q11EdgeS001G007082E0AtanH6 q11EdgeS001G007082E0AtanH5 q11EdgeS001G007082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e6857dfb6bd7ae58 : q11EdgeS001G007082E0AtanH4 = N3.frac (13285092166545383172197711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082E0AtanH4_exact : hsum (-q11EdgeS001G007082E0AtanDown ^ 2) 4 2 = q11EdgeS001G007082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G007082E0AtanDown = N3.frac (38139873005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38139873005 : Int) * (38139873005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1454649912837527730025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082E0AtanDown ^ 2) = (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) := pow_two q11EdgeS001G007082E0AtanDown
  have hBridge8 : (q11EdgeS001G007082E0AtanDown ^ 2) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082E0AtanDown ^ 2)) = N3.frac (-1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082E0AtanH4 = N3.frac (13285092166545383172197711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6857dfb6bd7ae58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1454649912837527730025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1454649912837527730025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH5) = N3.frac (-1454649912837527730025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1454649912837527730025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285092166545383172197711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH5)) = N3.frac (13285092166545383172197711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285092166545383172197711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285092166545383172197711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH5)) = q11EdgeS001G007082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082E0AtanDown ^ 2) 4 1 q11EdgeS001G007082E0AtanH5 q11EdgeS001G007082E0AtanH4 q11EdgeS001G007082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c1d7634d9c8653b2 : q11EdgeS001G007082E0AtanH3 = N3.frac (144553385988624662553738755022742276843847004945199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082E0AtanH3_exact : hsum (-q11EdgeS001G007082E0AtanDown ^ 2) 3 3 = q11EdgeS001G007082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G007082E0AtanDown = N3.frac (38139873005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38139873005 : Int) * (38139873005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1454649912837527730025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082E0AtanDown ^ 2) = (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) := pow_two q11EdgeS001G007082E0AtanDown
  have hBridge8 : (q11EdgeS001G007082E0AtanDown ^ 2) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082E0AtanDown ^ 2)) = N3.frac (-1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082E0AtanH3 = N3.frac (144553385988624662553738755022742276843847004945199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c1d7634d9c8653b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082E0AtanH4 = N3.frac (13285092166545383172197711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6857dfb6bd7ae58
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1454649912837527730025 : Int) * (13285092166545383172197711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-19325158162103764060863345167106014584330972775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH4) = N3.frac (-19325158162103764060863345167106014584330972775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-19325158162103764060863345167106014584330972775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144553385988624662553738755022742276843847004945199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH4)) = N3.frac (144553385988624662553738755022742276843847004945199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144553385988624662553738755022742276843847004945199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144553385988624662553738755022742276843847004945199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH4)) = q11EdgeS001G007082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082E0AtanDown ^ 2) 3 2 q11EdgeS001G007082E0AtanH4 q11EdgeS001G007082E0AtanH3 q11EdgeS001G007082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ed4762a76e178d7f : q11EdgeS001G007082E0AtanH2 = N3.frac (1223373643039776728563128636868016601218043097585500815010209920155826004893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082E0AtanH2_exact : hsum (-q11EdgeS001G007082E0AtanDown ^ 2) 2 4 = q11EdgeS001G007082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G007082E0AtanDown = N3.frac (38139873005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38139873005 : Int) * (38139873005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1454649912837527730025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082E0AtanDown ^ 2) = (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) := pow_two q11EdgeS001G007082E0AtanDown
  have hBridge8 : (q11EdgeS001G007082E0AtanDown ^ 2) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082E0AtanDown ^ 2)) = N3.frac (-1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082E0AtanH2 = N3.frac (1223373643039776728563128636868016601218043097585500815010209920155826004893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed4762a76e178d7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082E0AtanH3 = N3.frac (144553385988624662553738755022742276843847004945199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c1d7634d9c8653b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1454649912837527730025 : Int) * (144553385988624662553738755022742276843847004945199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-210274570328722367619306229365186050080648589860624593612635467991899975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH3) = N3.frac (-210274570328722367619306229365186050080648589860624593612635467991899975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-210274570328722367619306229365186050080648589860624593612635467991899975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223373643039776728563128636868016601218043097585500815010209920155826004893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH3)) = N3.frac (1223373643039776728563128636868016601218043097585500815010209920155826004893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223373643039776728563128636868016601218043097585500815010209920155826004893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223373643039776728563128636868016601218043097585500815010209920155826004893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH3)) = q11EdgeS001G007082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082E0AtanDown ^ 2) 2 3 q11EdgeS001G007082E0AtanH3 q11EdgeS001G007082E0AtanH2 q11EdgeS001G007082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a87c0aa4d4d12e49 : q11EdgeS001G007082E0AtanH1 = N3.frac (493057089225087121037063709764702330870879843073535365966041824567851859078141615161789662315746591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082E0AtanH1_exact : hsum (-q11EdgeS001G007082E0AtanDown ^ 2) 1 5 = q11EdgeS001G007082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G007082E0AtanDown = N3.frac (38139873005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38139873005 : Int) * (38139873005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1454649912837527730025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082E0AtanDown ^ 2) = (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) := pow_two q11EdgeS001G007082E0AtanDown
  have hBridge8 : (q11EdgeS001G007082E0AtanDown ^ 2) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082E0AtanDown ^ 2)) = N3.frac (-1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082E0AtanH1 = N3.frac (493057089225087121037063709764702330870879843073535365966041824567851859078141615161789662315746591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a87c0aa4d4d12e49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082E0AtanH2 = N3.frac (1223373643039776728563128636868016601218043097585500815010209920155826004893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed4762a76e178d7f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1454649912837527730025 : Int) * (1223373643039776728563128636868016601218043097585500815010209920155826004893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-355916072643107996186304360464207602344901590851423891724786839080897577186351893514579766602465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH2) = N3.frac (-355916072643107996186304360464207602344901590851423891724786839080897577186351893514579766602465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-355916072643107996186304360464207602344901590851423891724786839080897577186351893514579766602465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493057089225087121037063709764702330870879843073535365966041824567851859078141615161789662315746591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH2)) = N3.frac (493057089225087121037063709764702330870879843073535365966041824567851859078141615161789662315746591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493057089225087121037063709764702330870879843073535365966041824567851859078141615161789662315746591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493057089225087121037063709764702330870879843073535365966041824567851859078141615161789662315746591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH2)) = q11EdgeS001G007082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082E0AtanDown ^ 2) 1 4 q11EdgeS001G007082E0AtanH2 q11EdgeS001G007082E0AtanH1 q11EdgeS001G007082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_65c1fe7069e45919 : q11EdgeS001G007082E0AtanH0 = N3.frac (1788781940062362454518031667021174576731448057613518287885671637253363760262269370532601402489043465871272629657940650814793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082E0AtanH0_exact : hsum (-q11EdgeS001G007082E0AtanDown ^ 2) 0 6 = q11EdgeS001G007082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G007082E0AtanDown = N3.frac (38139873005) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38139873005 : Int) * (38139873005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1454649912837527730025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082E0AtanDown ^ 2) = (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) := pow_two q11EdgeS001G007082E0AtanDown
  have hBridge8 : (q11EdgeS001G007082E0AtanDown ^ 2) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082E0AtanDown ^ 2)) = N3.frac (-1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082E0AtanH0 = N3.frac (1788781940062362454518031667021174576731448057613518287885671637253363760262269370532601402489043465871272629657940650814793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65c1fe7069e45919
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082E0AtanH1 = N3.frac (493057089225087121037063709764702330870879843073535365966041824567851859078141615161789662315746591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a87c0aa4d4d12e49
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1454649912837527730025 : Int) * (493057089225087121037063709764702330870879843073535365966041824567851859078141615161789662315746591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-717225451865198113520319176912652179038056817133606505975296829305041795401577345742827334092051313808268519173362094775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH1) = N3.frac (-717225451865198113520319176912652179038056817133606505975296829305041795401577345742827334092051313808268519173362094775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-717225451865198113520319176912652179038056817133606505975296829305041795401577345742827334092051313808268519173362094775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788781940062362454518031667021174576731448057613518287885671637253363760262269370532601402489043465871272629657940650814793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH1)) = N3.frac (1788781940062362454518031667021174576731448057613518287885671637253363760262269370532601402489043465871272629657940650814793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788781940062362454518031667021174576731448057613518287885671637253363760262269370532601402489043465871272629657940650814793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788781940062362454518031667021174576731448057613518287885671637253363760262269370532601402489043465871272629657940650814793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082E0AtanDown ^ 2)) * q11EdgeS001G007082E0AtanH1)) = q11EdgeS001G007082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082E0AtanDown ^ 2) 0 5 q11EdgeS001G007082E0AtanH1 q11EdgeS001G007082E0AtanH0 q11EdgeS001G007082E0AtanH1_exact hBridge33
theorem q11EdgeS001G007082E0AtanP0_exact : (q11EdgeS001G007082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G007082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G007082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1af42bcecf5b4fce : q11EdgeS001G007082E0AtanP1 = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082E0AtanP1_exact : (q11EdgeS001G007082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G007082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G007082E0AtanP1 = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1af42bcecf5b4fce
  have hBridge2 : q11EdgeS001G007082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082E0AtanDown = N3.frac (38139873005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38139873005 : Int) * (38139873005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1454649912837527730025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082E0AtanDown ^ 2) = (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) := pow_two q11EdgeS001G007082E0AtanDown
  have hBridge10 : (q11EdgeS001G007082E0AtanDown ^ 2) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1454649912837527730025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1454649912837527730025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082E0AtanP0 * (q11EdgeS001G007082E0AtanDown ^ 2)) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1454649912837527730025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1454649912837527730025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082E0AtanP0 * (q11EdgeS001G007082E0AtanDown ^ 2)) = q11EdgeS001G007082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082E0AtanDown ^ 2) 0 q11EdgeS001G007082E0AtanP0 q11EdgeS001G007082E0AtanP1 q11EdgeS001G007082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c8b8d89cf5d91705 : q11EdgeS001G007082E0AtanP2 = N3.frac (2116006368918227022258304714160829286500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082E0AtanP2_exact : (q11EdgeS001G007082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G007082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G007082E0AtanP2 = N3.frac (2116006368918227022258304714160829286500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8b8d89cf5d91705
  have hBridge2 : q11EdgeS001G007082E0AtanP1 = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1af42bcecf5b4fce
  have hBridge3 : q11EdgeS001G007082E0AtanDown = N3.frac (38139873005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38139873005 : Int) * (38139873005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1454649912837527730025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082E0AtanDown ^ 2) = (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) := pow_two q11EdgeS001G007082E0AtanDown
  have hBridge10 : (q11EdgeS001G007082E0AtanDown ^ 2) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1454649912837527730025 : Int) * (1454649912837527730025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2116006368918227022258304714160829286500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082E0AtanP1 * (q11EdgeS001G007082E0AtanDown ^ 2)) = N3.frac (2116006368918227022258304714160829286500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2116006368918227022258304714160829286500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2116006368918227022258304714160829286500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082E0AtanP1 * (q11EdgeS001G007082E0AtanDown ^ 2)) = q11EdgeS001G007082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082E0AtanDown ^ 2) 1 q11EdgeS001G007082E0AtanP1 q11EdgeS001G007082E0AtanP2 q11EdgeS001G007082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d2ed72b3fa74fee6 : q11EdgeS001G007082E0AtanP3 = N3.frac (3078048480110552484002590386522848571911032769289408831993765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082E0AtanP3_exact : (q11EdgeS001G007082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G007082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G007082E0AtanP3 = N3.frac (3078048480110552484002590386522848571911032769289408831993765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2ed72b3fa74fee6
  have hBridge2 : q11EdgeS001G007082E0AtanP2 = N3.frac (2116006368918227022258304714160829286500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8b8d89cf5d91705
  have hBridge3 : q11EdgeS001G007082E0AtanDown = N3.frac (38139873005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38139873005 : Int) * (38139873005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1454649912837527730025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082E0AtanDown ^ 2) = (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) := pow_two q11EdgeS001G007082E0AtanDown
  have hBridge10 : (q11EdgeS001G007082E0AtanDown ^ 2) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2116006368918227022258304714160829286500625 : Int) * (1454649912837527730025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3078048480110552484002590386522848571911032769289408831993765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082E0AtanP2 * (q11EdgeS001G007082E0AtanDown ^ 2)) = N3.frac (3078048480110552484002590386522848571911032769289408831993765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3078048480110552484002590386522848571911032769289408831993765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3078048480110552484002590386522848571911032769289408831993765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082E0AtanP2 * (q11EdgeS001G007082E0AtanDown ^ 2)) = q11EdgeS001G007082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082E0AtanDown ^ 2) 2 q11EdgeS001G007082E0AtanP2 q11EdgeS001G007082E0AtanP3 q11EdgeS001G007082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_29dc90ca4135a423 : q11EdgeS001G007082E0AtanP4 = N3.frac (4477482953302499877579641896502822313764078206905415111508102062288800118858125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082E0AtanP4_exact : (q11EdgeS001G007082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G007082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G007082E0AtanP4 = N3.frac (4477482953302499877579641896502822313764078206905415111508102062288800118858125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_29dc90ca4135a423
  have hBridge2 : q11EdgeS001G007082E0AtanP3 = N3.frac (3078048480110552484002590386522848571911032769289408831993765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2ed72b3fa74fee6
  have hBridge3 : q11EdgeS001G007082E0AtanDown = N3.frac (38139873005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38139873005 : Int) * (38139873005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1454649912837527730025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082E0AtanDown ^ 2) = (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) := pow_two q11EdgeS001G007082E0AtanDown
  have hBridge10 : (q11EdgeS001G007082E0AtanDown ^ 2) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3078048480110552484002590386522848571911032769289408831993765625 : Int) * (1454649912837527730025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4477482953302499877579641896502822313764078206905415111508102062288800118858125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082E0AtanP3 * (q11EdgeS001G007082E0AtanDown ^ 2)) = N3.frac (4477482953302499877579641896502822313764078206905415111508102062288800118858125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4477482953302499877579641896502822313764078206905415111508102062288800118858125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4477482953302499877579641896502822313764078206905415111508102062288800118858125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082E0AtanP3 * (q11EdgeS001G007082E0AtanDown ^ 2)) = q11EdgeS001G007082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082E0AtanDown ^ 2) 3 q11EdgeS001G007082E0AtanP3 q11EdgeS001G007082E0AtanP4 q11EdgeS001G007082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e756c6f97e47aaab : q11EdgeS001G007082E0AtanP5 = N3.frac (6513170187752997690406312657366461455198947510888826618294795450417134586107321559485817828436972666015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082E0AtanP5_exact : (q11EdgeS001G007082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G007082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G007082E0AtanP5 = N3.frac (6513170187752997690406312657366461455198947510888826618294795450417134586107321559485817828436972666015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e756c6f97e47aaab
  have hBridge2 : q11EdgeS001G007082E0AtanP4 = N3.frac (4477482953302499877579641896502822313764078206905415111508102062288800118858125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_29dc90ca4135a423
  have hBridge3 : q11EdgeS001G007082E0AtanDown = N3.frac (38139873005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38139873005 : Int) * (38139873005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1454649912837527730025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082E0AtanDown ^ 2) = (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) := pow_two q11EdgeS001G007082E0AtanDown
  have hBridge10 : (q11EdgeS001G007082E0AtanDown ^ 2) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4477482953302499877579641896502822313764078206905415111508102062288800118858125390625 : Int) * (1454649912837527730025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6513170187752997690406312657366461455198947510888826618294795450417134586107321559485817828436972666015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082E0AtanP4 * (q11EdgeS001G007082E0AtanDown ^ 2)) = N3.frac (6513170187752997690406312657366461455198947510888826618294795450417134586107321559485817828436972666015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6513170187752997690406312657366461455198947510888826618294795450417134586107321559485817828436972666015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6513170187752997690406312657366461455198947510888826618294795450417134586107321559485817828436972666015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082E0AtanP4 * (q11EdgeS001G007082E0AtanDown ^ 2)) = q11EdgeS001G007082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082E0AtanDown ^ 2) 4 q11EdgeS001G007082E0AtanP4 q11EdgeS001G007082E0AtanP5 q11EdgeS001G007082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_be96dcd4d3c6defe : q11EdgeS001G007082E0AtanP6 = N3.frac (9474382445910882210701017162317676067411098996346483425649624719763522358832731898329130596132773398197526907626038867431640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082E0AtanP6_exact : (q11EdgeS001G007082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G007082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G007082E0AtanP6 = N3.frac (9474382445910882210701017162317676067411098996346483425649624719763522358832731898329130596132773398197526907626038867431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_be96dcd4d3c6defe
  have hBridge2 : q11EdgeS001G007082E0AtanP5 = N3.frac (6513170187752997690406312657366461455198947510888826618294795450417134586107321559485817828436972666015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e756c6f97e47aaab
  have hBridge3 : q11EdgeS001G007082E0AtanDown = N3.frac (38139873005) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38139873005 : Int) * (38139873005 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1454649912837527730025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082E0AtanDown ^ 2) = (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanDown) := pow_two q11EdgeS001G007082E0AtanDown
  have hBridge10 : (q11EdgeS001G007082E0AtanDown ^ 2) = N3.frac (1454649912837527730025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6513170187752997690406312657366461455198947510888826618294795450417134586107321559485817828436972666015625 : Int) * (1454649912837527730025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9474382445910882210701017162317676067411098996346483425649624719763522358832731898329130596132773398197526907626038867431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082E0AtanP5 * (q11EdgeS001G007082E0AtanDown ^ 2)) = N3.frac (9474382445910882210701017162317676067411098996346483425649624719763522358832731898329130596132773398197526907626038867431640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9474382445910882210701017162317676067411098996346483425649624719763522358832731898329130596132773398197526907626038867431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9474382445910882210701017162317676067411098996346483425649624719763522358832731898329130596132773398197526907626038867431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082E0AtanP5 * (q11EdgeS001G007082E0AtanDown ^ 2)) = q11EdgeS001G007082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082E0AtanDown ^ 2) 5 q11EdgeS001G007082E0AtanP5 q11EdgeS001G007082E0AtanP6 q11EdgeS001G007082E0AtanP5_exact hBridge19
def q11EdgeS001G007082E0AtanSeries : QI := ⟨((82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715 : Rat) / (693 * 2 ^ 520)), ((82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS001G007082E0AtanShifted : QI := ⟨((82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715 : Rat) / (693 * 2 ^ 520)), ((82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS001G007082E0AtanPositive : QI := ⟨((348463133061359073985699643131118044097052307577742512554057740179501667113129843058263417600338281823072052815269477008915224916302126189737022087712008535093664656317120139 : Rat) / (66089630126953125 * 2 ^ 520)), ((348463133061565389197547701798739348057640513465292267854716278341623709717593529235569748731513956382788177773734510952909919595675436113121738403498503465706541977943245173 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS001G007082E0AtanValue : QI := ⟨((844492119755 : Rat) / 549755813888), ((211123029939 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_1cffce215ecb3d50 : q11EdgeS001G007082E0AtanSeries.lo = N3.frac (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1918ae6a228429ae : q11EdgeS001G007082E0AtanSeries.hi = N3.frac (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082E0AtanSeries_exact : atser q11EdgeS001G007082E0AtanRatio = q11EdgeS001G007082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G007082E0AtanRatio q11EdgeS001G007082E0AtanDown q11EdgeS001G007082E0AtanUp q11EdgeS001G007082E0AtanH0 q11EdgeS001G007082E0AtanP6 q11EdgeS001G007082E0AtanSeries
    q11EdgeS001G007082E0AtanDown_exact q11EdgeS001G007082E0AtanUp_exact q11EdgeS001G007082E0AtanH0_exact q11EdgeS001G007082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082E0AtanDown = N3.frac (38139873005) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082E0AtanUp = N3.frac (19069936503) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G007082E0AtanH0 = N3.frac (1788781940062362454518031667021174576731448057613518287885671637253363760262269370532601402489043465871272629657940650814793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65c1fe7069e45919
  have hBridge7 : q11EdgeS001G007082E0AtanP6 = N3.frac (9474382445910882210701017162317676067411098996346483425649624719763522358832731898329130596132773398197526907626038867431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_be96dcd4d3c6defe
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (38139873005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38139873005 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G007082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (38139873005 : Int) * (1788781940062362454518031667021174576731448057613518287885671637253363760262269370532601402489043465871272629657940650814793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (68223916027616025795597816262756045002472056907133510871204546203973720825472219285214706703217008692255389772886253011903254795362965 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanH0) = N3.frac (68223916027616025795597816262756045002472056907133510871204546203973720825472219285214706703217008692255389772886253011903254795362965) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38139873005 : Int) * (9474382445910882210701017162317676067411098996346483425649624719763522358832731898329130596132773398197526907626038867431640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (361351743287842329063650446595121636677787134848137836832614046437689456397358434639485612628563921525695972161927488435036803956298828125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanP6) = N3.frac (361351743287842329063650446595121636677787134848137836832614046437689456397358434639485612628563921525695972161927488435036803956298828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (361351743287842329063650446595121636677787134848137836832614046437689456397358434639485612628563921525695972161927488435036803956298828125 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (27796287945218640697203880507317048975214394988318295140970311264437650492104494972268124048351070886591997858609806802695138765869140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanP6) / (13 : Rat)) = N3.frac (27796287945218640697203880507317048975214394988318295140970311264437650492104494972268124048351070886591997858609806802695138765869140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((68223916027616025795597816262756045002472056907133510871204546203973720825472219285214706703217008692255389772886253011903254795362965 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (27796287945218640697203880507317048975214394988318295140970311264437650492104494972268124048351070886591997858609806802695138765869140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanH0) - ((q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanP6) / (13 : Rat))) = N3.frac (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((68223916027616025795597816262756045002472056907133510871204546203973720825472219285214706703217008692255389772886253011903254795362965 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (27796287945218640697203880507317048975214394988318295140970311264437650492104494972268124048351070886591997858609806802695138765869140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (82477653601005339825008135414729142182990276013185942642718107016007234827480729636185010259926882703403089919980754284083880981185278248880337231258461624965 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanH0) + ((q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanP6) / (13 : Rat))) = N3.frac (82477653601005339825008135414729142182990276013185942642718107016007234827480729636185010259926882703403089919980754284083880981185278248880337231258461624965) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19069936503 : Int) * 1099511627776 - (38139873005 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G007082E0AtanUp - q11EdgeS001G007082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((82477653601005339825008135414729142182990276013185942642718107016007234827480729636185010259926882703403089919980754284083880981185278248880337231258461624965 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanH0) + ((q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G007082E0AtanUp - q11EdgeS001G007082E0AtanDown)) = N3.frac (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G007082E0AtanSeries.lo = N3.frac (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cffce215ecb3d50
  have hBridge52 : q11EdgeS001G007082E0AtanSeries.hi = N3.frac (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1918ae6a228429ae
  have hInt53 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanH0) - ((q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanP6) / (13 : Rat))) = q11EdgeS001G007082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanH0) + ((q11EdgeS001G007082E0AtanDown * q11EdgeS001G007082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G007082E0AtanUp - q11EdgeS001G007082E0AtanDown)) = q11EdgeS001G007082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8b2f513e21701d14 : q11EdgeS001G007082E0AtanShifted.lo = N3.frac (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c63ba6a1cffa4c54 : q11EdgeS001G007082E0AtanShifted.hi = N3.frac (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082E0AtanShifted_exact : atanS q11EdgeS001G007082E0AtanReduced = q11EdgeS001G007082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G007082E0AtanReduced q11EdgeS001G007082E0AtanRatio q11EdgeS001G007082E0AtanIndex q11EdgeS001G007082E0AtanSeries q11EdgeS001G007082E0AtanShifted
    q11EdgeS001G007082E0AtanIndex_exact q11EdgeS001G007082E0AtanRatio_exact q11EdgeS001G007082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082E0AtanSeries.lo = N3.frac (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cffce215ecb3d50
  have hBridge5 : q11EdgeS001G007082E0AtanSeries.hi = N3.frac (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1918ae6a228429ae
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G007082E0AtanSeries.lo) = N3.frac (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G007082E0AtanSeries.hi) = N3.frac (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G007082E0AtanShifted.lo = N3.frac (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b2f513e21701d14
  have hBridge17 : q11EdgeS001G007082E0AtanShifted.hi = N3.frac (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c63ba6a1cffa4c54
  have hInt18 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G007082E0AtanSeries.lo) = q11EdgeS001G007082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G007082E0AtanSeries.hi) = q11EdgeS001G007082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G007082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_17f0b49abee53792 : q11EdgeS001G007082E0AtanPositive.lo = N3.frac (348463133061359073985699643131118044097052307577742512554057740179501667113129843058263417600338281823072052815269477008915224916302126189737022087712008535093664656317120139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81386470c311ae8b : q11EdgeS001G007082E0AtanPositive.hi = N3.frac (348463133061565389197547701798739348057640513465292267854716278341623709717593529235569748731513956382788177773734510952909919595675436113121738403498503465706541977943245173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082E0AtanPositive_exact : atanP q11EdgeS001G007082E0AtanMagnitude = q11EdgeS001G007082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G007082E0AtanMagnitude q11EdgeS001G007082E0AtanReduced q11EdgeS001G007082E0AtanShifted q11EdgeS001G007082E0AtanPositive
    q11EdgeS001G007082E0AtanReduced_exact q11EdgeS001G007082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082E0AtanMagnitude = N3.frac (255978772758593549447) (8879394850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8879394850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8879394849999999999 rfl
  have hInt7 : (1 : Int) * 8879394850000000000 < (255978772758593549447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247099377908593549446 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G007082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G007082E0AtanShifted.lo = N3.frac (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b2f513e21701d14
  have hBridge24 : q11EdgeS001G007082E0AtanShifted.hi = N3.frac (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c63ba6a1cffa4c54
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (82477653603168711570377118031076589063236940263069721155584932023552630600501112251187107834670254832826089855994514347351015770851823696026084012975720716933 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (348463133061359073985699643131118044097052307577742512554057740179501667113129843058263417600338281823072052815269477008915224916302126189737022087712008535093664656317120139 : Int) * 100000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082E0AtanShifted.hi) = N3.frac (348463133061359073985699643131118044097052307577742512554057740179501667113129843058263417600338281823072052815269477008915224916302126189737022087712008535093664656317120139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (82477653601005339786482480322656106176665697630044512763070955562198077762095878223674426677870052671839469988966170035267371949152086020344874901763832718715 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (348463133061565389197547701798739348057640513465292267854716278341623709717593529235569748731513956382788177773734510952909919595675436113121738403498503465706541977943245173 : Int) * 200000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082E0AtanShifted.lo) = N3.frac (348463133061565389197547701798739348057640513465292267854716278341623709717593529235569748731513956382788177773734510952909919595675436113121738403498503465706541977943245173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G007082E0AtanPositive.lo = N3.frac (348463133061359073985699643131118044097052307577742512554057740179501667113129843058263417600338281823072052815269477008915224916302126189737022087712008535093664656317120139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17f0b49abee53792
  have hBridge46 : q11EdgeS001G007082E0AtanPositive.hi = N3.frac (348463133061565389197547701798739348057640513465292267854716278341623709717593529235569748731513956382788177773734510952909919595675436113121738403498503465706541977943245173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81386470c311ae8b
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (348463133061359073985699643131118044097052307577742512554057740179501667113129843058263417600338281823072052815269477008915224916302126189737022087712008535093664656317120139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (348463133061359073985699643131118044097052307577742512554057740179501667113129843058263417600338281823072052815269477008915224916302126189737022087712008535093664656317120139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082E0AtanShifted.hi) = q11EdgeS001G007082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (348463133061565389197547701798739348057640513465292267854716278341623709717593529235569748731513956382788177773734510952909919595675436113121738403498503465706541977943245173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (348463133061565389197547701798739348057640513465292267854716278341623709717593529235569748731513956382788177773734510952909919595675436113121738403498503465706541977943245173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082E0AtanShifted.lo) = q11EdgeS001G007082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G007082E0AtanValue_exact : atanI q11EdgeS001G007082E0AtanArgument = q11EdgeS001G007082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G007082E0AtanArgument q11EdgeS001G007082E0AtanMagnitude q11EdgeS001G007082E0AtanPositive q11EdgeS001G007082E0AtanValue
    q11EdgeS001G007082E0AtanMagnitude_exact q11EdgeS001G007082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082E0AtanArgument = N3.frac (255978772758593549447) (8879394850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8879394850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8879394849999999999 rfl
  have hInt7 : (0 : Int) * 8879394850000000000 ≤ (255978772758593549447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255978772758593549447 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G007082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082E0AtanPositive.lo = N3.frac (348463133061359073985699643131118044097052307577742512554057740179501667113129843058263417600338281823072052815269477008915224916302126189737022087712008535093664656317120139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17f0b49abee53792
  have hBridge10 : q11EdgeS001G007082E0AtanPositive.hi = N3.frac (348463133061565389197547701798739348057640513465292267854716278341623709717593529235569748731513956382788177773734510952909919595675436113121738403498503465706541977943245173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81386470c311ae8b
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1688984239510 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (348463133061359073985699643131118044097052307577742512554057740179501667113129843058263417600338281823072052815269477008915224916302126189737022087712008535093664656317120139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2522351904985133352808115533140172916511805174049477001152479324221610536883119507457963785380920074062532642219258759311992086022841931288161682849278892316365288441380864 rfl
  have hInt13 : (348463133061359073985699643131118044097052307577742512554057740179501667113129843058263417600338281823072052815269477008915224916302126189737022087712008535093664656317120139 : Int) * 1099511627776 < ((1688984239510 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 224323617222217498239105930457012448332101488616734912910039612484840461553960827145952653612804238016493914567820654161626763792607015807307505279094477907683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS001G007082E0AtanPositive.lo) = N3.frac (1688984239510) 1099511627776 := root129_rdn_cert (1688984239510 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1688984239512 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (348463133061565389197547701798739348057640513465292267854716278341623709717593529235569748731513956382788177773734510952909919595675436113121738403498503465706541977943245173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2522357191791768582739733185001557515156774200818666477382837919049650737354265883476662155504431540415947572879312664247641637056268043087181556642439300452188709084725247 rfl
  have hInt17 : (348463133061565389197547701798739348057640513465292267854716278341623709717593529235569748731513956382788177773734510952909919595675436113121738403498503465706541977943245173 : Int) * 1099511627776 ≤ (1688984239512 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 224323611935410863009174312805151063733456519589965723433809253890012421353489680769933955242680726550140499637160600256691114241573589695508485405301317499547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS001G007082E0AtanPositive.hi) = N3.frac (1688984239512) 1099511627776 := root129_rup_cert (1688984239512 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G007082E0AtanValue.lo = N3.frac (844492119755) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G007082E0AtanValue.hi = N3.frac (211123029939) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688984239510 : Int) * 549755813888 = (844492119755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G007082E0AtanPositive.lo) = q11EdgeS001G007082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688984239512 : Int) * 137438953472 = (211123029939 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G007082E0AtanPositive.hi) = q11EdgeS001G007082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G007082E0 : EV := ⟨⟨((-183344013469 : Rat) / 1099511627776), ((-183344013201 : Rat) / 1099511627776)⟩, ⟨((1929252827021 : Rat) / 2199023255552), ((1929252827243 : Rat) / 2199023255552)⟩, ⟨((844492119755 : Rat) / 549755813888), ((211123029939 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G007082E0AtU_exact : edge q11EdgeS001G007082E0U q11EdgeS001G007082Y = q11EdgeS001G007082E0 := by
  refine q11Edge082_exact q11EdgeS001G007082E0U q11EdgeS001G007082Y q11EdgeS001G007082E0LogArgument q11EdgeS001G007082E0AtanArgument q11EdgeS001G007082E0LogValue q11EdgeS001G007082E0AtanValue q11EdgeS001G007082E0
    q11EdgeS001G007082E0LogArgument_exact q11EdgeS001G007082E0AtanArgument_exact q11EdgeS001G007082E0LogValue_exact q11EdgeS001G007082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082E0U = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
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
  have hInt18 : (0 : Int) * 5006642345846226205000 ≤ (12031002319653896824009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031002319653896824009 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G007082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001328469169245241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001328469169245240 rfl
  have hInt22 : (0 : Int) * 1001328469169245241 ≤ (83466311590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83466311590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G007082E0LogValue.lo = N3.frac (1929252827021) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G007082E0LogValue.hi = N3.frac (1929252827243) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1929252827021 : Int) * (2199023255552 : Int) = (1929252827021 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082E0LogValue.lo) = N3.frac (1929252827021) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1929252827243 : Int) * (2199023255552 : Int) = (1929252827243 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082E0LogValue.hi) = N3.frac (1929252827243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G007082E0AtanValue.lo = N3.frac (844492119755) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G007082E0AtanValue.hi = N3.frac (211123029939) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1929252827021 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269770428531 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082E0LogValue.lo) - (1 : Rat)) = N3.frac (-269770428531) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031002319653896824009 : Int) * (-269770428531 : Int) * (11009722950747270653692514140160000 : Int) = (-3245608651430486789816967819400779 : Int) * 5006642345846226205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3245608651430486789816967819400779) (11009722950747270653692514140160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83466311590000000 : Int) * (844492119755 : Int) * (4300673027635652599098638336 : Int) = (550676893771643941097265625 : Int) * 1001328469169245241 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G007082Y * q11EdgeS001G007082E0AtanValue.lo) = N3.frac (550676893771643941097265625) (4300673027635652599098638336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3245608651430486789816967819400779 : Int) * 4300673027635652599098638336 + (550676893771643941097265625 : Int) * 11009722950747270653692514140160000) * (11009722950747270653692514140160000 : Int) = (-1835875803375078300607967819400779 : Int) * 11009722950747270653692514140160000 * 4300673027635652599098638336 := rfl
  have hBridge57 : ((q11EdgeS001G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082E0AtanValue.lo)) = N3.frac (-1835875803375078300607967819400779) (11009722950747270653692514140160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1929252827243 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269770428309 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082E0LogValue.hi) - (1 : Rat)) = N3.frac (-269770428309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031002319653896824009 : Int) * (-269770428309 : Int) * (11009722950747270653692514140160000 : Int) = (-3245608648759604274853802724470781 : Int) * 5006642345846226205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3245608648759604274853802724470781) (11009722950747270653692514140160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075168256908913149774659584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (83466311590000000 : Int) * (211123029939 : Int) * (1075168256908913149774659584 : Int) = (137669223443074005414140625 : Int) * 1001328469169245241 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G007082Y * q11EdgeS001G007082E0AtanValue.hi) = N3.frac (137669223443074005414140625) (1075168256908913149774659584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075168256908913149774659584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11009722950747270653692514140160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3245608648759604274853802724470781 : Int) * 1075168256908913149774659584 + (137669223443074005414140625 : Int) * 11009722950747270653692514140160000) * (11009722950747270653692514140160000 : Int) = (-1835875800702526459413002724470781 : Int) * 11009722950747270653692514140160000 * 1075168256908913149774659584 := rfl
  have hBridge77 : ((q11EdgeS001G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082E0AtanValue.hi)) = N3.frac (-1835875800702526459413002724470781) (11009722950747270653692514140160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11009722950747270653692514140160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-183344013469 : Int) * 11009722950747270653692514140160000 ≤ (-1835875803375078300607967819400779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8261957372666199553192282602602496 rfl
  have hInt80 : (-1835875803375078300607967819400779 : Int) * 1099511627776 < ((-183344013469 : Int)+1) * 11009722950747270653692514140160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2747765578081071100500231537557503 rfl
  have hBridge81 : (rdn ((q11EdgeS001G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082E0AtanValue.lo))) = N3.frac (-183344013469) 1099511627776 := root129_rdn_cert (-183344013469 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11009722950747270653692514140160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-183344013201 : Int)-1) * 11009722950747270653692514140160000 < (-1835875800702526459413002724470781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7167754751166859519275472932306943 rfl
  have hInt84 : (-1835875800702526459413002724470781 : Int) * 1099511627776 ≤ (-183344013201 : Int) * 11009722950747270653692514140160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3841968199580411134417041207853056 rfl
  have hBridge85 : (rup ((q11EdgeS001G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082E0AtanValue.hi))) = N3.frac (-183344013201) 1099511627776 := root129_rup_cert (-183344013201 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G007082E0.g.lo = N3.frac (-183344013469) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-183344013469 : Int) * 1099511627776 = (-183344013469 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082E0AtanValue.lo))) = q11EdgeS001G007082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G007082E0.g.hi = N3.frac (-183344013201) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-183344013201 : Int) * 1099511627776 = (-183344013201 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082E0AtanValue.hi))) = q11EdgeS001G007082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G007082E0.l.lo = N3.frac (1929252827021) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1929252827021 : Int) * 2199023255552 = (1929252827021 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082E0LogValue.lo) = q11EdgeS001G007082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G007082E0.l.hi = N3.frac (1929252827243) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1929252827243 : Int) * 2199023255552 = (1929252827243 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082E0LogValue.hi) = q11EdgeS001G007082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G007082E0.a.lo = N3.frac (844492119755) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (844492119755 : Int) * 549755813888 = (844492119755 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G007082E0AtanValue.lo = q11EdgeS001G007082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G007082E0.a.hi = N3.frac (211123029939) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (211123029939 : Int) * 137438953472 = (211123029939 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G007082E0AtanValue.hi = q11EdgeS001G007082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G007082E0_exact : edge (q11EdgeS001G007082X) q11EdgeS001G007082Y = q11EdgeS001G007082E0 := by
  rw [q11EdgeS001G007082E0U_exact]
  exact q11EdgeS001G007082E0AtU_exact

end Li2Lean.P0.Q11Data
end
