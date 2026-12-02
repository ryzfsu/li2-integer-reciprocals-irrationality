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
def q11EdgeS001G007082F01U : Rat := ((19540965838423236131509 : Rat) / 5006642345846226205000)
def q11EdgeS001G007082F01LogArgument : Rat := ((382023511527684902026830917602098703542617081 : Rat) / 25066467579220602928519400240028702025000000)
def q11EdgeS001G007082F01AtanArgument : Rat := ((19540965838423236131509 : Rat) / 417331557950000000000)
theorem q11EdgeS001G007082F01U_exact : q11EdgeS001G007082X + frequencyEdge 1 = q11EdgeS001G007082F01U := by
  have hBridge1 : q11EdgeS001G007082X = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031002319653896824009 : Int) * 2 + (3 : Int) * 5006642345846226205000) * (5006642345846226205000 : Int) = (19540965838423236131509 : Int) * 5006642345846226205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G007082X + frequencyEdge 1) = N3.frac (19540965838423236131509) (5006642345846226205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G007082F01U = N3.frac (19540965838423236131509) (5006642345846226205000) := rfl
  have hInt9 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19540965838423236131509 : Int) * 5006642345846226205000 = (19540965838423236131509 : Int) * 5006642345846226205000 := rfl
  have hBridge12 : (q11EdgeS001G007082X + frequencyEdge 1) = q11EdgeS001G007082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G007082F01LogArgument_exact : q11EdgeS001G007082F01U ^ 2 + q11EdgeS001G007082Y ^ 2 = q11EdgeS001G007082F01LogArgument := by
  have hBridge1 : q11EdgeS001G007082F01U = N3.frac (19540965838423236131509) (5006642345846226205000) := rfl
  have hInt2 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19540965838423236131509 : Int) * (19540965838423236131509 : Int) * (25066467579220602928519400240028702025000000 : Int) = (381849345898423927818628417602098703542617081 : Int) * 5006642345846226205000 * 5006642345846226205000 := rfl
  have hBridge6 : (q11EdgeS001G007082F01U * q11EdgeS001G007082F01U) = N3.frac (381849345898423927818628417602098703542617081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F01U ^ 2) = (q11EdgeS001G007082F01U * q11EdgeS001G007082F01U) := pow_two q11EdgeS001G007082F01U
  have hBridge8 : (q11EdgeS001G007082F01U ^ 2) = N3.frac (381849345898423927818628417602098703542617081) (25066467579220602928519400240028702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((381849345898423927818628417602098703542617081 : Int) * 1002658703168824117140776009601148081 + (6966625170438968328100000000000000 : Int) * 25066467579220602928519400240028702025000000) * (25066467579220602928519400240028702025000000 : Int) = (382023511527684902026830917602098703542617081 : Int) * 25066467579220602928519400240028702025000000 * 1002658703168824117140776009601148081 := rfl
  have hBridge21 : ((q11EdgeS001G007082F01U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = N3.frac (382023511527684902026830917602098703542617081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G007082F01LogArgument = N3.frac (382023511527684902026830917602098703542617081) (25066467579220602928519400240028702025000000) := rfl
  have hInt23 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382023511527684902026830917602098703542617081 : Int) * 25066467579220602928519400240028702025000000 = (382023511527684902026830917602098703542617081 : Int) * 25066467579220602928519400240028702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G007082F01U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = q11EdgeS001G007082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G007082F01AtanArgument_exact : q11EdgeS001G007082F01U / q11EdgeS001G007082Y = q11EdgeS001G007082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G007082F01U = N3.frac (19540965838423236131509) (5006642345846226205000) := rfl
  have hBridge2 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83466311590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19540965838423236131509 : Int) * 1001328469169245241 * (417331557950000000000 : Int) = (19540965838423236131509 : Int) * 5006642345846226205000 * (83466311590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G007082F01U / q11EdgeS001G007082Y) = N3.frac (19540965838423236131509) (417331557950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G007082F01AtanArgument = N3.frac (19540965838423236131509) (417331557950000000000) := rfl
  have hInt10 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19540965838423236131509 : Int) * 417331557950000000000 = (19540965838423236131509 : Int) * 417331557950000000000 := rfl
  have hBridge13 : (q11EdgeS001G007082F01U / q11EdgeS001G007082Y) = q11EdgeS001G007082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G007082F01LogK : Int := 4
def q11EdgeS001G007082F01LogDown : Rat := ((261828434043 : Rat) / 274877906944)
def q11EdgeS001G007082F01LogUp : Rat := ((1047313736173 : Rat) / 1099511627776)
def q11EdgeS001G007082F01LogY : Rat := ((-13049472901 : Rat) / 536706340987)
theorem q11EdgeS001G007082F01LogK_exact : logRed q11EdgeS001G007082F01LogArgument = q11EdgeS001G007082F01LogK := by
  have hBridge1 : q11EdgeS001G007082F01LogArgument = N3.frac (382023511527684902026830917602098703542617081) (25066467579220602928519400240028702025000000) := rfl
  have hInt2 : (25066467579220602928519400240028702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-643114125087620430603262364418159712642679 : Int) * 382023511527684902026830917602098703542617081 + (9801329828487412321232250197686098940258571 : Int) * 25066467579220602928519400240028702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G007082F01LogArgument.num = (382023511527684902026830917602098703542617081 : Int) ∧ q11EdgeS001G007082F01LogArgument.den = (25066467579220602928519400240028702025000000 : Nat) := N3.canonical hInt2 (-643114125087620430603262364418159712642679) (9801329828487412321232250197686098940258571) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 382023511527684902026830917602098703542617081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (382023511527684902026830917602098703542617081 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 382023511527684902026830917602098703542617081 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25066467579220602928519400240028702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25066467579220602928519400240028702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25066467579220602928519400240028702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (401063481267529646856310403840459232400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382023511527684902026830917602098703542617081 : Int) * 1 * (401063481267529646856310403840459232400000000 : Int) = (382023511527684902026830917602098703542617081 : Int) * 25066467579220602928519400240028702025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G007082F01LogArgument / pow2z (4 : Int)) = N3.frac (382023511527684902026830917602098703542617081) (401063481267529646856310403840459232400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (401063481267529646856310403840459232400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401063481267529646856310403840459232399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (382023511527684902026830917602098703542617081 : Int) * 3 ≤ (4 : Int) * 401063481267529646856310403840459232400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458183390487063881344748862555540818972148757 rfl
  have hBridge42 : (q11EdgeS001G007082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (401063481267529646856310403840459232400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401063481267529646856310403840459232399999999 rfl
  have hInt45 : (2 : Int) * 401063481267529646856310403840459232400000000 ≤ (382023511527684902026830917602098703542617081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343943572047995412367871945125377645827851243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G007082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G007082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G007082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 382023511527684902026830917602098703542617081 : Int) - (Nat.log2 25066467579220602928519400240028702025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G007082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G007082F01LogDown_exact : rdn (q11EdgeS001G007082F01LogArgument / pow2z q11EdgeS001G007082F01LogK) = q11EdgeS001G007082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G007082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G007082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F01LogArgument = N3.frac (382023511527684902026830917602098703542617081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401063481267529646856310403840459232400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382023511527684902026830917602098703542617081 : Int) * 1 * (401063481267529646856310403840459232400000000 : Int) = (382023511527684902026830917602098703542617081 : Int) * 25066467579220602928519400240028702025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F01LogArgument / pow2z q11EdgeS001G007082F01LogK) = N3.frac (382023511527684902026830917602098703542617081) (401063481267529646856310403840459232400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401063481267529646856310403840459232400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047313736172 : Int) * 401063481267529646856310403840459232400000000 ≤ (382023511527684902026830917602098703542617081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62918398481740358301780104866930144571641856 rfl
  have hInt18 : (382023511527684902026830917602098703542617081 : Int) * 1099511627776 < ((1047313736172 : Int)+1) * 401063481267529646856310403840459232400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338145082785789288554530298973529087828358143 rfl
  have hBridge19 : (rdn (q11EdgeS001G007082F01LogArgument / pow2z q11EdgeS001G007082F01LogK)) = N3.frac (1047313736172) 1099511627776 := root129_rdn_cert (1047313736172 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082F01LogDown = N3.frac (261828434043) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047313736172 : Int) * 274877906944 = (261828434043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G007082F01LogArgument / pow2z q11EdgeS001G007082F01LogK)) = q11EdgeS001G007082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082F01LogUp_exact : rup (q11EdgeS001G007082F01LogArgument / pow2z q11EdgeS001G007082F01LogK) = q11EdgeS001G007082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G007082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G007082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F01LogArgument = N3.frac (382023511527684902026830917602098703542617081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401063481267529646856310403840459232400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382023511527684902026830917602098703542617081 : Int) * 1 * (401063481267529646856310403840459232400000000 : Int) = (382023511527684902026830917602098703542617081 : Int) * 25066467579220602928519400240028702025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F01LogArgument / pow2z q11EdgeS001G007082F01LogK) = N3.frac (382023511527684902026830917602098703542617081) (401063481267529646856310403840459232400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401063481267529646856310403840459232400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047313736173 : Int)-1) * 401063481267529646856310403840459232400000000 < (382023511527684902026830917602098703542617081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62918398481740358301780104866930144571641855 rfl
  have hInt18 : (382023511527684902026830917602098703542617081 : Int) * 1099511627776 ≤ (1047313736173 : Int) * 401063481267529646856310403840459232400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338145082785789288554530298973529087828358144 rfl
  have hBridge19 : (rup (q11EdgeS001G007082F01LogArgument / pow2z q11EdgeS001G007082F01LogK)) = N3.frac (1047313736173) 1099511627776 := root129_rup_cert (1047313736173 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082F01LogUp = N3.frac (1047313736173) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047313736173 : Int) * 1099511627776 = (1047313736173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G007082F01LogArgument / pow2z q11EdgeS001G007082F01LogK)) = q11EdgeS001G007082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082F01LogY_exact : logCoordinate q11EdgeS001G007082F01LogDown = q11EdgeS001G007082F01LogY := by
  have hBridge1 : q11EdgeS001G007082F01LogDown = N3.frac (261828434043) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((261828434043 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-13049472901 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G007082F01LogDown - (1 : Rat)) = N3.frac (-13049472901) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((261828434043 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (536706340987 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G007082F01LogDown + (1 : Rat)) = N3.frac (536706340987) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13049472901 : Int) * 274877906944 * (536706340987 : Int) = (-13049472901 : Int) * 274877906944 * (536706340987 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G007082F01LogDown - (1 : Rat)) / (q11EdgeS001G007082F01LogDown + (1 : Rat))) = N3.frac (-13049472901) (536706340987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G007082F01LogDown = ((q11EdgeS001G007082F01LogDown - (1 : Rat)) / (q11EdgeS001G007082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G007082F01LogDown = N3.frac (-13049472901) (536706340987) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G007082F01LogY = N3.frac (-13049472901) (536706340987) := rfl
  have hInt23 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13049472901 : Int) * 536706340987 = (-13049472901 : Int) * 536706340987 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G007082F01LogDown = q11EdgeS001G007082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G007082F01LogH0 : Rat := ((6873154477243452485503343693961538243538998854141250947046155380142230457237879617252172763957050531142347043995144701452 : Rat) / 6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785)
def q11EdgeS001G007082F01LogH1 : Rat := ((7954811224964963403645595712819152242043101226615961190936710136433845476932653886877684813256067 : Rat) / 23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265)
def q11EdgeS001G007082F01LogH2 : Rat := ((16570553887672568145854506981230541929359699018929439761524139385195823712 : Rat) / 82817782351183261212386249944844145589989522825737634607464115128998623185)
def q11EdgeS001G007082F01LogH3 : Rat := ((8218297126270044521017710421665782681035770642815 : Rat) / 57501627904943841801980477964197055355019259148773)
def q11EdgeS001G007082F01LogH4 : Rat := ((3170123259699138477678068 : Rat) / 28517315949109737697282731)
def q11EdgeS001G007082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082F01LogP1 : Rat := ((170288742993933355801 : Rat) / 288053696455653916134169)
def q11EdgeS001G007082F01LogP2 : Rat := ((28998255990453886570284900457837260351601 : Rat) / 82974932041766005486263315965652316529609320561)
def q11EdgeS001G007082F01LogP3 : Rat := ((4938076561630690242032792780506608666698041467944907092987401 : Rat) / 23901235887787376973271645005727026144297120584628465976180119806348809)
def q11EdgeS001G007082F01LogP4 : Rat := ((840898850487894718011295354434751144755285944389226224360439216059677030143263201 : Rat) / 6884839347335686932013050366967608007701660135016663843913301770779829660318170977084057354721)
def q11EdgeS001G007082F01LogP5 : Rat := ((143195608234627094113224790897687282179731454119270971739860037158592883393868853123714167162723179001 : Rat) / 1983203423503376384033381805953629741692946255775305640835549323026234223524641229729677401064492775487615628661561849)
def q11EdgeS001G007082F01LogP6 : Rat := ((24384600128526380124264872226974786662590326846581081952458778828855358930387398946244811107462243027492434880070744734801 : Rat) / 571269076963655242309935325318852652385476775844890115207085048222729216621280465100947574621762196707845672991389225633884300454943775718481)
theorem q11EdgeS001G007082F01LogH6_exact : hsum (q11EdgeS001G007082F01LogY ^ 2) 6 0 = q11EdgeS001G007082F01LogH6 := by
  have hBridge1 : q11EdgeS001G007082F01LogY = N3.frac (-13049472901) (536706340987) := rfl
  have hInt2 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13049472901 : Int) * (-13049472901 : Int) * (288053696455653916134169 : Int) = (170288742993933355801 : Int) * 536706340987 * 536706340987 := rfl
  have hBridge6 : (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) = N3.frac (170288742993933355801) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F01LogY ^ 2) = (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) := pow_two q11EdgeS001G007082F01LogY
  have hBridge8 : (q11EdgeS001G007082F01LogY ^ 2) = N3.frac (170288742993933355801) (288053696455653916134169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G007082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G007082F01LogH5_exact : hsum (q11EdgeS001G007082F01LogY ^ 2) 5 1 = q11EdgeS001G007082F01LogH5 := by
  have hBridge1 : q11EdgeS001G007082F01LogY = N3.frac (-13049472901) (536706340987) := rfl
  have hInt2 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13049472901 : Int) * (-13049472901 : Int) * (288053696455653916134169 : Int) = (170288742993933355801 : Int) * 536706340987 * 536706340987 := rfl
  have hBridge6 : (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) = N3.frac (170288742993933355801) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F01LogY ^ 2) = (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) := pow_two q11EdgeS001G007082F01LogY
  have hBridge8 : (q11EdgeS001G007082F01LogY ^ 2) = N3.frac (170288742993933355801) (288053696455653916134169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (170288742993933355801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 288053696455653916134169 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH6)) = q11EdgeS001G007082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F01LogY ^ 2) 5 0 q11EdgeS001G007082F01LogH6 q11EdgeS001G007082F01LogH5 q11EdgeS001G007082F01LogH6_exact hBridge32
theorem q11EdgeS001G007082F01LogH4_exact : hsum (q11EdgeS001G007082F01LogY ^ 2) 4 2 = q11EdgeS001G007082F01LogH4 := by
  have hBridge1 : q11EdgeS001G007082F01LogY = N3.frac (-13049472901) (536706340987) := rfl
  have hInt2 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13049472901 : Int) * (-13049472901 : Int) * (288053696455653916134169 : Int) = (170288742993933355801 : Int) * 536706340987 * 536706340987 := rfl
  have hBridge6 : (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) = N3.frac (170288742993933355801) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F01LogY ^ 2) = (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) := pow_two q11EdgeS001G007082F01LogY
  have hBridge8 : (q11EdgeS001G007082F01LogY ^ 2) = N3.frac (170288742993933355801) (288053696455653916134169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F01LogH4 = N3.frac (3170123259699138477678068) (28517315949109737697282731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3168590661012193077475859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (170288742993933355801 : Int) * (1 : Int) * (3168590661012193077475859 : Int) = (170288742993933355801 : Int) * 288053696455653916134169 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH5) = N3.frac (170288742993933355801) (3168590661012193077475859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3168590661012193077475859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28517315949109737697282731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3168590661012193077475859 + (170288742993933355801 : Int) * 9) * (28517315949109737697282731 : Int) = (3170123259699138477678068 : Int) * 9 * 3168590661012193077475859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH5)) = N3.frac (3170123259699138477678068) (28517315949109737697282731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28517315949109737697282731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28517315949109737697282731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3170123259699138477678068 : Int) * 28517315949109737697282731 = (3170123259699138477678068 : Int) * 28517315949109737697282731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH5)) = q11EdgeS001G007082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F01LogY ^ 2) 4 1 q11EdgeS001G007082F01LogH5 q11EdgeS001G007082F01LogH4 q11EdgeS001G007082F01LogH5_exact hBridge32
theorem q11EdgeS001G007082F01LogH3_exact : hsum (q11EdgeS001G007082F01LogY ^ 2) 3 3 = q11EdgeS001G007082F01LogH3 := by
  have hBridge1 : q11EdgeS001G007082F01LogY = N3.frac (-13049472901) (536706340987) := rfl
  have hInt2 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13049472901 : Int) * (-13049472901 : Int) * (288053696455653916134169 : Int) = (170288742993933355801 : Int) * 536706340987 * 536706340987 := rfl
  have hBridge6 : (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) = N3.frac (170288742993933355801) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F01LogY ^ 2) = (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) := pow_two q11EdgeS001G007082F01LogY
  have hBridge8 : (q11EdgeS001G007082F01LogY ^ 2) = N3.frac (170288742993933355801) (288053696455653916134169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F01LogH3 = N3.frac (8218297126270044521017710421665782681035770642815) (57501627904943841801980477964197055355019259148773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F01LogH4 = N3.frac (3170123259699138477678068) (28517315949109737697282731) := rfl
  have hInt19 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28517315949109737697282731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8214518272134834543140068280599579336431322735539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (170288742993933355801 : Int) * (3170123259699138477678068 : Int) * (8214518272134834543140068280599579336431322735539 : Int) = (539836305029996839663163009457620657778272468 : Int) * 288053696455653916134169 * 28517315949109737697282731 := rfl
  have hBridge23 : ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH4) = N3.frac (539836305029996839663163009457620657778272468) (8214518272134834543140068280599579336431322735539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8214518272134834543140068280599579336431322735539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57501627904943841801980477964197055355019259148773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8214518272134834543140068280599579336431322735539 + (539836305029996839663163009457620657778272468 : Int) * 7) * (57501627904943841801980477964197055355019259148773 : Int) = (8218297126270044521017710421665782681035770642815 : Int) * 7 * 8214518272134834543140068280599579336431322735539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH4)) = N3.frac (8218297126270044521017710421665782681035770642815) (57501627904943841801980477964197055355019259148773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57501627904943841801980477964197055355019259148773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57501627904943841801980477964197055355019259148773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8218297126270044521017710421665782681035770642815 : Int) * 57501627904943841801980477964197055355019259148773 = (8218297126270044521017710421665782681035770642815 : Int) * 57501627904943841801980477964197055355019259148773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH4)) = q11EdgeS001G007082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F01LogY ^ 2) 3 2 q11EdgeS001G007082F01LogH4 q11EdgeS001G007082F01LogH3 q11EdgeS001G007082F01LogH4_exact hBridge32
theorem q11EdgeS001G007082F01LogH2_exact : hsum (q11EdgeS001G007082F01LogY ^ 2) 2 4 = q11EdgeS001G007082F01LogH2 := by
  have hBridge1 : q11EdgeS001G007082F01LogY = N3.frac (-13049472901) (536706340987) := rfl
  have hInt2 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13049472901 : Int) * (-13049472901 : Int) * (288053696455653916134169 : Int) = (170288742993933355801 : Int) * 536706340987 * 536706340987 := rfl
  have hBridge6 : (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) = N3.frac (170288742993933355801) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F01LogY ^ 2) = (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) := pow_two q11EdgeS001G007082F01LogY
  have hBridge8 : (q11EdgeS001G007082F01LogY ^ 2) = N3.frac (170288742993933355801) (288053696455653916134169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F01LogH2 = N3.frac (16570553887672568145854506981230541929359699018929439761524139385195823712) (82817782351183261212386249944844145589989522825737634607464115128998623185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F01LogH3 = N3.frac (8218297126270044521017710421665782681035770642815) (57501627904943841801980477964197055355019259148773) := rfl
  have hInt19 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57501627904943841801980477964197055355019259148773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16563556470236652242477249988968829117997904565147526921492823025799724637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (170288742993933355801 : Int) * (8218297126270044521017710421665782681035770642815 : Int) * (16563556470236652242477249988968829117997904565147526921492823025799724637 : Int) = (1399483487183180675451398452342562272358890756382568006263271879219815 : Int) * 288053696455653916134169 * 57501627904943841801980477964197055355019259148773 := rfl
  have hBridge23 : ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH3) = N3.frac (1399483487183180675451398452342562272358890756382568006263271879219815) (16563556470236652242477249988968829117997904565147526921492823025799724637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16563556470236652242477249988968829117997904565147526921492823025799724637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82817782351183261212386249944844145589989522825737634607464115128998623185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16563556470236652242477249988968829117997904565147526921492823025799724637 + (1399483487183180675451398452342562272358890756382568006263271879219815 : Int) * 5) * (82817782351183261212386249944844145589989522825737634607464115128998623185 : Int) = (16570553887672568145854506981230541929359699018929439761524139385195823712 : Int) * 5 * 16563556470236652242477249988968829117997904565147526921492823025799724637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH3)) = N3.frac (16570553887672568145854506981230541929359699018929439761524139385195823712) (82817782351183261212386249944844145589989522825737634607464115128998623185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82817782351183261212386249944844145589989522825737634607464115128998623185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82817782351183261212386249944844145589989522825737634607464115128998623185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16570553887672568145854506981230541929359699018929439761524139385195823712 : Int) * 82817782351183261212386249944844145589989522825737634607464115128998623185 = (16570553887672568145854506981230541929359699018929439761524139385195823712 : Int) * 82817782351183261212386249944844145589989522825737634607464115128998623185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH3)) = q11EdgeS001G007082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F01LogY ^ 2) 2 3 q11EdgeS001G007082F01LogH3 q11EdgeS001G007082F01LogH2 q11EdgeS001G007082F01LogH3_exact hBridge32
theorem q11EdgeS001G007082F01LogH1_exact : hsum (q11EdgeS001G007082F01LogY ^ 2) 1 5 = q11EdgeS001G007082F01LogH1 := by
  have hBridge1 : q11EdgeS001G007082F01LogY = N3.frac (-13049472901) (536706340987) := rfl
  have hInt2 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13049472901 : Int) * (-13049472901 : Int) * (288053696455653916134169 : Int) = (170288742993933355801 : Int) * 536706340987 * 536706340987 := rfl
  have hBridge6 : (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) = N3.frac (170288742993933355801) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F01LogY ^ 2) = (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) := pow_two q11EdgeS001G007082F01LogY
  have hBridge8 : (q11EdgeS001G007082F01LogY ^ 2) = N3.frac (170288742993933355801) (288053696455653916134169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F01LogH1 = N3.frac (7954811224964963403645595712819152242043101226615961190936710136433845476932653886877684813256067) (23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F01LogH2 = N3.frac (16570553887672568145854506981230541929359699018929439761524139385195823712) (82817782351183261212386249944844145589989522825737634607464115128998623185) := rfl
  have hInt19 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82817782351183261212386249944844145589989522825737634607464115128998623185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (170288742993933355801 : Int) * (16570553887672568145854506981230541929359699018929439761524139385195823712 : Int) * (23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265 : Int) = (2821778792244997170522538971564993147683770671714451216846591183142219265166408345598568553312 : Int) * 288053696455653916134169 * 82817782351183261212386249944844145589989522825737634607464115128998623185 := rfl
  have hBridge23 : ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH2) = N3.frac (2821778792244997170522538971564993147683770671714451216846591183142219265166408345598568553312) (23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265 + (2821778792244997170522538971564993147683770671714451216846591183142219265166408345598568553312 : Int) * 3) * (23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265 : Int) = (7954811224964963403645595712819152242043101226615961190936710136433845476932653886877684813256067 : Int) * 3 * 23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH2)) = N3.frac (7954811224964963403645595712819152242043101226615961190936710136433845476932653886877684813256067) (23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7954811224964963403645595712819152242043101226615961190936710136433845476932653886877684813256067 : Int) * 23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265 = (7954811224964963403645595712819152242043101226615961190936710136433845476932653886877684813256067 : Int) * 23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH2)) = q11EdgeS001G007082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F01LogY ^ 2) 1 4 q11EdgeS001G007082F01LogH2 q11EdgeS001G007082F01LogH1 q11EdgeS001G007082F01LogH2_exact hBridge32
theorem q11EdgeS001G007082F01LogH0_exact : hsum (q11EdgeS001G007082F01LogY ^ 2) 0 6 = q11EdgeS001G007082F01LogH0 := by
  have hBridge1 : q11EdgeS001G007082F01LogY = N3.frac (-13049472901) (536706340987) := rfl
  have hInt2 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13049472901 : Int) * (-13049472901 : Int) * (288053696455653916134169 : Int) = (170288742993933355801 : Int) * 536706340987 * 536706340987 := rfl
  have hBridge6 : (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) = N3.frac (170288742993933355801) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F01LogY ^ 2) = (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) := pow_two q11EdgeS001G007082F01LogY
  have hBridge8 : (q11EdgeS001G007082F01LogY ^ 2) = N3.frac (170288742993933355801) (288053696455653916134169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F01LogH0 = N3.frac (6873154477243452485503343693961538243538998854141250947046155380142230457237879617252172763957050531142347043995144701452) (6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F01LogH1 = N3.frac (7954811224964963403645595712819152242043101226615961190936710136433845476932653886877684813256067) (23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265) := rfl
  have hInt19 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (170288742993933355801 : Int) * (7954811224964963403645595712819152242043101226615961190936710136433845476932653886877684813256067 : Int) * (6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785 : Int) = (1354614804253314827675736332211188572940077879816901550976975856328872724997756238840569268583064077758890682832894667 : Int) * 288053696455653916134169 * 23855968338518155219425219521542761746686252367832740219159590635752109773002462435596258734108265 := rfl
  have hBridge23 : ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH1) = N3.frac (1354614804253314827675736332211188572940077879816901550976975856328872724997756238840569268583064077758890682832894667) (6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785 + (1354614804253314827675736332211188572940077879816901550976975856328872724997756238840569268583064077758890682832894667 : Int) * 1) * (6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785 : Int) = (6873154477243452485503343693961538243538998854141250947046155380142230457237879617252172763957050531142347043995144701452 : Int) * 1 * 6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH1)) = N3.frac (6873154477243452485503343693961538243538998854141250947046155380142230457237879617252172763957050531142347043995144701452) (6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6873154477243452485503343693961538243538998854141250947046155380142230457237879617252172763957050531142347043995144701452 : Int) * 6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785 = (6873154477243452485503343693961538243538998854141250947046155380142230457237879617252172763957050531142347043995144701452 : Int) * 6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082F01LogY ^ 2) * q11EdgeS001G007082F01LogH1)) = q11EdgeS001G007082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F01LogY ^ 2) 0 5 q11EdgeS001G007082F01LogH1 q11EdgeS001G007082F01LogH0 q11EdgeS001G007082F01LogH1_exact hBridge32
theorem q11EdgeS001G007082F01LogP0_exact : (q11EdgeS001G007082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G007082F01LogP0 := by
  have hBridge1 : q11EdgeS001G007082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G007082F01LogP1_exact : (q11EdgeS001G007082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G007082F01LogP1 := by
  have hBridge1 : q11EdgeS001G007082F01LogP1 = N3.frac (170288742993933355801) (288053696455653916134169) := rfl
  have hBridge2 : q11EdgeS001G007082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082F01LogY = N3.frac (-13049472901) (536706340987) := rfl
  have hInt4 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13049472901 : Int) * (-13049472901 : Int) * (288053696455653916134169 : Int) = (170288742993933355801 : Int) * 536706340987 * 536706340987 := rfl
  have hBridge8 : (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) = N3.frac (170288742993933355801) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F01LogY ^ 2) = (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) := pow_two q11EdgeS001G007082F01LogY
  have hBridge10 : (q11EdgeS001G007082F01LogY ^ 2) = N3.frac (170288742993933355801) (288053696455653916134169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (170288742993933355801 : Int) * (288053696455653916134169 : Int) = (170288742993933355801 : Int) * 1 * 288053696455653916134169 := rfl
  have hBridge15 : (q11EdgeS001G007082F01LogP0 * (q11EdgeS001G007082F01LogY ^ 2)) = N3.frac (170288742993933355801) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170288742993933355801 : Int) * 288053696455653916134169 = (170288742993933355801 : Int) * 288053696455653916134169 := rfl
  have hBridge19 : (q11EdgeS001G007082F01LogP0 * (q11EdgeS001G007082F01LogY ^ 2)) = q11EdgeS001G007082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F01LogY ^ 2) 0 q11EdgeS001G007082F01LogP0 q11EdgeS001G007082F01LogP1 q11EdgeS001G007082F01LogP0_exact hBridge19
theorem q11EdgeS001G007082F01LogP2_exact : (q11EdgeS001G007082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G007082F01LogP2 := by
  have hBridge1 : q11EdgeS001G007082F01LogP2 = N3.frac (28998255990453886570284900457837260351601) (82974932041766005486263315965652316529609320561) := rfl
  have hBridge2 : q11EdgeS001G007082F01LogP1 = N3.frac (170288742993933355801) (288053696455653916134169) := rfl
  have hBridge3 : q11EdgeS001G007082F01LogY = N3.frac (-13049472901) (536706340987) := rfl
  have hInt4 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13049472901 : Int) * (-13049472901 : Int) * (288053696455653916134169 : Int) = (170288742993933355801 : Int) * 536706340987 * 536706340987 := rfl
  have hBridge8 : (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) = N3.frac (170288742993933355801) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F01LogY ^ 2) = (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) := pow_two q11EdgeS001G007082F01LogY
  have hBridge10 : (q11EdgeS001G007082F01LogY ^ 2) = N3.frac (170288742993933355801) (288053696455653916134169) := hBridge9.trans hBridge8
  have hInt11 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82974932041766005486263315965652316529609320561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170288742993933355801 : Int) * (170288742993933355801 : Int) * (82974932041766005486263315965652316529609320561 : Int) = (28998255990453886570284900457837260351601 : Int) * 288053696455653916134169 * 288053696455653916134169 := rfl
  have hBridge15 : (q11EdgeS001G007082F01LogP1 * (q11EdgeS001G007082F01LogY ^ 2)) = N3.frac (28998255990453886570284900457837260351601) (82974932041766005486263315965652316529609320561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82974932041766005486263315965652316529609320561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82974932041766005486263315965652316529609320561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28998255990453886570284900457837260351601 : Int) * 82974932041766005486263315965652316529609320561 = (28998255990453886570284900457837260351601 : Int) * 82974932041766005486263315965652316529609320561 := rfl
  have hBridge19 : (q11EdgeS001G007082F01LogP1 * (q11EdgeS001G007082F01LogY ^ 2)) = q11EdgeS001G007082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F01LogY ^ 2) 1 q11EdgeS001G007082F01LogP1 q11EdgeS001G007082F01LogP2 q11EdgeS001G007082F01LogP1_exact hBridge19
theorem q11EdgeS001G007082F01LogP3_exact : (q11EdgeS001G007082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G007082F01LogP3 := by
  have hBridge1 : q11EdgeS001G007082F01LogP3 = N3.frac (4938076561630690242032792780506608666698041467944907092987401) (23901235887787376973271645005727026144297120584628465976180119806348809) := rfl
  have hBridge2 : q11EdgeS001G007082F01LogP2 = N3.frac (28998255990453886570284900457837260351601) (82974932041766005486263315965652316529609320561) := rfl
  have hBridge3 : q11EdgeS001G007082F01LogY = N3.frac (-13049472901) (536706340987) := rfl
  have hInt4 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13049472901 : Int) * (-13049472901 : Int) * (288053696455653916134169 : Int) = (170288742993933355801 : Int) * 536706340987 * 536706340987 := rfl
  have hBridge8 : (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) = N3.frac (170288742993933355801) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F01LogY ^ 2) = (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) := pow_two q11EdgeS001G007082F01LogY
  have hBridge10 : (q11EdgeS001G007082F01LogY ^ 2) = N3.frac (170288742993933355801) (288053696455653916134169) := hBridge9.trans hBridge8
  have hInt11 : (82974932041766005486263315965652316529609320561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23901235887787376973271645005727026144297120584628465976180119806348809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28998255990453886570284900457837260351601 : Int) * (170288742993933355801 : Int) * (23901235887787376973271645005727026144297120584628465976180119806348809 : Int) = (4938076561630690242032792780506608666698041467944907092987401 : Int) * 82974932041766005486263315965652316529609320561 * 288053696455653916134169 := rfl
  have hBridge15 : (q11EdgeS001G007082F01LogP2 * (q11EdgeS001G007082F01LogY ^ 2)) = N3.frac (4938076561630690242032792780506608666698041467944907092987401) (23901235887787376973271645005727026144297120584628465976180119806348809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23901235887787376973271645005727026144297120584628465976180119806348809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23901235887787376973271645005727026144297120584628465976180119806348809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4938076561630690242032792780506608666698041467944907092987401 : Int) * 23901235887787376973271645005727026144297120584628465976180119806348809 = (4938076561630690242032792780506608666698041467944907092987401 : Int) * 23901235887787376973271645005727026144297120584628465976180119806348809 := rfl
  have hBridge19 : (q11EdgeS001G007082F01LogP2 * (q11EdgeS001G007082F01LogY ^ 2)) = q11EdgeS001G007082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F01LogY ^ 2) 2 q11EdgeS001G007082F01LogP2 q11EdgeS001G007082F01LogP3 q11EdgeS001G007082F01LogP2_exact hBridge19
theorem q11EdgeS001G007082F01LogP4_exact : (q11EdgeS001G007082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G007082F01LogP4 := by
  have hBridge1 : q11EdgeS001G007082F01LogP4 = N3.frac (840898850487894718011295354434751144755285944389226224360439216059677030143263201) (6884839347335686932013050366967608007701660135016663843913301770779829660318170977084057354721) := rfl
  have hBridge2 : q11EdgeS001G007082F01LogP3 = N3.frac (4938076561630690242032792780506608666698041467944907092987401) (23901235887787376973271645005727026144297120584628465976180119806348809) := rfl
  have hBridge3 : q11EdgeS001G007082F01LogY = N3.frac (-13049472901) (536706340987) := rfl
  have hInt4 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13049472901 : Int) * (-13049472901 : Int) * (288053696455653916134169 : Int) = (170288742993933355801 : Int) * 536706340987 * 536706340987 := rfl
  have hBridge8 : (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) = N3.frac (170288742993933355801) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F01LogY ^ 2) = (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) := pow_two q11EdgeS001G007082F01LogY
  have hBridge10 : (q11EdgeS001G007082F01LogY ^ 2) = N3.frac (170288742993933355801) (288053696455653916134169) := hBridge9.trans hBridge8
  have hInt11 : (23901235887787376973271645005727026144297120584628465976180119806348809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6884839347335686932013050366967608007701660135016663843913301770779829660318170977084057354721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4938076561630690242032792780506608666698041467944907092987401 : Int) * (170288742993933355801 : Int) * (6884839347335686932013050366967608007701660135016663843913301770779829660318170977084057354721 : Int) = (840898850487894718011295354434751144755285944389226224360439216059677030143263201 : Int) * 23901235887787376973271645005727026144297120584628465976180119806348809 * 288053696455653916134169 := rfl
  have hBridge15 : (q11EdgeS001G007082F01LogP3 * (q11EdgeS001G007082F01LogY ^ 2)) = N3.frac (840898850487894718011295354434751144755285944389226224360439216059677030143263201) (6884839347335686932013050366967608007701660135016663843913301770779829660318170977084057354721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6884839347335686932013050366967608007701660135016663843913301770779829660318170977084057354721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6884839347335686932013050366967608007701660135016663843913301770779829660318170977084057354721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (840898850487894718011295354434751144755285944389226224360439216059677030143263201 : Int) * 6884839347335686932013050366967608007701660135016663843913301770779829660318170977084057354721 = (840898850487894718011295354434751144755285944389226224360439216059677030143263201 : Int) * 6884839347335686932013050366967608007701660135016663843913301770779829660318170977084057354721 := rfl
  have hBridge19 : (q11EdgeS001G007082F01LogP3 * (q11EdgeS001G007082F01LogY ^ 2)) = q11EdgeS001G007082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F01LogY ^ 2) 3 q11EdgeS001G007082F01LogP3 q11EdgeS001G007082F01LogP4 q11EdgeS001G007082F01LogP3_exact hBridge19
theorem q11EdgeS001G007082F01LogP5_exact : (q11EdgeS001G007082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G007082F01LogP5 := by
  have hBridge1 : q11EdgeS001G007082F01LogP5 = N3.frac (143195608234627094113224790897687282179731454119270971739860037158592883393868853123714167162723179001) (1983203423503376384033381805953629741692946255775305640835549323026234223524641229729677401064492775487615628661561849) := rfl
  have hBridge2 : q11EdgeS001G007082F01LogP4 = N3.frac (840898850487894718011295354434751144755285944389226224360439216059677030143263201) (6884839347335686932013050366967608007701660135016663843913301770779829660318170977084057354721) := rfl
  have hBridge3 : q11EdgeS001G007082F01LogY = N3.frac (-13049472901) (536706340987) := rfl
  have hInt4 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13049472901 : Int) * (-13049472901 : Int) * (288053696455653916134169 : Int) = (170288742993933355801 : Int) * 536706340987 * 536706340987 := rfl
  have hBridge8 : (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) = N3.frac (170288742993933355801) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F01LogY ^ 2) = (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) := pow_two q11EdgeS001G007082F01LogY
  have hBridge10 : (q11EdgeS001G007082F01LogY ^ 2) = N3.frac (170288742993933355801) (288053696455653916134169) := hBridge9.trans hBridge8
  have hInt11 : (6884839347335686932013050366967608007701660135016663843913301770779829660318170977084057354721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1983203423503376384033381805953629741692946255775305640835549323026234223524641229729677401064492775487615628661561849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (840898850487894718011295354434751144755285944389226224360439216059677030143263201 : Int) * (170288742993933355801 : Int) * (1983203423503376384033381805953629741692946255775305640835549323026234223524641229729677401064492775487615628661561849 : Int) = (143195608234627094113224790897687282179731454119270971739860037158592883393868853123714167162723179001 : Int) * 6884839347335686932013050366967608007701660135016663843913301770779829660318170977084057354721 * 288053696455653916134169 := rfl
  have hBridge15 : (q11EdgeS001G007082F01LogP4 * (q11EdgeS001G007082F01LogY ^ 2)) = N3.frac (143195608234627094113224790897687282179731454119270971739860037158592883393868853123714167162723179001) (1983203423503376384033381805953629741692946255775305640835549323026234223524641229729677401064492775487615628661561849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1983203423503376384033381805953629741692946255775305640835549323026234223524641229729677401064492775487615628661561849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1983203423503376384033381805953629741692946255775305640835549323026234223524641229729677401064492775487615628661561849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143195608234627094113224790897687282179731454119270971739860037158592883393868853123714167162723179001 : Int) * 1983203423503376384033381805953629741692946255775305640835549323026234223524641229729677401064492775487615628661561849 = (143195608234627094113224790897687282179731454119270971739860037158592883393868853123714167162723179001 : Int) * 1983203423503376384033381805953629741692946255775305640835549323026234223524641229729677401064492775487615628661561849 := rfl
  have hBridge19 : (q11EdgeS001G007082F01LogP4 * (q11EdgeS001G007082F01LogY ^ 2)) = q11EdgeS001G007082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F01LogY ^ 2) 4 q11EdgeS001G007082F01LogP4 q11EdgeS001G007082F01LogP5 q11EdgeS001G007082F01LogP4_exact hBridge19
theorem q11EdgeS001G007082F01LogP6_exact : (q11EdgeS001G007082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G007082F01LogP6 := by
  have hBridge1 : q11EdgeS001G007082F01LogP6 = N3.frac (24384600128526380124264872226974786662590326846581081952458778828855358930387398946244811107462243027492434880070744734801) (571269076963655242309935325318852652385476775844890115207085048222729216621280465100947574621762196707845672991389225633884300454943775718481) := rfl
  have hBridge2 : q11EdgeS001G007082F01LogP5 = N3.frac (143195608234627094113224790897687282179731454119270971739860037158592883393868853123714167162723179001) (1983203423503376384033381805953629741692946255775305640835549323026234223524641229729677401064492775487615628661561849) := rfl
  have hBridge3 : q11EdgeS001G007082F01LogY = N3.frac (-13049472901) (536706340987) := rfl
  have hInt4 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13049472901 : Int) * (-13049472901 : Int) * (288053696455653916134169 : Int) = (170288742993933355801 : Int) * 536706340987 * 536706340987 := rfl
  have hBridge8 : (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) = N3.frac (170288742993933355801) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F01LogY ^ 2) = (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) := pow_two q11EdgeS001G007082F01LogY
  have hBridge10 : (q11EdgeS001G007082F01LogY ^ 2) = N3.frac (170288742993933355801) (288053696455653916134169) := hBridge9.trans hBridge8
  have hInt11 : (1983203423503376384033381805953629741692946255775305640835549323026234223524641229729677401064492775487615628661561849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (571269076963655242309935325318852652385476775844890115207085048222729216621280465100947574621762196707845672991389225633884300454943775718481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143195608234627094113224790897687282179731454119270971739860037158592883393868853123714167162723179001 : Int) * (170288742993933355801 : Int) * (571269076963655242309935325318852652385476775844890115207085048222729216621280465100947574621762196707845672991389225633884300454943775718481 : Int) = (24384600128526380124264872226974786662590326846581081952458778828855358930387398946244811107462243027492434880070744734801 : Int) * 1983203423503376384033381805953629741692946255775305640835549323026234223524641229729677401064492775487615628661561849 * 288053696455653916134169 := rfl
  have hBridge15 : (q11EdgeS001G007082F01LogP5 * (q11EdgeS001G007082F01LogY ^ 2)) = N3.frac (24384600128526380124264872226974786662590326846581081952458778828855358930387398946244811107462243027492434880070744734801) (571269076963655242309935325318852652385476775844890115207085048222729216621280465100947574621762196707845672991389225633884300454943775718481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (571269076963655242309935325318852652385476775844890115207085048222729216621280465100947574621762196707845672991389225633884300454943775718481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (571269076963655242309935325318852652385476775844890115207085048222729216621280465100947574621762196707845672991389225633884300454943775718481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24384600128526380124264872226974786662590326846581081952458778828855358930387398946244811107462243027492434880070744734801 : Int) * 571269076963655242309935325318852652385476775844890115207085048222729216621280465100947574621762196707845672991389225633884300454943775718481 = (24384600128526380124264872226974786662590326846581081952458778828855358930387398946244811107462243027492434880070744734801 : Int) * 571269076963655242309935325318852652385476775844890115207085048222729216621280465100947574621762196707845672991389225633884300454943775718481 := rfl
  have hBridge19 : (q11EdgeS001G007082F01LogP5 * (q11EdgeS001G007082F01LogY ^ 2)) = q11EdgeS001G007082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F01LogY ^ 2) 5 q11EdgeS001G007082F01LogP5 q11EdgeS001G007082F01LogP6 q11EdgeS001G007082F01LogP5_exact hBridge19
def q11EdgeS001G007082F01LogPositive : QI := ⟨((187188498045 : Rat) / 68719476736), ((1497507984361 : Rat) / 549755813888)⟩
theorem q11EdgeS001G007082F01LogPositive_exact : logPos q11EdgeS001G007082F01LogArgument q11EdgeS001G007082F01LogK = q11EdgeS001G007082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G007082F01LogArgument q11EdgeS001G007082F01LogK q11EdgeS001G007082F01LogDown q11EdgeS001G007082F01LogUp q11EdgeS001G007082F01LogY q11EdgeS001G007082F01LogH0 q11EdgeS001G007082F01LogP6 q11EdgeS001G007082F01LogPositive
    q11EdgeS001G007082F01LogDown_exact q11EdgeS001G007082F01LogUp_exact q11EdgeS001G007082F01LogY_exact q11EdgeS001G007082F01LogH0_exact q11EdgeS001G007082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F01LogDown = N3.frac (261828434043) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G007082F01LogUp = N3.frac (1047313736173) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G007082F01LogY = N3.frac (-13049472901) (536706340987) := rfl
  have hBridge7 : q11EdgeS001G007082F01LogH0 = N3.frac (6873154477243452485503343693961538243538998854141250947046155380142230457237879617252172763957050531142347043995144701452) (6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785) := rfl
  have hBridge8 : q11EdgeS001G007082F01LogP6 = N3.frac (24384600128526380124264872226974786662590326846581081952458778828855358930387398946244811107462243027492434880070744734801) (571269076963655242309935325318852652385476775844890115207085048222729216621280465100947574621762196707845672991389225633884300454943775718481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (261828434043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261828434042 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G007082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (536706340987 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536706340986 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13049472901 : Int) * 1 < (0 : Int) * 536706340987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13049472900 rfl
  have hBridge16 : q11EdgeS001G007082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G007082F01LogY) = N3.frac (13049472901) (536706340987) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13049472901) (536706340987))
  have hInt18 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3688138560164712523651862658051395474513958033283653161879146091915067638054294370391068610235573690614823041364358254077616270196795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13049472901 : Int) * (6873154477243452485503343693961538243538998854141250947046155380142230457237879617252172763957050531142347043995144701452 : Int) * (3688138560164712523651862658051395474513958033283653161879146091915067638054294370391068610235573690614823041364358254077616270196795 : Int) = (-89691043095175254389256978879240330645337303883786305859719390629401389877422549376032480566627800434029714324152095557171609352252 : Int) * 536706340987 * 6871799862439199170675667957629327054966058776261434045495178404285901584512881861013332194688467467064588153312311806785 := rfl
  have hBridge22 : (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogH0) = N3.frac (-89691043095175254389256978879240330645337303883786305859719390629401389877422549376032480566627800434029714324152095557171609352252) (3688138560164712523651862658051395474513958033283653161879146091915067638054294370391068610235573690614823041364358254077616270196795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3688138560164712523651862658051395474513958033283653161879146091915067638054294370391068610235573690614823041364358254077616270196795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3688138560164712523651862658051395474513958033283653161879146091915067638054294370391068610235573690614823041364358254077616270196795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-89691043095175254389256978879240330645337303883786305859719390629401389877422549376032480566627800434029714324152095557171609352252 : Int) * (3688138560164712523651862658051395474513958033283653161879146091915067638054294370391068610235573690614823041364358254077616270196795 : Int) = (-179382086190350508778513957758480661290674607767572611719438781258802779754845098752064961133255600868059428648304191114343218704504 : Int) * 1 * 3688138560164712523651862658051395474513958033283653161879146091915067638054294370391068610235573690614823041364358254077616270196795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogH0)) = N3.frac (-179382086190350508778513957758480661290674607767572611719438781258802779754845098752064961133255600868059428648304191114343218704504) (3688138560164712523651862658051395474513958033283653161879146091915067638054294370391068610235573690614823041364358254077616270196795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (571269076963655242309935325318852652385476775844890115207085048222729216621280465100947574621762196707845672991389225633884300454943775718481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (306603736016184297085106258248496906150809077423176959193879502009737445259708341343031122361758129097107188586689042047897388581277013320676314503680747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13049472901 : Int) * (24384600128526380124264872226974786662590326846581081952458778828855358930387398946244811107462243027492434880070744734801 : Int) * (306603736016184297085106258248496906150809077423176959193879502009737445259708341343031122361758129097107188586689042047897388581277013320676314503680747 : Int) = (318206178578926114495219462672134999763728700649192613437871004646700523210718707980897618258692339267938726949990368379674081127701 : Int) * 536706340987 * 571269076963655242309935325318852652385476775844890115207085048222729216621280465100947574621762196707845672991389225633884300454943775718481 := rfl
  have hBridge32 : ((-q11EdgeS001G007082F01LogY) * q11EdgeS001G007082F01LogP6) = N3.frac (318206178578926114495219462672134999763728700649192613437871004646700523210718707980897618258692339267938726949990368379674081127701) (306603736016184297085106258248496906150809077423176959193879502009737445259708341343031122361758129097107188586689042047897388581277013320676314503680747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (536706340987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13049472901 : Int) * (-13049472901 : Int) * (288053696455653916134169 : Int) = (170288742993933355801 : Int) * 536706340987 * 536706340987 := rfl
  have hBridge37 : (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) = N3.frac (170288742993933355801) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G007082F01LogY ^ 2) = (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogY) := pow_two q11EdgeS001G007082F01LogY
  have hBridge39 : (q11EdgeS001G007082F01LogY ^ 2) = N3.frac (170288742993933355801) (288053696455653916134169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 288053696455653916134169 - (170288742993933355801 : Int) * 1) * (288053696455653916134169 : Int) = (287883407712659982778368 : Int) * 1 * 288053696455653916134169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G007082F01LogY ^ 2)) = N3.frac (287883407712659982778368) (288053696455653916134169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (306603736016184297085106258248496906150809077423176959193879502009737445259708341343031122361758129097107188586689042047897388581277013320676314503680747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (288053696455653916134169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (306422481043775089539880312506525161347963230892024488630088094915212326298303823395499007852241649603914411536839758314811891531337416540203775514640384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (287883407712659982778368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (318206178578926114495219462672134999763728700649192613437871004646700523210718707980897618258692339267938726949990368379674081127701 : Int) * 288053696455653916134169 * (306422481043775089539880312506525161347963230892024488630088094915212326298303823395499007852241649603914411536839758314811891531337416540203775514640384 : Int) = (318206178578926114495219462672134999763728700649192613437871004646700523210718707980897618258692339267938726949990368379674081127701 : Int) * 306603736016184297085106258248496906150809077423176959193879502009737445259708341343031122361758129097107188586689042047897388581277013320676314503680747 * (287883407712659982778368 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G007082F01LogY) * q11EdgeS001G007082F01LogP6) / ((1 : Rat) - (q11EdgeS001G007082F01LogY ^ 2))) = N3.frac (318206178578926114495219462672134999763728700649192613437871004646700523210718707980897618258692339267938726949990368379674081127701) (306422481043775089539880312506525161347963230892024488630088094915212326298303823395499007852241649603914411536839758314811891531337416540203775514640384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (306422481043775089539880312506525161347963230892024488630088094915212326298303823395499007852241649603914411536839758314811891531337416540203775514640384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (153211240521887544769940156253262580673981615446012244315044047457606163149151911697749503926120824801957205768419879157405945765668708270101887757320192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (318206178578926114495219462672134999763728700649192613437871004646700523210718707980897618258692339267938726949990368379674081127701 : Int) * (153211240521887544769940156253262580673981615446012244315044047457606163149151911697749503926120824801957205768419879157405945765668708270101887757320192 : Int) = (318206178578926114495219462672134999763728700649192613437871004646700523210718707980897618258692339267938726949990368379674081127701 : Int) * 1 * 306422481043775089539880312506525161347963230892024488630088094915212326298303823395499007852241649603914411536839758314811891531337416540203775514640384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G007082F01LogY) * q11EdgeS001G007082F01LogP6) / ((1 : Rat) - (q11EdgeS001G007082F01LogY ^ 2)))) = N3.frac (318206178578926114495219462672134999763728700649192613437871004646700523210718707980897618258692339267938726949990368379674081127701) (153211240521887544769940156253262580673981615446012244315044047457606163149151911697749503926120824801957205768419879157405945765668708270101887757320192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G007082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G007082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G007082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G007082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1047313736173 : Int) * 274877906944 - (261828434043 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G007082F01LogUp - q11EdgeS001G007082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047313736172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (261828434043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1047313736172 : Int) = (1 : Int) * 1099511627776 * (261828434043 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G007082F01LogUp - q11EdgeS001G007082F01LogDown) / q11EdgeS001G007082F01LogDown) = N3.frac (1) (1047313736172) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3688138560164712523651862658051395474513958033283653161879146091915067638054294370391068610235573690614823041364358254077616270196795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (153211240521887544769940156253262580673981615446012244315044047457606163149151911697749503926120824801957205768419879157405945765668708270101887757320192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5362393418266064066947905468864190323589356540610428551026541661016215710220316909421232637414228868068502201894695770509208101798404789453566071506206720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-179382086190350508778513957758480661290674607767572611719438781258802779754845098752064961133255600868059428648304191114343218704504 : Int) * 153211240521887544769940156253262580673981615446012244315044047457606163149151911697749503926120824801957205768419879157405945765668708270101887757320192 - (318206178578926114495219462672134999763728700649192613437871004646700523210718707980897618258692339267938726949990368379674081127701 : Int) * 3688138560164712523651862658051395474513958033283653161879146091915067638054294370391068610235573690614823041364358254077616270196795) * (5362393418266064066947905468864190323589356540610428551026541661016215710220316909421232637414228868068502201894695770509208101798404789453566071506206720 : Int) = (-260813768965071663882374208069266655703263813051256066853727147084388824893213785357006153958932280381518495331718512895977264009887908237687514129951199 : Int) * 3688138560164712523651862658051395474513958033283653161879146091915067638054294370391068610235573690614823041364358254077616270196795 * 153211240521887544769940156253262580673981615446012244315044047457606163149151911697749503926120824801957205768419879157405945765668708270101887757320192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082F01LogY) * q11EdgeS001G007082F01LogP6) / ((1 : Rat) - (q11EdgeS001G007082F01LogY ^ 2))))) = N3.frac (-260813768965071663882374208069266655703263813051256066853727147084388824893213785357006153958932280381518495331718512895977264009887908237687514129951199) (5362393418266064066947905468864190323589356540610428551026541661016215710220316909421232637414228868068502201894695770509208101798404789453566071506206720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G007082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5362393418266064066947905468864190323589356540610428551026541661016215710220316909421232637414228868068502201894695770509208101798404789453566071506206720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (511397687746626288122931048284930260046897558270495276549009481526967593214065257017253173581526648337221355618924691248818216495361784882885558272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-260813768965071663882374208069266655703263813051256066853727147084388824893213785357006153958932280381518495331718512895977264009887908237687514129951199 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 5362393418266064066947905468864190323589356540610428551026541661016215710220316909421232637414228868068502201894695770509208101798404789453566071506206720) * (511397687746626288122931048284930260046897558270495276549009481526967593214065257017253173581526648337221355618924691248818216495361784882885558272000000000000000000000 : Int) = (1393022322343086976448194074337144848799384888141357274704796147070440861108693096407365057885578702250421172547622886144280117287103647406754375024150670234163539530321 : Int) * 5362393418266064066947905468864190323589356540610428551026541661016215710220316909421232637414228868068502201894695770509208101798404789453566071506206720 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082F01LogY) * q11EdgeS001G007082F01LogP6) / ((1 : Rat) - (q11EdgeS001G007082F01LogY ^ 2))))) + ((q11EdgeS001G007082F01LogK : Rat) * L2.lo)) = N3.frac (1393022322343086976448194074337144848799384888141357274704796147070440861108693096407365057885578702250421172547622886144280117287103647406754375024150670234163539530321) (511397687746626288122931048284930260046897558270495276549009481526967593214065257017253173581526648337221355618924691248818216495361784882885558272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3688138560164712523651862658051395474513958033283653161879146091915067638054294370391068610235573690614823041364358254077616270196795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (153211240521887544769940156253262580673981615446012244315044047457606163149151911697749503926120824801957205768419879157405945765668708270101887757320192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5362393418266064066947905468864190323589356540610428551026541661016215710220316909421232637414228868068502201894695770509208101798404789453566071506206720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-179382086190350508778513957758480661290674607767572611719438781258802779754845098752064961133255600868059428648304191114343218704504 : Int) * 153211240521887544769940156253262580673981615446012244315044047457606163149151911697749503926120824801957205768419879157405945765668708270101887757320192 + (318206178578926114495219462672134999763728700649192613437871004646700523210718707980897618258692339267938726949990368379674081127701 : Int) * 3688138560164712523651862658051395474513958033283653161879146091915067638054294370391068610235573690614823041364358254077616270196795) * (5362393418266064066947905468864190323589356540610428551026541661016215710220316909421232637414228868068502201894695770509208101798404789453566071506206720 : Int) = (-260813768965071663860099775568741827688598450664206616870266138038945341952562815031737117334181970822855662053610049147221553123388582451110328451012129 : Int) * 3688138560164712523651862658051395474513958033283653161879146091915067638054294370391068610235573690614823041364358254077616270196795 * 153211240521887544769940156253262580673981615446012244315044047457606163149151911697749503926120824801957205768419879157405945765668708270101887757320192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082F01LogY) * q11EdgeS001G007082F01LogP6) / ((1 : Rat) - (q11EdgeS001G007082F01LogY ^ 2))))) = N3.frac (-260813768965071663860099775568741827688598450664206616870266138038945341952562815031737117334181970822855662053610049147221553123388582451110328451012129) (5362393418266064066947905468864190323589356540610428551026541661016215710220316909421232637414228868068502201894695770509208101798404789453566071506206720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5362393418266064066947905468864190323589356540610428551026541661016215710220316909421232637414228868068502201894695770509208101798404789453566071506206720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047313736172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (198607163639483854331403906254229271244050242244830687075057098556156137415567292941527134719045513632166748218322065574415114881422399609391335981711360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-260813768965071663860099775568741827688598450664206616870266138038945341952562815031737117334181970822855662053610049147221553123388582451110328451012129 : Int) * 1047313736172 + (1 : Int) * 5362393418266064066947905468864190323589356540610428551026541661016215710220316909421232637414228868068502201894695770509208101798404789453566071506206720) * (198607163639483854331403906254229271244050242244830687075057098556156137415567292941527134719045513632166748218322065574415114881422399609391335981711360 : Int) = (-9659769220738945311702622814856340026107439815544354594165849244879122786939735529988663492518535539953678947955015667235070779548880286503432483487347 : Int) * 5362393418266064066947905468864190323589356540610428551026541661016215710220316909421232637414228868068502201894695770509208101798404789453566071506206720 * 1047313736172 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082F01LogY) * q11EdgeS001G007082F01LogP6) / ((1 : Rat) - (q11EdgeS001G007082F01LogY ^ 2))))) + ((q11EdgeS001G007082F01LogUp - q11EdgeS001G007082F01LogDown) / q11EdgeS001G007082F01LogDown)) = N3.frac (-9659769220738945311702622814856340026107439815544354594165849244879122786939735529988663492518535539953678947955015667235070779548880286503432483487347) (198607163639483854331403906254229271244050242244830687075057098556156137415567292941527134719045513632166748218322065574415114881422399609391335981711360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G007082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (198607163639483854331403906254229271244050242244830687075057098556156137415567292941527134719045513632166748218322065574415114881422399609391335981711360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18940655101726899560108557343886305927662872528536862094407758575072873822743157667305673095612098086563753911812025601808082092420806847514279936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9659769220738945311702622814856340026107439815544354594165849244879122786939735529988663492518535539953678947955015667235070779548880286503432483487347 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 198607163639483854331403906254229271244050242244830687075057098556156137415567292941527134719045513632166748218322065574415114881422399609391335981711360) * (18940655101726899560108557343886305927662872528536862094407758575072873822743157667305673095612098086563753911812025601808082092420806847514279936000000000000000000000 : Int) = (51593419346058343373931844014283179180755589254111303085447840834513205731812359899153071268844953541755077250938246550274428771739772038692829078872908772618318277117 : Int) * 198607163639483854331403906254229271244050242244830687075057098556156137415567292941527134719045513632166748218322065574415114881422399609391335981711360 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082F01LogY) * q11EdgeS001G007082F01LogP6) / ((1 : Rat) - (q11EdgeS001G007082F01LogY ^ 2))))) + ((q11EdgeS001G007082F01LogUp - q11EdgeS001G007082F01LogDown) / q11EdgeS001G007082F01LogDown)) + ((q11EdgeS001G007082F01LogK : Rat) * L2.hi)) = N3.frac (51593419346058343373931844014283179180755589254111303085447840834513205731812359899153071268844953541755077250938246550274428771739772038692829078872908772618318277117) (18940655101726899560108557343886305927662872528536862094407758575072873822743157667305673095612098086563753911812025601808082092420806847514279936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (511397687746626288122931048284930260046897558270495276549009481526967593214065257017253173581526648337221355618924691248818216495361784882885558272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995015968720 : Int) * 511397687746626288122931048284930260046897558270495276549009481526967593214065257017253173581526648337221355618924691248818216495361784882885558272000000000000000000000 ≤ (1393022322343086976448194074337144848799384888141357274704796147070440861108693096407365057885578702250421172547622886144280117287103647406754375024150670234163539530321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121329580981877585136183551704674513729357809033670667717733937491724420051360963066757100920422177326055098582350918016868954743522002901373489206544434772965217796096 rfl
  have hInt115 : (1393022322343086976448194074337144848799384888141357274704796147070440861108693096407365057885578702250421172547622886144280117287103647406754375024150670234163539530321 : Int) * 1099511627776 < ((2995015968720 : Int)+1) * 511397687746626288122931048284930260046897558270495276549009481526967593214065257017253173581526648337221355618924691248818216495361784882885558272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390068106764748702986747496580255746317539749236824608831275544035243173162704293950496072661104471011166257036573773231949261751839781981512069065455565227034782203903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082F01LogY) * q11EdgeS001G007082F01LogP6) / ((1 : Rat) - (q11EdgeS001G007082F01LogY ^ 2))))) + ((q11EdgeS001G007082F01LogK : Rat) * L2.lo))) = N3.frac (2995015968720) 1099511627776 := root129_rdn_cert (2995015968720 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18940655101726899560108557343886305927662872528536862094407758575072873822743157667305673095612098086563753911812025601808082092420806847514279936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995015968722 : Int)-1) * 18940655101726899560108557343886305927662872528536862094407758575072873822743157667305673095612098086563753911812025601808082092420806847514279936000000000000000000000 < (51593419346058343373931844014283179180755589254111303085447840834513205731812359899153071268844953541755077250938246550274428771739772038692829078872908772618318277117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5437686535346016204397260023469356836603813321008688399999279360480336793801458123837778881209435779791625490967801165369629357911302370284734153517386428564522401791 rfl
  have hInt119 : (51593419346058343373931844014283179180755589254111303085447840834513205731812359899153071268844953541755077250938246550274428771739772038692829078872908772618318277117 : Int) * 1099511627776 ≤ (2995015968722 : Int) * 18940655101726899560108557343886305927662872528536862094407758575072873822743157667305673095612098086563753911812025601808082092420806847514279936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13502968566380883355711297320416949091059059207528173694408479214592537028941699543467894214402662306772128420844224436438452734509504477229545782482613571435477598208 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082F01LogY) * q11EdgeS001G007082F01LogP6) / ((1 : Rat) - (q11EdgeS001G007082F01LogY ^ 2))))) + ((q11EdgeS001G007082F01LogUp - q11EdgeS001G007082F01LogDown) / q11EdgeS001G007082F01LogDown)) + ((q11EdgeS001G007082F01LogK : Rat) * L2.hi))) = N3.frac (2995015968722) 1099511627776 := root129_rup_cert (2995015968722 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G007082F01LogPositive.lo = N3.frac (187188498045) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G007082F01LogPositive.hi = N3.frac (1497507984361) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995015968720 : Int) * 68719476736 = (187188498045 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082F01LogY) * q11EdgeS001G007082F01LogP6) / ((1 : Rat) - (q11EdgeS001G007082F01LogY ^ 2))))) + ((q11EdgeS001G007082F01LogK : Rat) * L2.lo))) = q11EdgeS001G007082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995015968722 : Int) * 549755813888 = (1497507984361 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G007082F01LogY * q11EdgeS001G007082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082F01LogY) * q11EdgeS001G007082F01LogP6) / ((1 : Rat) - (q11EdgeS001G007082F01LogY ^ 2))))) + ((q11EdgeS001G007082F01LogUp - q11EdgeS001G007082F01LogDown) / q11EdgeS001G007082F01LogDown)) + ((q11EdgeS001G007082F01LogK : Rat) * L2.hi))) = q11EdgeS001G007082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G007082F01LogValue : QI := ⟨((187188498045 : Rat) / 68719476736), ((1497507984361 : Rat) / 549755813888)⟩
theorem q11EdgeS001G007082F01LogValue_exact : logI q11EdgeS001G007082F01LogArgument = q11EdgeS001G007082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G007082F01LogArgument q11EdgeS001G007082F01LogK q11EdgeS001G007082F01LogPositive q11EdgeS001G007082F01LogValue q11EdgeS001G007082F01LogK_exact q11EdgeS001G007082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F01LogArgument = N3.frac (382023511527684902026830917602098703542617081) (25066467579220602928519400240028702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25066467579220602928519400240028702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25066467579220602928519400240028702024999999 rfl
  have hInt7 : (0 : Int) * 25066467579220602928519400240028702025000000 < (382023511527684902026830917602098703542617081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382023511527684902026830917602098703542617080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G007082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082F01LogPositive.lo = N3.frac (187188498045) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G007082F01LogPositive.hi = N3.frac (1497507984361) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G007082F01LogValue.lo = N3.frac (187188498045) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G007082F01LogValue.hi = N3.frac (1497507984361) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187188498045 : Int) * 68719476736 = (187188498045 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G007082F01LogPositive.lo = q11EdgeS001G007082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1497507984361 : Int) * 549755813888 = (1497507984361 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G007082F01LogPositive.hi = q11EdgeS001G007082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G007082F01AtanMagnitude : Rat := ((19540965838423236131509 : Rat) / 417331557950000000000)
def q11EdgeS001G007082F01AtanReduced : Rat := ((417331557950000000000 : Rat) / 19540965838423236131509)
def q11EdgeS001G007082F01AtanRatio : Rat := ((417331557950000000000 : Rat) / 19540965838423236131509)
def q11EdgeS001G007082F01AtanDown : Rat := ((23481996969 : Rat) / 1099511627776)
def q11EdgeS001G007082F01AtanUp : Rat := ((11740998485 : Rat) / 549755813888)
def q11EdgeS001G007082F01AtanIndex : Nat := 0
theorem q11EdgeS001G007082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G007082F01AtanArgument = q11EdgeS001G007082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G007082F01AtanArgument = N3.frac (19540965838423236131509) (417331557950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (0 : Int) * 417331557950000000000 ≤ (19540965838423236131509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19540965838423236131509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G007082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G007082F01AtanMagnitude = N3.frac (19540965838423236131509) (417331557950000000000) := rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19540965838423236131509 : Int) * 417331557950000000000 = (19540965838423236131509 : Int) * 417331557950000000000 := rfl
  have hBridge11 : q11EdgeS001G007082F01AtanArgument = q11EdgeS001G007082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G007082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G007082F01AtanMagnitude = q11EdgeS001G007082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G007082F01AtanMagnitude = N3.frac (19540965838423236131509) (417331557950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (1 : Int) * 417331557950000000000 < (19540965838423236131509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19123634280473236131508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G007082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19540965838423236131509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19540965838423236131509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 417331557950000000000 * (19540965838423236131509 : Int) = (417331557950000000000 : Int) * 1 * (19540965838423236131509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G007082F01AtanMagnitude) = N3.frac (417331557950000000000) (19540965838423236131509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G007082F01AtanReduced = N3.frac (417331557950000000000) (19540965838423236131509) := rfl
  have hInt14 : (19540965838423236131509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19540965838423236131509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (417331557950000000000 : Int) * 19540965838423236131509 = (417331557950000000000 : Int) * 19540965838423236131509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G007082F01AtanMagnitude) = q11EdgeS001G007082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G007082F01AtanIndex_exact : atIdx q11EdgeS001G007082F01AtanReduced = q11EdgeS001G007082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G007082F01AtanReduced = N3.frac (417331557950000000000) (19540965838423236131509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19540965838423236131509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19540965838423236131508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (417331557950000000000 : Int) * 8 < (1 : Int) * 19540965838423236131509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16202313374823236131508 rfl
  have hBridge13 : q11EdgeS001G007082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G007082F01AtanIndex]
theorem q11EdgeS001G007082F01AtanRatio_exact : (q11EdgeS001G007082F01AtanReduced - (q11EdgeS001G007082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G007082F01AtanReduced * ((q11EdgeS001G007082F01AtanIndex : Rat) / 4)) = q11EdgeS001G007082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G007082F01AtanReduced = N3.frac (417331557950000000000) (19540965838423236131509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G007082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G007082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G007082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G007082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19540965838423236131509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19540965838423236131509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((417331557950000000000 : Int) * 1 - (0 : Int) * 19540965838423236131509) * (19540965838423236131509 : Int) = (417331557950000000000 : Int) * 19540965838423236131509 * 1 := rfl
  have hBridge16 : (q11EdgeS001G007082F01AtanReduced - ((q11EdgeS001G007082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (417331557950000000000) (19540965838423236131509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19540965838423236131509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (417331557950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19540965838423236131509 * 1 := rfl
  have hBridge22 : (q11EdgeS001G007082F01AtanReduced * ((q11EdgeS001G007082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G007082F01AtanReduced * ((q11EdgeS001G007082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19540965838423236131509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19540965838423236131509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (417331557950000000000 : Int) * 1 * (19540965838423236131509 : Int) = (417331557950000000000 : Int) * 19540965838423236131509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082F01AtanReduced - ((q11EdgeS001G007082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082F01AtanReduced * ((q11EdgeS001G007082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (417331557950000000000) (19540965838423236131509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G007082F01AtanRatio = N3.frac (417331557950000000000) (19540965838423236131509) := rfl
  have hInt35 : (19540965838423236131509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19540965838423236131509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (417331557950000000000 : Int) * 19540965838423236131509 = (417331557950000000000 : Int) * 19540965838423236131509 := rfl
  have hBridge38 : ((q11EdgeS001G007082F01AtanReduced - ((q11EdgeS001G007082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082F01AtanReduced * ((q11EdgeS001G007082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G007082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G007082F01AtanDown_exact : rdn q11EdgeS001G007082F01AtanRatio = q11EdgeS001G007082F01AtanDown := by
  have hBridge1 : q11EdgeS001G007082F01AtanRatio = N3.frac (417331557950000000000) (19540965838423236131509) := rfl
  have hInt2 : 0 < (19540965838423236131509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23481996969 : Int) * 19540965838423236131509 ≤ (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14711599039934376603779 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 < ((23481996969 : Int)+1) * 19540965838423236131509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4829366798488859527729 rfl
  have hBridge5 : (rdn q11EdgeS001G007082F01AtanRatio) = N3.frac (23481996969) 1099511627776 := root129_rdn_cert (23481996969 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082F01AtanDown = N3.frac (23481996969) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23481996969 : Int) * 1099511627776 = (23481996969 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G007082F01AtanRatio) = q11EdgeS001G007082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G007082F01AtanUp_exact : rup q11EdgeS001G007082F01AtanRatio = q11EdgeS001G007082F01AtanUp := by
  have hBridge1 : q11EdgeS001G007082F01AtanRatio = N3.frac (417331557950000000000) (19540965838423236131509) := rfl
  have hInt2 : 0 < (19540965838423236131509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23481996970 : Int)-1) * 19540965838423236131509 < (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14711599039934376603778 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 ≤ (23481996970 : Int) * 19540965838423236131509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4829366798488859527730 rfl
  have hBridge5 : (rup q11EdgeS001G007082F01AtanRatio) = N3.frac (23481996970) 1099511627776 := root129_rup_cert (23481996970 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082F01AtanUp = N3.frac (11740998485) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23481996970 : Int) * 549755813888 = (11740998485 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G007082F01AtanRatio) = q11EdgeS001G007082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G007082F01AtanH0 : Rat := ((994015094417789866462478024174555396062726486170660244225729854321489096097737452691374519572640841825492668368351211432557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G007082F01AtanH1 : Rat := ((822130031099074972222298273138963593761502740322769178358286978710030646655998353883068697040883369 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G007082F01AtanH2 : Rat := ((136002916409597504734029606149380975931384889681086787921455784661589788877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G007082F01AtanH3 : Rat := ((16070816947863411775832811051796606775535179372775 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G007082F01AtanH4 : Rat := ((13293221378126051795085287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G007082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082F01AtanP1 : Rat := ((551404181652125186961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G007082F01AtanP2 : Rat := ((304046571543449870676671427350919204415521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G007082F01AtanP3 : Rat := ((167652550966050309167649233454490229650296855827978008855221681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G007082F01AtanP4 : Rat := ((92444317667326180674608556297936094512201631090348953614794880064556213303225701441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G007082F01AtanP5 : Rat := ((50974183331741091057027719454455014066121004550437656542695921983768673862690764911085380757592492110801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G007082F01AtanP6 : Rat := ((28107377845424096453742742831291860494668865333264394105987824920780143907350524132142821307883100112084062396987019652465761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G007082F01AtanH6_exact : hsum (-q11EdgeS001G007082F01AtanDown ^ 2) 6 0 = q11EdgeS001G007082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G007082F01AtanDown = N3.frac (23481996969) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23481996969 : Int) * (23481996969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (551404181652125186961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F01AtanDown ^ 2) = (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) := pow_two q11EdgeS001G007082F01AtanDown
  have hBridge8 : (q11EdgeS001G007082F01AtanDown ^ 2) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F01AtanDown ^ 2)) = N3.frac (-551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G007082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G007082F01AtanH5_exact : hsum (-q11EdgeS001G007082F01AtanDown ^ 2) 5 1 = q11EdgeS001G007082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G007082F01AtanDown = N3.frac (23481996969) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23481996969 : Int) * (23481996969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (551404181652125186961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F01AtanDown ^ 2) = (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) := pow_two q11EdgeS001G007082F01AtanDown
  have hBridge8 : (q11EdgeS001G007082F01AtanDown ^ 2) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F01AtanDown ^ 2)) = N3.frac (-551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-551404181652125186961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH6)) = q11EdgeS001G007082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F01AtanDown ^ 2) 5 0 q11EdgeS001G007082F01AtanH6 q11EdgeS001G007082F01AtanH5 q11EdgeS001G007082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f5d4715e039dceec : q11EdgeS001G007082F01AtanH4 = N3.frac (13293221378126051795085287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F01AtanH4_exact : hsum (-q11EdgeS001G007082F01AtanDown ^ 2) 4 2 = q11EdgeS001G007082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G007082F01AtanDown = N3.frac (23481996969) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23481996969 : Int) * (23481996969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (551404181652125186961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F01AtanDown ^ 2) = (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) := pow_two q11EdgeS001G007082F01AtanDown
  have hBridge8 : (q11EdgeS001G007082F01AtanDown ^ 2) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F01AtanDown ^ 2)) = N3.frac (-551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F01AtanH4 = N3.frac (13293221378126051795085287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f5d4715e039dceec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-551404181652125186961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-551404181652125186961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH5) = N3.frac (-551404181652125186961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-551404181652125186961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293221378126051795085287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH5)) = N3.frac (13293221378126051795085287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293221378126051795085287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293221378126051795085287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH5)) = q11EdgeS001G007082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F01AtanDown ^ 2) 4 1 q11EdgeS001G007082F01AtanH5 q11EdgeS001G007082F01AtanH4 q11EdgeS001G007082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5678f363ceb1469c : q11EdgeS001G007082F01AtanH3 = N3.frac (16070816947863411775832811051796606775535179372775) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F01AtanH3_exact : hsum (-q11EdgeS001G007082F01AtanDown ^ 2) 3 3 = q11EdgeS001G007082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G007082F01AtanDown = N3.frac (23481996969) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23481996969 : Int) * (23481996969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (551404181652125186961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F01AtanDown ^ 2) = (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) := pow_two q11EdgeS001G007082F01AtanDown
  have hBridge8 : (q11EdgeS001G007082F01AtanDown ^ 2) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F01AtanDown ^ 2)) = N3.frac (-551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F01AtanH3 = N3.frac (16070816947863411775832811051796606775535179372775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5678f363ceb1469c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F01AtanH4 = N3.frac (13293221378126051795085287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f5d4715e039dceec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-551404181652125186961 : Int) * (13293221378126051795085287 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-814437539502903486817444011786634382868371423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH4) = N3.frac (-814437539502903486817444011786634382868371423) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-814437539502903486817444011786634382868371423 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070816947863411775832811051796606775535179372775 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH4)) = N3.frac (16070816947863411775832811051796606775535179372775) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070816947863411775832811051796606775535179372775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070816947863411775832811051796606775535179372775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH4)) = q11EdgeS001G007082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F01AtanDown ^ 2) 3 2 q11EdgeS001G007082F01AtanH4 q11EdgeS001G007082F01AtanH3 q11EdgeS001G007082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5b0df6608ad53712 : q11EdgeS001G007082F01AtanH2 = N3.frac (136002916409597504734029606149380975931384889681086787921455784661589788877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F01AtanH2_exact : hsum (-q11EdgeS001G007082F01AtanDown ^ 2) 2 4 = q11EdgeS001G007082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G007082F01AtanDown = N3.frac (23481996969) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23481996969 : Int) * (23481996969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (551404181652125186961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F01AtanDown ^ 2) = (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) := pow_two q11EdgeS001G007082F01AtanDown
  have hBridge8 : (q11EdgeS001G007082F01AtanDown ^ 2) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F01AtanDown ^ 2)) = N3.frac (-551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F01AtanH2 = N3.frac (136002916409597504734029606149380975931384889681086787921455784661589788877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b0df6608ad53712
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F01AtanH3 = N3.frac (16070816947863411775832811051796606775535179372775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5678f363ceb1469c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-551404181652125186961 : Int) * (16070816947863411775832811051796606775535179372775 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-8861515667617728776860281564749957466274075667174370781578567588386775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH3) = N3.frac (-8861515667617728776860281564749957466274075667174370781578567588386775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-8861515667617728776860281564749957466274075667174370781578567588386775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136002916409597504734029606149380975931384889681086787921455784661589788877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH3)) = N3.frac (136002916409597504734029606149380975931384889681086787921455784661589788877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136002916409597504734029606149380975931384889681086787921455784661589788877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136002916409597504734029606149380975931384889681086787921455784661589788877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH3)) = q11EdgeS001G007082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F01AtanDown ^ 2) 2 3 q11EdgeS001G007082F01AtanH3 q11EdgeS001G007082F01AtanH2 q11EdgeS001G007082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e4fc362447c645e1 : q11EdgeS001G007082F01AtanH1 = N3.frac (822130031099074972222298273138963593761502740322769178358286978710030646655998353883068697040883369) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F01AtanH1_exact : hsum (-q11EdgeS001G007082F01AtanDown ^ 2) 1 5 = q11EdgeS001G007082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G007082F01AtanDown = N3.frac (23481996969) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23481996969 : Int) * (23481996969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (551404181652125186961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F01AtanDown ^ 2) = (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) := pow_two q11EdgeS001G007082F01AtanDown
  have hBridge8 : (q11EdgeS001G007082F01AtanDown ^ 2) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F01AtanDown ^ 2)) = N3.frac (-551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F01AtanH1 = N3.frac (822130031099074972222298273138963593761502740322769178358286978710030646655998353883068697040883369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4fc362447c645e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F01AtanH2 = N3.frac (136002916409597504734029606149380975931384889681086787921455784661589788877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b0df6608ad53712
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-551404181652125186961 : Int) * (136002916409597504734029606149380975931384889681086787921455784661589788877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-74992576825136499928361245437990120179500261514046023774680100507982589849419291923902143232797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH2) = N3.frac (-74992576825136499928361245437990120179500261514046023774680100507982589849419291923902143232797) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-74992576825136499928361245437990120179500261514046023774680100507982589849419291923902143232797 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822130031099074972222298273138963593761502740322769178358286978710030646655998353883068697040883369 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH2)) = N3.frac (822130031099074972222298273138963593761502740322769178358286978710030646655998353883068697040883369) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822130031099074972222298273138963593761502740322769178358286978710030646655998353883068697040883369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822130031099074972222298273138963593761502740322769178358286978710030646655998353883068697040883369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH2)) = q11EdgeS001G007082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F01AtanDown ^ 2) 1 4 q11EdgeS001G007082F01AtanH2 q11EdgeS001G007082F01AtanH1 q11EdgeS001G007082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cff27d36967750d3 : q11EdgeS001G007082F01AtanH0 = N3.frac (994015094417789866462478024174555396062726486170660244225729854321489096097737452691374519572640841825492668368351211432557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F01AtanH0_exact : hsum (-q11EdgeS001G007082F01AtanDown ^ 2) 0 6 = q11EdgeS001G007082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G007082F01AtanDown = N3.frac (23481996969) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23481996969 : Int) * (23481996969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (551404181652125186961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F01AtanDown ^ 2) = (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) := pow_two q11EdgeS001G007082F01AtanDown
  have hBridge8 : (q11EdgeS001G007082F01AtanDown ^ 2) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F01AtanDown ^ 2)) = N3.frac (-551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F01AtanH0 = N3.frac (994015094417789866462478024174555396062726486170660244225729854321489096097737452691374519572640841825492668368351211432557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cff27d36967750d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F01AtanH1 = N3.frac (822130031099074972222298273138963593761502740322769178358286978710030646655998353883068697040883369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4fc362447c645e1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-551404181652125186961 : Int) * (822130031099074972222298273138963593761502740322769178358286978710030646655998353883068697040883369 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-151108645669940555050857046604175554210244068590808214073997946660238378746407241038941440212223277330052841156573517203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH1) = N3.frac (-151108645669940555050857046604175554210244068590808214073997946660238378746407241038941440212223277330052841156573517203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-151108645669940555050857046604175554210244068590808214073997946660238378746407241038941440212223277330052841156573517203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994015094417789866462478024174555396062726486170660244225729854321489096097737452691374519572640841825492668368351211432557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH1)) = N3.frac (994015094417789866462478024174555396062726486170660244225729854321489096097737452691374519572640841825492668368351211432557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994015094417789866462478024174555396062726486170660244225729854321489096097737452691374519572640841825492668368351211432557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994015094417789866462478024174555396062726486170660244225729854321489096097737452691374519572640841825492668368351211432557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082F01AtanDown ^ 2)) * q11EdgeS001G007082F01AtanH1)) = q11EdgeS001G007082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F01AtanDown ^ 2) 0 5 q11EdgeS001G007082F01AtanH1 q11EdgeS001G007082F01AtanH0 q11EdgeS001G007082F01AtanH1_exact hBridge33
theorem q11EdgeS001G007082F01AtanP0_exact : (q11EdgeS001G007082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G007082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G007082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3c6a4eeff0a1dde5 : q11EdgeS001G007082F01AtanP1 = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F01AtanP1_exact : (q11EdgeS001G007082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G007082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G007082F01AtanP1 = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c6a4eeff0a1dde5
  have hBridge2 : q11EdgeS001G007082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082F01AtanDown = N3.frac (23481996969) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23481996969 : Int) * (23481996969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (551404181652125186961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F01AtanDown ^ 2) = (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) := pow_two q11EdgeS001G007082F01AtanDown
  have hBridge10 : (q11EdgeS001G007082F01AtanDown ^ 2) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (551404181652125186961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (551404181652125186961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F01AtanP0 * (q11EdgeS001G007082F01AtanDown ^ 2)) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (551404181652125186961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (551404181652125186961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F01AtanP0 * (q11EdgeS001G007082F01AtanDown ^ 2)) = q11EdgeS001G007082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F01AtanDown ^ 2) 0 q11EdgeS001G007082F01AtanP0 q11EdgeS001G007082F01AtanP1 q11EdgeS001G007082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fcc7d0fb16d512f3 : q11EdgeS001G007082F01AtanP2 = N3.frac (304046571543449870676671427350919204415521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F01AtanP2_exact : (q11EdgeS001G007082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G007082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G007082F01AtanP2 = N3.frac (304046571543449870676671427350919204415521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fcc7d0fb16d512f3
  have hBridge2 : q11EdgeS001G007082F01AtanP1 = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c6a4eeff0a1dde5
  have hBridge3 : q11EdgeS001G007082F01AtanDown = N3.frac (23481996969) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23481996969 : Int) * (23481996969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (551404181652125186961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F01AtanDown ^ 2) = (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) := pow_two q11EdgeS001G007082F01AtanDown
  have hBridge10 : (q11EdgeS001G007082F01AtanDown ^ 2) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (551404181652125186961 : Int) * (551404181652125186961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (304046571543449870676671427350919204415521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F01AtanP1 * (q11EdgeS001G007082F01AtanDown ^ 2)) = N3.frac (304046571543449870676671427350919204415521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304046571543449870676671427350919204415521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (304046571543449870676671427350919204415521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F01AtanP1 * (q11EdgeS001G007082F01AtanDown ^ 2)) = q11EdgeS001G007082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F01AtanDown ^ 2) 1 q11EdgeS001G007082F01AtanP1 q11EdgeS001G007082F01AtanP2 q11EdgeS001G007082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ef9ec1f7195ad288 : q11EdgeS001G007082F01AtanP3 = N3.frac (167652550966050309167649233454490229650296855827978008855221681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F01AtanP3_exact : (q11EdgeS001G007082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G007082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G007082F01AtanP3 = N3.frac (167652550966050309167649233454490229650296855827978008855221681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef9ec1f7195ad288
  have hBridge2 : q11EdgeS001G007082F01AtanP2 = N3.frac (304046571543449870676671427350919204415521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fcc7d0fb16d512f3
  have hBridge3 : q11EdgeS001G007082F01AtanDown = N3.frac (23481996969) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23481996969 : Int) * (23481996969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (551404181652125186961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F01AtanDown ^ 2) = (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) := pow_two q11EdgeS001G007082F01AtanDown
  have hBridge10 : (q11EdgeS001G007082F01AtanDown ^ 2) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (304046571543449870676671427350919204415521 : Int) * (551404181652125186961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (167652550966050309167649233454490229650296855827978008855221681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F01AtanP2 * (q11EdgeS001G007082F01AtanDown ^ 2)) = N3.frac (167652550966050309167649233454490229650296855827978008855221681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167652550966050309167649233454490229650296855827978008855221681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (167652550966050309167649233454490229650296855827978008855221681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F01AtanP2 * (q11EdgeS001G007082F01AtanDown ^ 2)) = q11EdgeS001G007082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F01AtanDown ^ 2) 2 q11EdgeS001G007082F01AtanP2 q11EdgeS001G007082F01AtanP3 q11EdgeS001G007082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b57a9380773348ba : q11EdgeS001G007082F01AtanP4 = N3.frac (92444317667326180674608556297936094512201631090348953614794880064556213303225701441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F01AtanP4_exact : (q11EdgeS001G007082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G007082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G007082F01AtanP4 = N3.frac (92444317667326180674608556297936094512201631090348953614794880064556213303225701441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b57a9380773348ba
  have hBridge2 : q11EdgeS001G007082F01AtanP3 = N3.frac (167652550966050309167649233454490229650296855827978008855221681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef9ec1f7195ad288
  have hBridge3 : q11EdgeS001G007082F01AtanDown = N3.frac (23481996969) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23481996969 : Int) * (23481996969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (551404181652125186961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F01AtanDown ^ 2) = (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) := pow_two q11EdgeS001G007082F01AtanDown
  have hBridge10 : (q11EdgeS001G007082F01AtanDown ^ 2) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167652550966050309167649233454490229650296855827978008855221681 : Int) * (551404181652125186961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (92444317667326180674608556297936094512201631090348953614794880064556213303225701441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F01AtanP3 * (q11EdgeS001G007082F01AtanDown ^ 2)) = N3.frac (92444317667326180674608556297936094512201631090348953614794880064556213303225701441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92444317667326180674608556297936094512201631090348953614794880064556213303225701441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (92444317667326180674608556297936094512201631090348953614794880064556213303225701441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F01AtanP3 * (q11EdgeS001G007082F01AtanDown ^ 2)) = q11EdgeS001G007082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F01AtanDown ^ 2) 3 q11EdgeS001G007082F01AtanP3 q11EdgeS001G007082F01AtanP4 q11EdgeS001G007082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ebf763d668cc0366 : q11EdgeS001G007082F01AtanP5 = N3.frac (50974183331741091057027719454455014066121004550437656542695921983768673862690764911085380757592492110801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F01AtanP5_exact : (q11EdgeS001G007082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G007082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G007082F01AtanP5 = N3.frac (50974183331741091057027719454455014066121004550437656542695921983768673862690764911085380757592492110801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ebf763d668cc0366
  have hBridge2 : q11EdgeS001G007082F01AtanP4 = N3.frac (92444317667326180674608556297936094512201631090348953614794880064556213303225701441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b57a9380773348ba
  have hBridge3 : q11EdgeS001G007082F01AtanDown = N3.frac (23481996969) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23481996969 : Int) * (23481996969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (551404181652125186961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F01AtanDown ^ 2) = (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) := pow_two q11EdgeS001G007082F01AtanDown
  have hBridge10 : (q11EdgeS001G007082F01AtanDown ^ 2) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92444317667326180674608556297936094512201631090348953614794880064556213303225701441 : Int) * (551404181652125186961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (50974183331741091057027719454455014066121004550437656542695921983768673862690764911085380757592492110801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F01AtanP4 * (q11EdgeS001G007082F01AtanDown ^ 2)) = N3.frac (50974183331741091057027719454455014066121004550437656542695921983768673862690764911085380757592492110801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50974183331741091057027719454455014066121004550437656542695921983768673862690764911085380757592492110801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (50974183331741091057027719454455014066121004550437656542695921983768673862690764911085380757592492110801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F01AtanP4 * (q11EdgeS001G007082F01AtanDown ^ 2)) = q11EdgeS001G007082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F01AtanDown ^ 2) 4 q11EdgeS001G007082F01AtanP4 q11EdgeS001G007082F01AtanP5 q11EdgeS001G007082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8f5bbfd623eb9da0 : q11EdgeS001G007082F01AtanP6 = N3.frac (28107377845424096453742742831291860494668865333264394105987824920780143907350524132142821307883100112084062396987019652465761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F01AtanP6_exact : (q11EdgeS001G007082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G007082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G007082F01AtanP6 = N3.frac (28107377845424096453742742831291860494668865333264394105987824920780143907350524132142821307883100112084062396987019652465761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8f5bbfd623eb9da0
  have hBridge2 : q11EdgeS001G007082F01AtanP5 = N3.frac (50974183331741091057027719454455014066121004550437656542695921983768673862690764911085380757592492110801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ebf763d668cc0366
  have hBridge3 : q11EdgeS001G007082F01AtanDown = N3.frac (23481996969) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23481996969 : Int) * (23481996969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (551404181652125186961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F01AtanDown ^ 2) = (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanDown) := pow_two q11EdgeS001G007082F01AtanDown
  have hBridge10 : (q11EdgeS001G007082F01AtanDown ^ 2) = N3.frac (551404181652125186961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50974183331741091057027719454455014066121004550437656542695921983768673862690764911085380757592492110801 : Int) * (551404181652125186961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (28107377845424096453742742831291860494668865333264394105987824920780143907350524132142821307883100112084062396987019652465761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F01AtanP5 * (q11EdgeS001G007082F01AtanDown ^ 2)) = N3.frac (28107377845424096453742742831291860494668865333264394105987824920780143907350524132142821307883100112084062396987019652465761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28107377845424096453742742831291860494668865333264394105987824920780143907350524132142821307883100112084062396987019652465761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (28107377845424096453742742831291860494668865333264394105987824920780143907350524132142821307883100112084062396987019652465761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F01AtanP5 * (q11EdgeS001G007082F01AtanDown ^ 2)) = q11EdgeS001G007082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F01AtanDown ^ 2) 5 q11EdgeS001G007082F01AtanP5 q11EdgeS001G007082F01AtanP6 q11EdgeS001G007082F01AtanP5_exact hBridge19
def q11EdgeS001G007082F01AtanSeries : QI := ⟨((366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639 : Rat) / (5005 * 2 ^ 520)), ((366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G007082F01AtanShifted : QI := ⟨((366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639 : Rat) / (5005 * 2 ^ 520)), ((366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G007082F01AtanPositive : QI := ⟨((507700350960851157890774832671826982247467971148941344065473538035440059687275208321788278705260114330154873505769506200794275516179966481275753753327965398637872127809624923 : Rat) / (95462799072265625 * 2 ^ 520)), ((507700350961149168747035810134761594401648107279758713061787003771030656171449421327128823324902621898378345908632246430979737266387040618553876005913409109184648566122013861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G007082F01AtanValue : QI := ⟨((1703630398363 : Rat) / 1099511627776), ((1703630398365 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bd8db78da4761a81 : q11EdgeS001G007082F01AtanSeries.lo = N3.frac (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a11465567168cf2 : q11EdgeS001G007082F01AtanSeries.hi = N3.frac (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F01AtanSeries_exact : atser q11EdgeS001G007082F01AtanRatio = q11EdgeS001G007082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G007082F01AtanRatio q11EdgeS001G007082F01AtanDown q11EdgeS001G007082F01AtanUp q11EdgeS001G007082F01AtanH0 q11EdgeS001G007082F01AtanP6 q11EdgeS001G007082F01AtanSeries
    q11EdgeS001G007082F01AtanDown_exact q11EdgeS001G007082F01AtanUp_exact q11EdgeS001G007082F01AtanH0_exact q11EdgeS001G007082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F01AtanDown = N3.frac (23481996969) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082F01AtanUp = N3.frac (11740998485) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G007082F01AtanH0 = N3.frac (994015094417789866462478024174555396062726486170660244225729854321489096097737452691374519572640841825492668368351211432557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cff27d36967750d3
  have hBridge7 : q11EdgeS001G007082F01AtanP6 = N3.frac (28107377845424096453742742831291860494668865333264394105987824920780143907350524132142821307883100112084062396987019652465761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8f5bbfd623eb9da0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23481996969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23481996969 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G007082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (23481996969 : Int) * (994015094417789866462478024174555396062726486170660244225729854321489096097737452691374519572640841825492668368351211432557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (23341459434258790463950823715896018537267537882135464271637388190990018506133620591856637361048583423071827265557345322386781621919733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanH0) = N3.frac (23341459434258790463950823715896018537267537882135464271637388190990018506133620591856637361048583423071827265557345322386781621919733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23481996969 : Int) * (28107377845424096453742742831291860494668865333264394105987824920780143907350524132142821307883100112084062396987019652465761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (660017361372786383446350735870141946490185136414383677272427569540662004347788824491539085426819572638281513479256070211544433178278409 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanP6) = N3.frac (660017361372786383446350735870141946490185136414383677272427569540662004347788824491539085426819572638281513479256070211544433178278409) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (660017361372786383446350735870141946490185136414383677272427569540662004347788824491539085426819572638281513479256070211544433178278409 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (660017361372786383446350735870141946490185136414383677272427569540662004347788824491539085426819572638281513479256070211544433178278409 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanP6) / (13 : Rat)) = N3.frac (660017361372786383446350735870141946490185136414383677272427569540662004347788824491539085426819572638281513479256070211544433178278409) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((23341459434258790463950823715896018537267537882135464271637388190990018506133620591856637361048583423071827265557345322386781621919733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (660017361372786383446350735870141946490185136414383677272427569540662004347788824491539085426819572638281513479256070211544433178278409 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanH0) - ((q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanP6) / (13 : Rat))) = N3.frac (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((23341459434258790463950823715896018537267537882135464271637388190990018506133620591856637361048583423071827265557345322386781621919733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (660017361372786383446350735870141946490185136414383677272427569540662004347788824491539085426819572638281513479256070211544433178278409 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (366835208708318049285519080511239343867988594978872129182439722851988123714169150258857755617130918508558545622306564314312791925160991421102973534280945010569 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanH0) + ((q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanP6) / (13 : Rat))) = N3.frac (366835208708318049285519080511239343867988594978872129182439722851988123714169150258857755617130918508558545622306564314312791925160991421102973534280945010569) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11740998485 : Int) * 1099511627776 - (23481996969 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G007082F01AtanUp - q11EdgeS001G007082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((366835208708318049285519080511239343867988594978872129182439722851988123714169150258857755617130918508558545622306564314312791925160991421102973534280945010569 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanH0) + ((q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G007082F01AtanUp - q11EdgeS001G007082F01AtanDown)) = N3.frac (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G007082F01AtanSeries.lo = N3.frac (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd8db78da4761a81
  have hBridge52 : q11EdgeS001G007082F01AtanSeries.hi = N3.frac (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a11465567168cf2
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanH0) - ((q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanP6) / (13 : Rat))) = q11EdgeS001G007082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanH0) + ((q11EdgeS001G007082F01AtanDown * q11EdgeS001G007082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G007082F01AtanUp - q11EdgeS001G007082F01AtanDown)) = q11EdgeS001G007082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c23e321b837c3967 : q11EdgeS001G007082F01AtanShifted.lo = N3.frac (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_373a4073fcdc4e96 : q11EdgeS001G007082F01AtanShifted.hi = N3.frac (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F01AtanShifted_exact : atanS q11EdgeS001G007082F01AtanReduced = q11EdgeS001G007082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G007082F01AtanReduced q11EdgeS001G007082F01AtanRatio q11EdgeS001G007082F01AtanIndex q11EdgeS001G007082F01AtanSeries q11EdgeS001G007082F01AtanShifted
    q11EdgeS001G007082F01AtanIndex_exact q11EdgeS001G007082F01AtanRatio_exact q11EdgeS001G007082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F01AtanSeries.lo = N3.frac (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd8db78da4761a81
  have hBridge5 : q11EdgeS001G007082F01AtanSeries.hi = N3.frac (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a11465567168cf2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G007082F01AtanSeries.lo) = N3.frac (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G007082F01AtanSeries.hi) = N3.frac (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G007082F01AtanShifted.lo = N3.frac (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c23e321b837c3967
  have hBridge17 : q11EdgeS001G007082F01AtanShifted.hi = N3.frac (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_373a4073fcdc4e96
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G007082F01AtanSeries.lo) = q11EdgeS001G007082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G007082F01AtanSeries.hi) = q11EdgeS001G007082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G007082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cbcdc9f5d0b469a2 : q11EdgeS001G007082F01AtanPositive.lo = N3.frac (507700350960851157890774832671826982247467971148941344065473538035440059687275208321788278705260114330154873505769506200794275516179966481275753753327965398637872127809624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de672251471a8cc9 : q11EdgeS001G007082F01AtanPositive.hi = N3.frac (507700350961149168747035810134761594401648107279758713061787003771030656171449421327128823324902621898378345908632246430979737266387040618553876005913409109184648566122013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F01AtanPositive_exact : atanP q11EdgeS001G007082F01AtanMagnitude = q11EdgeS001G007082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G007082F01AtanMagnitude q11EdgeS001G007082F01AtanReduced q11EdgeS001G007082F01AtanShifted q11EdgeS001G007082F01AtanPositive
    q11EdgeS001G007082F01AtanReduced_exact q11EdgeS001G007082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F01AtanMagnitude = N3.frac (19540965838423236131509) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (1 : Int) * 417331557950000000000 < (19540965838423236131509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19123634280473236131508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G007082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G007082F01AtanShifted.lo = N3.frac (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c23e321b837c3967
  have hBridge24 : q11EdgeS001G007082F01AtanShifted.hi = N3.frac (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_373a4073fcdc4e96
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (366835208723942400779850621629304238003103392339143862886477903462038204297094135811650682545833050554391322937961498104575432072752708539377811402238927341449 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507700350960851157890774832671826982247467971148941344065473538035440059687275208321788278705260114330154873505769506200794275516179966481275753753327965398637872127809624923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082F01AtanShifted.hi) = N3.frac (507700350960851157890774832671826982247467971148941344065473538035440059687275208321788278705260114330154873505769506200794275516179966481275753753327965398637872127809624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (366835208708318049285010867142982298352734904912252119883642280296949048282669381030311445873783121113700060526527913243381315159781964247040084320733670635639 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507700350961149168747035810134761594401648107279758713061787003771030656171449421327128823324902621898378345908632246430979737266387040618553876005913409109184648566122013861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082F01AtanShifted.lo) = N3.frac (507700350961149168747035810134761594401648107279758713061787003771030656171449421327128823324902621898378345908632246430979737266387040618553876005913409109184648566122013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G007082F01AtanPositive.lo = N3.frac (507700350960851157890774832671826982247467971148941344065473538035440059687275208321788278705260114330154873505769506200794275516179966481275753753327965398637872127809624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbcdc9f5d0b469a2
  have hBridge46 : q11EdgeS001G007082F01AtanPositive.hi = N3.frac (507700350961149168747035810134761594401648107279758713061787003771030656171449421327128823324902621898378345908632246430979737266387040618553876005913409109184648566122013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de672251471a8cc9
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (507700350960851157890774832671826982247467971148941344065473538035440059687275208321788278705260114330154873505769506200794275516179966481275753753327965398637872127809624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507700350960851157890774832671826982247467971148941344065473538035440059687275208321788278705260114330154873505769506200794275516179966481275753753327965398637872127809624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082F01AtanShifted.hi) = q11EdgeS001G007082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (507700350961149168747035810134761594401648107279758713061787003771030656171449421327128823324902621898378345908632246430979737266387040618553876005913409109184648566122013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507700350961149168747035810134761594401648107279758713061787003771030656171449421327128823324902621898378345908632246430979737266387040618553876005913409109184648566122013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082F01AtanShifted.lo) = q11EdgeS001G007082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G007082F01AtanValue_exact : atanI q11EdgeS001G007082F01AtanArgument = q11EdgeS001G007082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G007082F01AtanArgument q11EdgeS001G007082F01AtanMagnitude q11EdgeS001G007082F01AtanPositive q11EdgeS001G007082F01AtanValue
    q11EdgeS001G007082F01AtanMagnitude_exact q11EdgeS001G007082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F01AtanArgument = N3.frac (19540965838423236131509) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (0 : Int) * 417331557950000000000 ≤ (19540965838423236131509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19540965838423236131509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G007082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082F01AtanPositive.lo = N3.frac (507700350960851157890774832671826982247467971148941344065473538035440059687275208321788278705260114330154873505769506200794275516179966481275753753327965398637872127809624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbcdc9f5d0b469a2
  have hBridge10 : q11EdgeS001G007082F01AtanPositive.hi = N3.frac (507700350961149168747035810134761594401648107279758713061787003771030656171449421327128823324902621898378345908632246430979737266387040618553876005913409109184648566122013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de672251471a8cc9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1703630398363 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (507700350960851157890774832671826982247467971148941344065473538035440059687275208321788278705260114330154873505769506200794275516179966481275753753327965398637872127809624923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 98470838072676945098449370277095578206664450974162848762778789485332581954302577691986804677052888939383470946438619268179345434533307186865628882723567608901416527748661248 rfl
  have hInt13 : (507700350960851157890774832671826982247467971148941344065473538035440059687275208321788278705260114330154873505769506200794275516179966481275753753327965398637872127809624923 : Int) * 1099511627776 < ((1703630398363 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 229195561777726856089870918375347096930221417834747936664498676461090411065805345251828531564770117191420286134730143839843301945709820657772556728972969991098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G007082F01AtanPositive.lo) = N3.frac (1703630398363) 1099511627776 := root129_rdn_cert (1703630398363 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1703630398365 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (507700350961149168747035810134761594401648107279758713061787003771030656171449421327128823324902621898378345908632246430979737266387040618553876005913409109184648566122013861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 98470839884700035250215197118488262990054444675506117422719280572081153599925850701663747975019397011205266656327835500522687803269259315176481977534570687319828135344603135 rfl
  have hInt17 : (507700350961149168747035810134761594401648107279758713061787003771030656171449421327128823324902621898378345908632246430979737266387040618553876005913409109184648566122013861 : Int) * 1099511627776 ≤ (1703630398365 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 229195559965703765938105091533954412146831424133404668004558185374341839420182072242151588266803609119598490424840927607499959576973868529461703634161966912680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G007082F01AtanPositive.hi) = N3.frac (1703630398365) 1099511627776 := root129_rup_cert (1703630398365 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G007082F01AtanValue.lo = N3.frac (1703630398363) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G007082F01AtanValue.hi = N3.frac (1703630398365) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703630398363 : Int) * 1099511627776 = (1703630398363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G007082F01AtanPositive.lo) = q11EdgeS001G007082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703630398365 : Int) * 1099511627776 = (1703630398365 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G007082F01AtanPositive.hi) = q11EdgeS001G007082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G007082F01 : EV := ⟨⟨((423847528433 : Rat) / 274877906944), ((847695056869 : Rat) / 549755813888)⟩, ⟨((187188498045 : Rat) / 137438953472), ((1497507984361 : Rat) / 1099511627776)⟩, ⟨((1703630398363 : Rat) / 1099511627776), ((1703630398365 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G007082F01AtU_exact : edge q11EdgeS001G007082F01U q11EdgeS001G007082Y = q11EdgeS001G007082F01 := by
  refine q11Edge082_exact q11EdgeS001G007082F01U q11EdgeS001G007082Y q11EdgeS001G007082F01LogArgument q11EdgeS001G007082F01AtanArgument q11EdgeS001G007082F01LogValue q11EdgeS001G007082F01AtanValue q11EdgeS001G007082F01
    q11EdgeS001G007082F01LogArgument_exact q11EdgeS001G007082F01AtanArgument_exact q11EdgeS001G007082F01LogValue_exact q11EdgeS001G007082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F01U = N3.frac (19540965838423236131509) (5006642345846226205000) := rfl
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
  have hInt18 : (0 : Int) * 5006642345846226205000 ≤ (19540965838423236131509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19540965838423236131509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G007082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001328469169245241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001328469169245240 rfl
  have hInt22 : (0 : Int) * 1001328469169245241 ≤ (83466311590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83466311590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G007082F01LogValue.lo = N3.frac (187188498045) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G007082F01LogValue.hi = N3.frac (1497507984361) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (187188498045 : Int) * (137438953472 : Int) = (187188498045 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F01LogValue.lo) = N3.frac (187188498045) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1497507984361 : Int) * (1099511627776 : Int) = (1497507984361 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F01LogValue.hi) = N3.frac (1497507984361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G007082F01AtanValue.lo = N3.frac (1703630398363) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G007082F01AtanValue.hi = N3.frac (1703630398365) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((187188498045 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (49749544573 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F01LogValue.lo) - (1 : Rat)) = N3.frac (49749544573) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688107684421704415855782133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19540965838423236131509 : Int) * (49749544573 : Int) * (688107684421704415855782133760000 : Int) = (972154150978107101963411085250657 : Int) * 5006642345846226205000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F01LogValue.lo) - (1 : Rat))) = N3.frac (972154150978107101963411085250657) (688107684421704415855782133760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83466311590000000 : Int) * (1703630398363 : Int) * (8601346055271305198197276672 : Int) = (1110904262999702999431015625 : Int) * 1001328469169245241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G007082Y * q11EdgeS001G007082F01AtanValue.lo) = N3.frac (1110904262999702999431015625) (8601346055271305198197276672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688107684421704415855782133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688107684421704415855782133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((972154150978107101963411085250657 : Int) * 8601346055271305198197276672 + (1110904262999702999431015625 : Int) * 688107684421704415855782133760000) * (688107684421704415855782133760000 : Int) = (1061026492018083341917892335250657 : Int) * 688107684421704415855782133760000 * 8601346055271305198197276672 := rfl
  have hBridge57 : ((q11EdgeS001G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F01AtanValue.lo)) = N3.frac (1061026492018083341917892335250657) (688107684421704415855782133760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1497507984361 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (397996356585 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F01LogValue.hi) - (1 : Rat)) = N3.frac (397996356585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1100972295074727065369251414016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19540965838423236131509 : Int) * (397996356585 : Int) * (1100972295074727065369251414016000 : Int) = (1555446641568879556309142383627353 : Int) * 5006642345846226205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F01LogValue.hi) - (1 : Rat))) = N3.frac (1555446641568879556309142383627353) (1100972295074727065369251414016000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (83466311590000000 : Int) * (1703630398365 : Int) * (8601346055271305198197276672 : Int) = (1110904263001007160549609375 : Int) * 1001328469169245241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G007082Y * q11EdgeS001G007082F01AtanValue.hi) = N3.frac (1110904263001007160549609375) (8601346055271305198197276672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1100972295074727065369251414016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1100972295074727065369251414016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1555446641568879556309142383627353 : Int) * 8601346055271305198197276672 + (1110904263001007160549609375 : Int) * 1100972295074727065369251414016000) * (1100972295074727065369251414016000 : Int) = (1697642387233008472859492383627353 : Int) * 1100972295074727065369251414016000 * 8601346055271305198197276672 := rfl
  have hBridge77 : ((q11EdgeS001G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F01AtanValue.hi)) = N3.frac (1697642387233008472859492383627353) (1100972295074727065369251414016000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688107684421704415855782133760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1695390113732 : Int) * 688107684421704415855782133760000 ≤ (1061026492018083341917892335250657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 685272252750679405383746251128832 rfl
  have hInt80 : (1061026492018083341917892335250657 : Int) * 1099511627776 < ((1695390113732 : Int)+1) * 688107684421704415855782133760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2835431671025010472035882631167 rfl
  have hBridge81 : (rdn ((q11EdgeS001G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F01AtanValue.lo))) = N3.frac (1695390113732) 1099511627776 := root129_rdn_cert (1695390113732 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1100972295074727065369251414016000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1695390113738 : Int)-1) * 1100972295074727065369251414016000 < (1697642387233008472859492383627353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72222320732999344050832490364927 rfl
  have hInt84 : (1697642387233008472859492383627353 : Int) * 1099511627776 ≤ (1695390113738 : Int) * 1100972295074727065369251414016000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1028749974341727721318418923651072 rfl
  have hBridge85 : (rup ((q11EdgeS001G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F01AtanValue.hi))) = N3.frac (1695390113738) 1099511627776 := root129_rup_cert (1695390113738 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G007082F01.g.lo = N3.frac (423847528433) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1695390113732 : Int) * 274877906944 = (423847528433 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F01AtanValue.lo))) = q11EdgeS001G007082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G007082F01.g.hi = N3.frac (847695056869) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1695390113738 : Int) * 549755813888 = (847695056869 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G007082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F01AtanValue.hi))) = q11EdgeS001G007082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G007082F01.l.lo = N3.frac (187188498045) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (187188498045 : Int) * 137438953472 = (187188498045 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F01LogValue.lo) = q11EdgeS001G007082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G007082F01.l.hi = N3.frac (1497507984361) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1497507984361 : Int) * 1099511627776 = (1497507984361 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F01LogValue.hi) = q11EdgeS001G007082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G007082F01.a.lo = N3.frac (1703630398363) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1703630398363 : Int) * 1099511627776 = (1703630398363 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G007082F01AtanValue.lo = q11EdgeS001G007082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G007082F01.a.hi = N3.frac (1703630398365) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1703630398365 : Int) * 1099511627776 = (1703630398365 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G007082F01AtanValue.hi = q11EdgeS001G007082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G007082F01_exact : edge (q11EdgeS001G007082X + frequencyEdge 1) q11EdgeS001G007082Y = q11EdgeS001G007082F01 := by
  rw [q11EdgeS001G007082F01U_exact]
  exact q11EdgeS001G007082F01AtU_exact

end Li2Lean.P0.Q11Data
end
