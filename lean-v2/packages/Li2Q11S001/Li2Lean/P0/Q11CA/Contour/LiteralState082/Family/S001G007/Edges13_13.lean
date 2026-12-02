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
def q11EdgeS001G007082F04U : Rat := ((34560892875961914746509 : Rat) / 5006642345846226205000)
def q11EdgeS001G007082F04LogArgument : Rat := ((1194629482012976004852088438426301473727687081 : Rat) / 25066467579220602928519400240028702025000000)
def q11EdgeS001G007082F04AtanArgument : Rat := ((34560892875961914746509 : Rat) / 417331557950000000000)
theorem q11EdgeS001G007082F04U_exact : q11EdgeS001G007082X + frequencyEdge 4 = q11EdgeS001G007082F04U := by
  have hBridge1 : q11EdgeS001G007082X = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031002319653896824009 : Int) * 2 + (9 : Int) * 5006642345846226205000) * (5006642345846226205000 : Int) = (34560892875961914746509 : Int) * 5006642345846226205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G007082X + frequencyEdge 4) = N3.frac (34560892875961914746509) (5006642345846226205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G007082F04U = N3.frac (34560892875961914746509) (5006642345846226205000) := rfl
  have hInt9 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34560892875961914746509 : Int) * 5006642345846226205000 = (34560892875961914746509 : Int) * 5006642345846226205000 := rfl
  have hBridge12 : (q11EdgeS001G007082X + frequencyEdge 4) = q11EdgeS001G007082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G007082F04LogArgument_exact : q11EdgeS001G007082F04U ^ 2 + q11EdgeS001G007082Y ^ 2 = q11EdgeS001G007082F04LogArgument := by
  have hBridge1 : q11EdgeS001G007082F04U = N3.frac (34560892875961914746509) (5006642345846226205000) := rfl
  have hInt2 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34560892875961914746509 : Int) * (34560892875961914746509 : Int) * (25066467579220602928519400240028702025000000 : Int) = (1194455316383715030643885938426301473727687081 : Int) * 5006642345846226205000 * 5006642345846226205000 := rfl
  have hBridge6 : (q11EdgeS001G007082F04U * q11EdgeS001G007082F04U) = N3.frac (1194455316383715030643885938426301473727687081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F04U ^ 2) = (q11EdgeS001G007082F04U * q11EdgeS001G007082F04U) := pow_two q11EdgeS001G007082F04U
  have hBridge8 : (q11EdgeS001G007082F04U ^ 2) = N3.frac (1194455316383715030643885938426301473727687081) (25066467579220602928519400240028702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1194455316383715030643885938426301473727687081 : Int) * 1002658703168824117140776009601148081 + (6966625170438968328100000000000000 : Int) * 25066467579220602928519400240028702025000000) * (25066467579220602928519400240028702025000000 : Int) = (1194629482012976004852088438426301473727687081 : Int) * 25066467579220602928519400240028702025000000 * 1002658703168824117140776009601148081 := rfl
  have hBridge21 : ((q11EdgeS001G007082F04U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = N3.frac (1194629482012976004852088438426301473727687081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G007082F04LogArgument = N3.frac (1194629482012976004852088438426301473727687081) (25066467579220602928519400240028702025000000) := rfl
  have hInt23 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1194629482012976004852088438426301473727687081 : Int) * 25066467579220602928519400240028702025000000 = (1194629482012976004852088438426301473727687081 : Int) * 25066467579220602928519400240028702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G007082F04U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = q11EdgeS001G007082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G007082F04AtanArgument_exact : q11EdgeS001G007082F04U / q11EdgeS001G007082Y = q11EdgeS001G007082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G007082F04U = N3.frac (34560892875961914746509) (5006642345846226205000) := rfl
  have hBridge2 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83466311590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34560892875961914746509 : Int) * 1001328469169245241 * (417331557950000000000 : Int) = (34560892875961914746509 : Int) * 5006642345846226205000 * (83466311590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G007082F04U / q11EdgeS001G007082Y) = N3.frac (34560892875961914746509) (417331557950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G007082F04AtanArgument = N3.frac (34560892875961914746509) (417331557950000000000) := rfl
  have hInt10 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34560892875961914746509 : Int) * 417331557950000000000 = (34560892875961914746509 : Int) * 417331557950000000000 := rfl
  have hBridge13 : (q11EdgeS001G007082F04U / q11EdgeS001G007082Y) = q11EdgeS001G007082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G007082F04LogK : Int := 6
def q11EdgeS001G007082F04LogDown : Rat := ((409383136245 : Rat) / 549755813888)
def q11EdgeS001G007082F04LogUp : Rat := ((818766272491 : Rat) / 1099511627776)
def q11EdgeS001G007082F04LogY : Rat := ((-140372677643 : Rat) / 959138950133)
theorem q11EdgeS001G007082F04LogK_exact : logRed q11EdgeS001G007082F04LogArgument = q11EdgeS001G007082F04LogK := by
  have hBridge1 : q11EdgeS001G007082F04LogArgument = N3.frac (1194629482012976004852088438426301473727687081) (25066467579220602928519400240028702025000000) := rfl
  have hInt2 : (25066467579220602928519400240028702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9419307923028639345639498452610701190512679 : Int) * 1194629482012976004852088438426301473727687081 + (448909799892845662035404098831478682855318451 : Int) * 25066467579220602928519400240028702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G007082F04LogArgument.num = (1194629482012976004852088438426301473727687081 : Int) ∧ q11EdgeS001G007082F04LogArgument.den = (25066467579220602928519400240028702025000000 : Nat) := N3.canonical hInt2 (-9419307923028639345639498452610701190512679) (448909799892845662035404098831478682855318451) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1194629482012976004852088438426301473727687081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1194629482012976004852088438426301473727687081 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1194629482012976004852088438426301473727687081 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25066467579220602928519400240028702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25066467579220602928519400240028702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25066467579220602928519400240028702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (802126962535059293712620807680918464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1194629482012976004852088438426301473727687081 : Int) * 1 * (802126962535059293712620807680918464800000000 : Int) = (1194629482012976004852088438426301473727687081 : Int) * 25066467579220602928519400240028702025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G007082F04LogArgument / pow2z (5 : Int)) = N3.frac (1194629482012976004852088438426301473727687081) (802126962535059293712620807680918464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (802126962535059293712620807680918464800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802126962535059293712620807680918464799999999 rfl
  have hInt41 : (4 : Int) * 802126962535059293712620807680918464800000000 < (1194629482012976004852088438426301473727687081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375380595898690839705782084555230561983061242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G007082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G007082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G007082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1194629482012976004852088438426301473727687081 : Int) - (Nat.log2 25066467579220602928519400240028702025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G007082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G007082F04LogDown_exact : rdn (q11EdgeS001G007082F04LogArgument / pow2z q11EdgeS001G007082F04LogK) = q11EdgeS001G007082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G007082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G007082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F04LogArgument = N3.frac (1194629482012976004852088438426301473727687081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1604253925070118587425241615361836929600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1194629482012976004852088438426301473727687081 : Int) * 1 * (1604253925070118587425241615361836929600000000 : Int) = (1194629482012976004852088438426301473727687081 : Int) * 25066467579220602928519400240028702025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F04LogArgument / pow2z q11EdgeS001G007082F04LogK) = N3.frac (1194629482012976004852088438426301473727687081) (1604253925070118587425241615361836929600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1604253925070118587425241615361836929600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818766272490 : Int) * 1604253925070118587425241615361836929600000000 ≤ (1194629482012976004852088438426301473727687081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174202540519769099775135741818374285875961856 rfl
  have hInt18 : (1194629482012976004852088438426301473727687081 : Int) * 1099511627776 < ((818766272490 : Int)+1) * 1604253925070118587425241615361836929600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1430051384550349487650105873543462643724038143 rfl
  have hBridge19 : (rdn (q11EdgeS001G007082F04LogArgument / pow2z q11EdgeS001G007082F04LogK)) = N3.frac (818766272490) 1099511627776 := root129_rdn_cert (818766272490 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082F04LogDown = N3.frac (409383136245) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818766272490 : Int) * 549755813888 = (409383136245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G007082F04LogArgument / pow2z q11EdgeS001G007082F04LogK)) = q11EdgeS001G007082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082F04LogUp_exact : rup (q11EdgeS001G007082F04LogArgument / pow2z q11EdgeS001G007082F04LogK) = q11EdgeS001G007082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G007082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G007082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F04LogArgument = N3.frac (1194629482012976004852088438426301473727687081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1604253925070118587425241615361836929600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1194629482012976004852088438426301473727687081 : Int) * 1 * (1604253925070118587425241615361836929600000000 : Int) = (1194629482012976004852088438426301473727687081 : Int) * 25066467579220602928519400240028702025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F04LogArgument / pow2z q11EdgeS001G007082F04LogK) = N3.frac (1194629482012976004852088438426301473727687081) (1604253925070118587425241615361836929600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1604253925070118587425241615361836929600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818766272491 : Int)-1) * 1604253925070118587425241615361836929600000000 < (1194629482012976004852088438426301473727687081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174202540519769099775135741818374285875961855 rfl
  have hInt18 : (1194629482012976004852088438426301473727687081 : Int) * 1099511627776 ≤ (818766272491 : Int) * 1604253925070118587425241615361836929600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430051384550349487650105873543462643724038144 rfl
  have hBridge19 : (rup (q11EdgeS001G007082F04LogArgument / pow2z q11EdgeS001G007082F04LogK)) = N3.frac (818766272491) 1099511627776 := root129_rup_cert (818766272491 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082F04LogUp = N3.frac (818766272491) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818766272491 : Int) * 1099511627776 = (818766272491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G007082F04LogArgument / pow2z q11EdgeS001G007082F04LogK)) = q11EdgeS001G007082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082F04LogY_exact : logCoordinate q11EdgeS001G007082F04LogDown = q11EdgeS001G007082F04LogY := by
  have hBridge1 : q11EdgeS001G007082F04LogDown = N3.frac (409383136245) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409383136245 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140372677643 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G007082F04LogDown - (1 : Rat)) = N3.frac (-140372677643) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409383136245 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959138950133 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G007082F04LogDown + (1 : Rat)) = N3.frac (959138950133) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140372677643 : Int) * 549755813888 * (959138950133 : Int) = (-140372677643 : Int) * 549755813888 * (959138950133 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G007082F04LogDown - (1 : Rat)) / (q11EdgeS001G007082F04LogDown + (1 : Rat))) = N3.frac (-140372677643) (959138950133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G007082F04LogDown = ((q11EdgeS001G007082F04LogDown - (1 : Rat)) / (q11EdgeS001G007082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G007082F04LogDown = N3.frac (-140372677643) (959138950133) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G007082F04LogY = N3.frac (-140372677643) (959138950133) := rfl
  have hInt23 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140372677643 : Int) * 959138950133 = (-140372677643 : Int) * 959138950133 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G007082F04LogDown = q11EdgeS001G007082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G007082F04LogH0 : Rat := ((29864668214743314329339431963582856558879777239139819275051065453900114709152354600344299481843134321947963662747588134076 : Rat) / 29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205)
def q11EdgeS001G007082F04LogH1 : Rat := ((10883660335092248034142518045259198892169851841832599800119823199919498919607650764081139365921679 : Rat) / 32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845)
def q11EdgeS001G007082F04LogH2 : Rat := ((7116012813900324064275851594949388021077065207071994547098717277459847136 : Rat) / 35034964414254612664287857147088621187375576738553133185417689367772919605)
def q11EdgeS001G007082F04LogH3 : Rat := ((1106549204132119329950736380002882664219294920507 : Rat) / 7616731049748591225816587355302192458766617506489)
def q11EdgeS001G007082F04LogH4 : Rat := ((936069379994778036019420 : Rat) / 8279527730960101146459201)
def q11EdgeS001G007082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082F04LogP1 : Rat := ((19704488628665592035449 : Rat) / 919947525662233460717689)
def q11EdgeS001G007082F04LogP2 : Rat := ((388266872117211623771227399505597142872631601 : Rat) / 846303449972065691757398595033576939862957500721)
def q11EdgeS001G007082F04LogP3 : Rat := ((7650600166521154061379476235932225362441030132930727158264709623849 : Rat) / 778554764761213614761952381046413804163901705301180737453726430394953769)
def q11EdgeS001G007082F04LogP4 : Rat := ((150751163983683165061129176760552858301620111405938148603207432729839849730454595063823201 : Rat) / 716229529434620697122626313581130728886911944659143309096318144494154438457298594088634715519841)
def q11EdgeS001G007082F04LogP5 : Rat := ((2970474596474586877584272445574267284667546964221931547948307455984411786675591281807334766239663380417460652249 : Rat) / 658893583409605119577425461472367462168078398052945633334539804509169893077727976175618252169989101371223164426579167449)
def q11EdgeS001G007082F04LogP6 : Rat := ((58531682907973510253274391714924599929243659550865615947932137195857713895281477954656964766662228312503091472006528767242279069574801 : Rat) / 606147521732388668968603671708615592619400357176399744995472857547438813831434202085094454423246109350618534881882718095642333402817819647305361)
theorem q11EdgeS001G007082F04LogH6_exact : hsum (q11EdgeS001G007082F04LogY ^ 2) 6 0 = q11EdgeS001G007082F04LogH6 := by
  have hBridge1 : q11EdgeS001G007082F04LogY = N3.frac (-140372677643) (959138950133) := rfl
  have hInt2 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140372677643 : Int) * (-140372677643 : Int) * (919947525662233460717689 : Int) = (19704488628665592035449 : Int) * 959138950133 * 959138950133 := rfl
  have hBridge6 : (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) = N3.frac (19704488628665592035449) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F04LogY ^ 2) = (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) := pow_two q11EdgeS001G007082F04LogY
  have hBridge8 : (q11EdgeS001G007082F04LogY ^ 2) = N3.frac (19704488628665592035449) (919947525662233460717689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G007082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G007082F04LogH5_exact : hsum (q11EdgeS001G007082F04LogY ^ 2) 5 1 = q11EdgeS001G007082F04LogH5 := by
  have hBridge1 : q11EdgeS001G007082F04LogY = N3.frac (-140372677643) (959138950133) := rfl
  have hInt2 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140372677643 : Int) * (-140372677643 : Int) * (919947525662233460717689 : Int) = (19704488628665592035449 : Int) * 959138950133 * 959138950133 := rfl
  have hBridge6 : (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) = N3.frac (19704488628665592035449) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F04LogY ^ 2) = (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) := pow_two q11EdgeS001G007082F04LogY
  have hBridge8 : (q11EdgeS001G007082F04LogY ^ 2) = N3.frac (19704488628665592035449) (919947525662233460717689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19704488628665592035449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 919947525662233460717689 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH6)) = q11EdgeS001G007082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F04LogY ^ 2) 5 0 q11EdgeS001G007082F04LogH6 q11EdgeS001G007082F04LogH5 q11EdgeS001G007082F04LogH6_exact hBridge32
theorem q11EdgeS001G007082F04LogH4_exact : hsum (q11EdgeS001G007082F04LogY ^ 2) 4 2 = q11EdgeS001G007082F04LogH4 := by
  have hBridge1 : q11EdgeS001G007082F04LogY = N3.frac (-140372677643) (959138950133) := rfl
  have hInt2 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140372677643 : Int) * (-140372677643 : Int) * (919947525662233460717689 : Int) = (19704488628665592035449 : Int) * 959138950133 * 959138950133 := rfl
  have hBridge6 : (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) = N3.frac (19704488628665592035449) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F04LogY ^ 2) = (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) := pow_two q11EdgeS001G007082F04LogY
  have hBridge8 : (q11EdgeS001G007082F04LogY ^ 2) = N3.frac (19704488628665592035449) (919947525662233460717689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F04LogH4 = N3.frac (936069379994778036019420) (8279527730960101146459201) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19704488628665592035449 : Int) * (1 : Int) * (919947525662233460717689 : Int) = (1791317148060508366859 : Int) * 919947525662233460717689 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH5) = N3.frac (1791317148060508366859) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8279527730960101146459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 919947525662233460717689 + (1791317148060508366859 : Int) * 9) * (8279527730960101146459201 : Int) = (936069379994778036019420 : Int) * 9 * 919947525662233460717689 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH5)) = N3.frac (936069379994778036019420) (8279527730960101146459201) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8279527730960101146459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8279527730960101146459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (936069379994778036019420 : Int) * 8279527730960101146459201 = (936069379994778036019420 : Int) * 8279527730960101146459201 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH5)) = q11EdgeS001G007082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F04LogY ^ 2) 4 1 q11EdgeS001G007082F04LogH5 q11EdgeS001G007082F04LogH4 q11EdgeS001G007082F04LogH5_exact hBridge32
theorem q11EdgeS001G007082F04LogH3_exact : hsum (q11EdgeS001G007082F04LogY ^ 2) 3 3 = q11EdgeS001G007082F04LogH3 := by
  have hBridge1 : q11EdgeS001G007082F04LogY = N3.frac (-140372677643) (959138950133) := rfl
  have hInt2 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140372677643 : Int) * (-140372677643 : Int) * (919947525662233460717689 : Int) = (19704488628665592035449 : Int) * 959138950133 * 959138950133 := rfl
  have hBridge6 : (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) = N3.frac (19704488628665592035449) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F04LogY ^ 2) = (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) := pow_two q11EdgeS001G007082F04LogY
  have hBridge8 : (q11EdgeS001G007082F04LogY ^ 2) = N3.frac (19704488628665592035449) (919947525662233460717689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F04LogH3 = N3.frac (1106549204132119329950736380002882664219294920507) (7616731049748591225816587355302192458766617506489) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F04LogH4 = N3.frac (936069379994778036019420) (8279527730960101146459201) := rfl
  have hInt19 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8279527730960101146459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7616731049748591225816587355302192458766617506489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19704488628665592035449 : Int) * (936069379994778036019420 : Int) * (7616731049748591225816587355302192458766617506489 : Int) = (18444768453749154834081043531140884395492419580 : Int) * 919947525662233460717689 * 8279527730960101146459201 := rfl
  have hBridge23 : ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH4) = N3.frac (18444768453749154834081043531140884395492419580) (7616731049748591225816587355302192458766617506489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7616731049748591225816587355302192458766617506489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7616731049748591225816587355302192458766617506489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7616731049748591225816587355302192458766617506489 + (18444768453749154834081043531140884395492419580 : Int) * 7) * (7616731049748591225816587355302192458766617506489 : Int) = (1106549204132119329950736380002882664219294920507 : Int) * 7 * 7616731049748591225816587355302192458766617506489 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH4)) = N3.frac (1106549204132119329950736380002882664219294920507) (7616731049748591225816587355302192458766617506489) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7616731049748591225816587355302192458766617506489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7616731049748591225816587355302192458766617506489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1106549204132119329950736380002882664219294920507 : Int) * 7616731049748591225816587355302192458766617506489 = (1106549204132119329950736380002882664219294920507 : Int) * 7616731049748591225816587355302192458766617506489 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH4)) = q11EdgeS001G007082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F04LogY ^ 2) 3 2 q11EdgeS001G007082F04LogH4 q11EdgeS001G007082F04LogH3 q11EdgeS001G007082F04LogH4_exact hBridge32
theorem q11EdgeS001G007082F04LogH2_exact : hsum (q11EdgeS001G007082F04LogY ^ 2) 2 4 = q11EdgeS001G007082F04LogH2 := by
  have hBridge1 : q11EdgeS001G007082F04LogY = N3.frac (-140372677643) (959138950133) := rfl
  have hInt2 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140372677643 : Int) * (-140372677643 : Int) * (919947525662233460717689 : Int) = (19704488628665592035449 : Int) * 959138950133 * 959138950133 := rfl
  have hBridge6 : (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) = N3.frac (19704488628665592035449) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F04LogY ^ 2) = (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) := pow_two q11EdgeS001G007082F04LogY
  have hBridge8 : (q11EdgeS001G007082F04LogY ^ 2) = N3.frac (19704488628665592035449) (919947525662233460717689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F04LogH2 = N3.frac (7116012813900324064275851594949388021077065207071994547098717277459847136) (35034964414254612664287857147088621187375576738553133185417689367772919605) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F04LogH3 = N3.frac (1106549204132119329950736380002882664219294920507) (7616731049748591225816587355302192458766617506489) := rfl
  have hInt19 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7616731049748591225816587355302192458766617506489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7006992882850922532857571429417724237475115347710626637083537873554583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19704488628665592035449 : Int) * (1106549204132119329950736380002882664219294920507 : Int) * (7006992882850922532857571429417724237475115347710626637083537873554583921 : Int) = (21803986209880306283656033106332756720389971872273582003035880781052643 : Int) * 919947525662233460717689 * 7616731049748591225816587355302192458766617506489 := rfl
  have hBridge23 : ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH3) = N3.frac (21803986209880306283656033106332756720389971872273582003035880781052643) (7006992882850922532857571429417724237475115347710626637083537873554583921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7006992882850922532857571429417724237475115347710626637083537873554583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35034964414254612664287857147088621187375576738553133185417689367772919605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7006992882850922532857571429417724237475115347710626637083537873554583921 + (21803986209880306283656033106332756720389971872273582003035880781052643 : Int) * 5) * (35034964414254612664287857147088621187375576738553133185417689367772919605 : Int) = (7116012813900324064275851594949388021077065207071994547098717277459847136 : Int) * 5 * 7006992882850922532857571429417724237475115347710626637083537873554583921 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH3)) = N3.frac (7116012813900324064275851594949388021077065207071994547098717277459847136) (35034964414254612664287857147088621187375576738553133185417689367772919605) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35034964414254612664287857147088621187375576738553133185417689367772919605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35034964414254612664287857147088621187375576738553133185417689367772919605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7116012813900324064275851594949388021077065207071994547098717277459847136 : Int) * 35034964414254612664287857147088621187375576738553133185417689367772919605 = (7116012813900324064275851594949388021077065207071994547098717277459847136 : Int) * 35034964414254612664287857147088621187375576738553133185417689367772919605 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH3)) = q11EdgeS001G007082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F04LogY ^ 2) 2 3 q11EdgeS001G007082F04LogH3 q11EdgeS001G007082F04LogH2 q11EdgeS001G007082F04LogH3_exact hBridge32
theorem q11EdgeS001G007082F04LogH1_exact : hsum (q11EdgeS001G007082F04LogY ^ 2) 1 5 = q11EdgeS001G007082F04LogH1 := by
  have hBridge1 : q11EdgeS001G007082F04LogY = N3.frac (-140372677643) (959138950133) := rfl
  have hInt2 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140372677643 : Int) * (-140372677643 : Int) * (919947525662233460717689 : Int) = (19704488628665592035449 : Int) * 959138950133 * 959138950133 := rfl
  have hBridge6 : (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) = N3.frac (19704488628665592035449) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F04LogY ^ 2) = (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) := pow_two q11EdgeS001G007082F04LogY
  have hBridge8 : (q11EdgeS001G007082F04LogY ^ 2) = N3.frac (19704488628665592035449) (919947525662233460717689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F04LogH1 = N3.frac (10883660335092248034142518045259198892169851841832599800119823199919498919607650764081139365921679) (32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F04LogH2 = N3.frac (7116012813900324064275851594949388021077065207071994547098717277459847136) (35034964414254612664287857147088621187375576738553133185417689367772919605) := rfl
  have hInt19 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35034964414254612664287857147088621187375576738553133185417689367772919605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19704488628665592035449 : Int) * (7116012813900324064275851594949388021077065207071994547098717277459847136 : Int) * (32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845 : Int) = (140217393572937577303123341542237958866172671945450163675051032507182342748171852751618633124064 : Int) * 919947525662233460717689 * 35034964414254612664287857147088621187375576738553133185417689367772919605 := rfl
  have hBridge23 : ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH2) = N3.frac (140217393572937577303123341542237958866172671945450163675051032507182342748171852751618633124064) (32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845 + (140217393572937577303123341542237958866172671945450163675051032507182342748171852751618633124064 : Int) * 3) * (32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845 : Int) = (10883660335092248034142518045259198892169851841832599800119823199919498919607650764081139365921679 : Int) * 3 * 32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH2)) = N3.frac (10883660335092248034142518045259198892169851841832599800119823199919498919607650764081139365921679) (32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10883660335092248034142518045259198892169851841832599800119823199919498919607650764081139365921679 : Int) * 32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845 = (10883660335092248034142518045259198892169851841832599800119823199919498919607650764081139365921679 : Int) * 32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH2)) = q11EdgeS001G007082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F04LogY ^ 2) 1 4 q11EdgeS001G007082F04LogH2 q11EdgeS001G007082F04LogH1 q11EdgeS001G007082F04LogH2_exact hBridge32
theorem q11EdgeS001G007082F04LogH0_exact : hsum (q11EdgeS001G007082F04LogY ^ 2) 0 6 = q11EdgeS001G007082F04LogH0 := by
  have hBridge1 : q11EdgeS001G007082F04LogY = N3.frac (-140372677643) (959138950133) := rfl
  have hInt2 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140372677643 : Int) * (-140372677643 : Int) * (919947525662233460717689 : Int) = (19704488628665592035449 : Int) * 959138950133 * 959138950133 := rfl
  have hBridge6 : (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) = N3.frac (19704488628665592035449) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F04LogY ^ 2) = (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) := pow_two q11EdgeS001G007082F04LogY
  have hBridge8 : (q11EdgeS001G007082F04LogY ^ 2) = N3.frac (19704488628665592035449) (919947525662233460717689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F04LogH0 = N3.frac (29864668214743314329339431963582856558879777239139819275051065453900114709152354600344299481843134321947963662747588134076) (29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F04LogH1 = N3.frac (10883660335092248034142518045259198892169851841832599800119823199919498919607650764081139365921679) (32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845) := rfl
  have hInt19 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19704488628665592035449 : Int) * (10883660335092248034142518045259198892169851841832599800119823199919498919607650764081139365921679 : Int) * (29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205 : Int) = (214456961311083948355286197326320761316249326757265774996774250987469520654595672441478134193624760242921263551525598871 : Int) * 919947525662233460717689 * 32230328824557931370518184111150882799911037509661448909334316502236949730578436733988562198392845 := rfl
  have hBridge23 : ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH1) = N3.frac (214456961311083948355286197326320761316249326757265774996774250987469520654595672441478134193624760242921263551525598871) (29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205 + (214456961311083948355286197326320761316249326757265774996774250987469520654595672441478134193624760242921263551525598871 : Int) * 1) * (29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205 : Int) = (29864668214743314329339431963582856558879777239139819275051065453900114709152354600344299481843134321947963662747588134076 : Int) * 1 * 29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH1)) = N3.frac (29864668214743314329339431963582856558879777239139819275051065453900114709152354600344299481843134321947963662747588134076) (29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29864668214743314329339431963582856558879777239139819275051065453900114709152354600344299481843134321947963662747588134076 : Int) * 29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205 = (29864668214743314329339431963582856558879777239139819275051065453900114709152354600344299481843134321947963662747588134076 : Int) * 29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082F04LogY ^ 2) * q11EdgeS001G007082F04LogH1)) = q11EdgeS001G007082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F04LogY ^ 2) 0 5 q11EdgeS001G007082F04LogH1 q11EdgeS001G007082F04LogH0 q11EdgeS001G007082F04LogH1_exact hBridge32
theorem q11EdgeS001G007082F04LogP0_exact : (q11EdgeS001G007082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G007082F04LogP0 := by
  have hBridge1 : q11EdgeS001G007082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G007082F04LogP1_exact : (q11EdgeS001G007082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G007082F04LogP1 := by
  have hBridge1 : q11EdgeS001G007082F04LogP1 = N3.frac (19704488628665592035449) (919947525662233460717689) := rfl
  have hBridge2 : q11EdgeS001G007082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082F04LogY = N3.frac (-140372677643) (959138950133) := rfl
  have hInt4 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140372677643 : Int) * (-140372677643 : Int) * (919947525662233460717689 : Int) = (19704488628665592035449 : Int) * 959138950133 * 959138950133 := rfl
  have hBridge8 : (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) = N3.frac (19704488628665592035449) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F04LogY ^ 2) = (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) := pow_two q11EdgeS001G007082F04LogY
  have hBridge10 : (q11EdgeS001G007082F04LogY ^ 2) = N3.frac (19704488628665592035449) (919947525662233460717689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19704488628665592035449 : Int) * (919947525662233460717689 : Int) = (19704488628665592035449 : Int) * 1 * 919947525662233460717689 := rfl
  have hBridge15 : (q11EdgeS001G007082F04LogP0 * (q11EdgeS001G007082F04LogY ^ 2)) = N3.frac (19704488628665592035449) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19704488628665592035449 : Int) * 919947525662233460717689 = (19704488628665592035449 : Int) * 919947525662233460717689 := rfl
  have hBridge19 : (q11EdgeS001G007082F04LogP0 * (q11EdgeS001G007082F04LogY ^ 2)) = q11EdgeS001G007082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F04LogY ^ 2) 0 q11EdgeS001G007082F04LogP0 q11EdgeS001G007082F04LogP1 q11EdgeS001G007082F04LogP0_exact hBridge19
theorem q11EdgeS001G007082F04LogP2_exact : (q11EdgeS001G007082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G007082F04LogP2 := by
  have hBridge1 : q11EdgeS001G007082F04LogP2 = N3.frac (388266872117211623771227399505597142872631601) (846303449972065691757398595033576939862957500721) := rfl
  have hBridge2 : q11EdgeS001G007082F04LogP1 = N3.frac (19704488628665592035449) (919947525662233460717689) := rfl
  have hBridge3 : q11EdgeS001G007082F04LogY = N3.frac (-140372677643) (959138950133) := rfl
  have hInt4 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140372677643 : Int) * (-140372677643 : Int) * (919947525662233460717689 : Int) = (19704488628665592035449 : Int) * 959138950133 * 959138950133 := rfl
  have hBridge8 : (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) = N3.frac (19704488628665592035449) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F04LogY ^ 2) = (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) := pow_two q11EdgeS001G007082F04LogY
  have hBridge10 : (q11EdgeS001G007082F04LogY ^ 2) = N3.frac (19704488628665592035449) (919947525662233460717689) := hBridge9.trans hBridge8
  have hInt11 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (846303449972065691757398595033576939862957500721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19704488628665592035449 : Int) * (19704488628665592035449 : Int) * (846303449972065691757398595033576939862957500721 : Int) = (388266872117211623771227399505597142872631601 : Int) * 919947525662233460717689 * 919947525662233460717689 := rfl
  have hBridge15 : (q11EdgeS001G007082F04LogP1 * (q11EdgeS001G007082F04LogY ^ 2)) = N3.frac (388266872117211623771227399505597142872631601) (846303449972065691757398595033576939862957500721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (846303449972065691757398595033576939862957500721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (846303449972065691757398595033576939862957500721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (388266872117211623771227399505597142872631601 : Int) * 846303449972065691757398595033576939862957500721 = (388266872117211623771227399505597142872631601 : Int) * 846303449972065691757398595033576939862957500721 := rfl
  have hBridge19 : (q11EdgeS001G007082F04LogP1 * (q11EdgeS001G007082F04LogY ^ 2)) = q11EdgeS001G007082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F04LogY ^ 2) 1 q11EdgeS001G007082F04LogP1 q11EdgeS001G007082F04LogP2 q11EdgeS001G007082F04LogP1_exact hBridge19
theorem q11EdgeS001G007082F04LogP3_exact : (q11EdgeS001G007082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G007082F04LogP3 := by
  have hBridge1 : q11EdgeS001G007082F04LogP3 = N3.frac (7650600166521154061379476235932225362441030132930727158264709623849) (778554764761213614761952381046413804163901705301180737453726430394953769) := rfl
  have hBridge2 : q11EdgeS001G007082F04LogP2 = N3.frac (388266872117211623771227399505597142872631601) (846303449972065691757398595033576939862957500721) := rfl
  have hBridge3 : q11EdgeS001G007082F04LogY = N3.frac (-140372677643) (959138950133) := rfl
  have hInt4 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140372677643 : Int) * (-140372677643 : Int) * (919947525662233460717689 : Int) = (19704488628665592035449 : Int) * 959138950133 * 959138950133 := rfl
  have hBridge8 : (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) = N3.frac (19704488628665592035449) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F04LogY ^ 2) = (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) := pow_two q11EdgeS001G007082F04LogY
  have hBridge10 : (q11EdgeS001G007082F04LogY ^ 2) = N3.frac (19704488628665592035449) (919947525662233460717689) := hBridge9.trans hBridge8
  have hInt11 : (846303449972065691757398595033576939862957500721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (778554764761213614761952381046413804163901705301180737453726430394953769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (388266872117211623771227399505597142872631601 : Int) * (19704488628665592035449 : Int) * (778554764761213614761952381046413804163901705301180737453726430394953769 : Int) = (7650600166521154061379476235932225362441030132930727158264709623849 : Int) * 846303449972065691757398595033576939862957500721 * 919947525662233460717689 := rfl
  have hBridge15 : (q11EdgeS001G007082F04LogP2 * (q11EdgeS001G007082F04LogY ^ 2)) = N3.frac (7650600166521154061379476235932225362441030132930727158264709623849) (778554764761213614761952381046413804163901705301180737453726430394953769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (778554764761213614761952381046413804163901705301180737453726430394953769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (778554764761213614761952381046413804163901705301180737453726430394953769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7650600166521154061379476235932225362441030132930727158264709623849 : Int) * 778554764761213614761952381046413804163901705301180737453726430394953769 = (7650600166521154061379476235932225362441030132930727158264709623849 : Int) * 778554764761213614761952381046413804163901705301180737453726430394953769 := rfl
  have hBridge19 : (q11EdgeS001G007082F04LogP2 * (q11EdgeS001G007082F04LogY ^ 2)) = q11EdgeS001G007082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F04LogY ^ 2) 2 q11EdgeS001G007082F04LogP2 q11EdgeS001G007082F04LogP3 q11EdgeS001G007082F04LogP2_exact hBridge19
theorem q11EdgeS001G007082F04LogP4_exact : (q11EdgeS001G007082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G007082F04LogP4 := by
  have hBridge1 : q11EdgeS001G007082F04LogP4 = N3.frac (150751163983683165061129176760552858301620111405938148603207432729839849730454595063823201) (716229529434620697122626313581130728886911944659143309096318144494154438457298594088634715519841) := rfl
  have hBridge2 : q11EdgeS001G007082F04LogP3 = N3.frac (7650600166521154061379476235932225362441030132930727158264709623849) (778554764761213614761952381046413804163901705301180737453726430394953769) := rfl
  have hBridge3 : q11EdgeS001G007082F04LogY = N3.frac (-140372677643) (959138950133) := rfl
  have hInt4 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140372677643 : Int) * (-140372677643 : Int) * (919947525662233460717689 : Int) = (19704488628665592035449 : Int) * 959138950133 * 959138950133 := rfl
  have hBridge8 : (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) = N3.frac (19704488628665592035449) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F04LogY ^ 2) = (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) := pow_two q11EdgeS001G007082F04LogY
  have hBridge10 : (q11EdgeS001G007082F04LogY ^ 2) = N3.frac (19704488628665592035449) (919947525662233460717689) := hBridge9.trans hBridge8
  have hInt11 : (778554764761213614761952381046413804163901705301180737453726430394953769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (716229529434620697122626313581130728886911944659143309096318144494154438457298594088634715519841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7650600166521154061379476235932225362441030132930727158264709623849 : Int) * (19704488628665592035449 : Int) * (716229529434620697122626313581130728886911944659143309096318144494154438457298594088634715519841 : Int) = (150751163983683165061129176760552858301620111405938148603207432729839849730454595063823201 : Int) * 778554764761213614761952381046413804163901705301180737453726430394953769 * 919947525662233460717689 := rfl
  have hBridge15 : (q11EdgeS001G007082F04LogP3 * (q11EdgeS001G007082F04LogY ^ 2)) = N3.frac (150751163983683165061129176760552858301620111405938148603207432729839849730454595063823201) (716229529434620697122626313581130728886911944659143309096318144494154438457298594088634715519841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (716229529434620697122626313581130728886911944659143309096318144494154438457298594088634715519841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (716229529434620697122626313581130728886911944659143309096318144494154438457298594088634715519841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150751163983683165061129176760552858301620111405938148603207432729839849730454595063823201 : Int) * 716229529434620697122626313581130728886911944659143309096318144494154438457298594088634715519841 = (150751163983683165061129176760552858301620111405938148603207432729839849730454595063823201 : Int) * 716229529434620697122626313581130728886911944659143309096318144494154438457298594088634715519841 := rfl
  have hBridge19 : (q11EdgeS001G007082F04LogP3 * (q11EdgeS001G007082F04LogY ^ 2)) = q11EdgeS001G007082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F04LogY ^ 2) 3 q11EdgeS001G007082F04LogP3 q11EdgeS001G007082F04LogP4 q11EdgeS001G007082F04LogP3_exact hBridge19
theorem q11EdgeS001G007082F04LogP5_exact : (q11EdgeS001G007082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G007082F04LogP5 := by
  have hBridge1 : q11EdgeS001G007082F04LogP5 = N3.frac (2970474596474586877584272445574267284667546964221931547948307455984411786675591281807334766239663380417460652249) (658893583409605119577425461472367462168078398052945633334539804509169893077727976175618252169989101371223164426579167449) := rfl
  have hBridge2 : q11EdgeS001G007082F04LogP4 = N3.frac (150751163983683165061129176760552858301620111405938148603207432729839849730454595063823201) (716229529434620697122626313581130728886911944659143309096318144494154438457298594088634715519841) := rfl
  have hBridge3 : q11EdgeS001G007082F04LogY = N3.frac (-140372677643) (959138950133) := rfl
  have hInt4 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140372677643 : Int) * (-140372677643 : Int) * (919947525662233460717689 : Int) = (19704488628665592035449 : Int) * 959138950133 * 959138950133 := rfl
  have hBridge8 : (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) = N3.frac (19704488628665592035449) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F04LogY ^ 2) = (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) := pow_two q11EdgeS001G007082F04LogY
  have hBridge10 : (q11EdgeS001G007082F04LogY ^ 2) = N3.frac (19704488628665592035449) (919947525662233460717689) := hBridge9.trans hBridge8
  have hInt11 : (716229529434620697122626313581130728886911944659143309096318144494154438457298594088634715519841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658893583409605119577425461472367462168078398052945633334539804509169893077727976175618252169989101371223164426579167449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150751163983683165061129176760552858301620111405938148603207432729839849730454595063823201 : Int) * (19704488628665592035449 : Int) * (658893583409605119577425461472367462168078398052945633334539804509169893077727976175618252169989101371223164426579167449 : Int) = (2970474596474586877584272445574267284667546964221931547948307455984411786675591281807334766239663380417460652249 : Int) * 716229529434620697122626313581130728886911944659143309096318144494154438457298594088634715519841 * 919947525662233460717689 := rfl
  have hBridge15 : (q11EdgeS001G007082F04LogP4 * (q11EdgeS001G007082F04LogY ^ 2)) = N3.frac (2970474596474586877584272445574267284667546964221931547948307455984411786675591281807334766239663380417460652249) (658893583409605119577425461472367462168078398052945633334539804509169893077727976175618252169989101371223164426579167449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (658893583409605119577425461472367462168078398052945633334539804509169893077727976175618252169989101371223164426579167449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (658893583409605119577425461472367462168078398052945633334539804509169893077727976175618252169989101371223164426579167449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2970474596474586877584272445574267284667546964221931547948307455984411786675591281807334766239663380417460652249 : Int) * 658893583409605119577425461472367462168078398052945633334539804509169893077727976175618252169989101371223164426579167449 = (2970474596474586877584272445574267284667546964221931547948307455984411786675591281807334766239663380417460652249 : Int) * 658893583409605119577425461472367462168078398052945633334539804509169893077727976175618252169989101371223164426579167449 := rfl
  have hBridge19 : (q11EdgeS001G007082F04LogP4 * (q11EdgeS001G007082F04LogY ^ 2)) = q11EdgeS001G007082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F04LogY ^ 2) 4 q11EdgeS001G007082F04LogP4 q11EdgeS001G007082F04LogP5 q11EdgeS001G007082F04LogP4_exact hBridge19
theorem q11EdgeS001G007082F04LogP6_exact : (q11EdgeS001G007082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G007082F04LogP6 := by
  have hBridge1 : q11EdgeS001G007082F04LogP6 = N3.frac (58531682907973510253274391714924599929243659550865615947932137195857713895281477954656964766662228312503091472006528767242279069574801) (606147521732388668968603671708615592619400357176399744995472857547438813831434202085094454423246109350618534881882718095642333402817819647305361) := rfl
  have hBridge2 : q11EdgeS001G007082F04LogP5 = N3.frac (2970474596474586877584272445574267284667546964221931547948307455984411786675591281807334766239663380417460652249) (658893583409605119577425461472367462168078398052945633334539804509169893077727976175618252169989101371223164426579167449) := rfl
  have hBridge3 : q11EdgeS001G007082F04LogY = N3.frac (-140372677643) (959138950133) := rfl
  have hInt4 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140372677643 : Int) * (-140372677643 : Int) * (919947525662233460717689 : Int) = (19704488628665592035449 : Int) * 959138950133 * 959138950133 := rfl
  have hBridge8 : (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) = N3.frac (19704488628665592035449) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F04LogY ^ 2) = (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) := pow_two q11EdgeS001G007082F04LogY
  have hBridge10 : (q11EdgeS001G007082F04LogY ^ 2) = N3.frac (19704488628665592035449) (919947525662233460717689) := hBridge9.trans hBridge8
  have hInt11 : (658893583409605119577425461472367462168078398052945633334539804509169893077727976175618252169989101371223164426579167449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (606147521732388668968603671708615592619400357176399744995472857547438813831434202085094454423246109350618534881882718095642333402817819647305361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2970474596474586877584272445574267284667546964221931547948307455984411786675591281807334766239663380417460652249 : Int) * (19704488628665592035449 : Int) * (606147521732388668968603671708615592619400357176399744995472857547438813831434202085094454423246109350618534881882718095642333402817819647305361 : Int) = (58531682907973510253274391714924599929243659550865615947932137195857713895281477954656964766662228312503091472006528767242279069574801 : Int) * 658893583409605119577425461472367462168078398052945633334539804509169893077727976175618252169989101371223164426579167449 * 919947525662233460717689 := rfl
  have hBridge15 : (q11EdgeS001G007082F04LogP5 * (q11EdgeS001G007082F04LogY ^ 2)) = N3.frac (58531682907973510253274391714924599929243659550865615947932137195857713895281477954656964766662228312503091472006528767242279069574801) (606147521732388668968603671708615592619400357176399744995472857547438813831434202085094454423246109350618534881882718095642333402817819647305361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (606147521732388668968603671708615592619400357176399744995472857547438813831434202085094454423246109350618534881882718095642333402817819647305361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (606147521732388668968603671708615592619400357176399744995472857547438813831434202085094454423246109350618534881882718095642333402817819647305361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58531682907973510253274391714924599929243659550865615947932137195857713895281477954656964766662228312503091472006528767242279069574801 : Int) * 606147521732388668968603671708615592619400357176399744995472857547438813831434202085094454423246109350618534881882718095642333402817819647305361 = (58531682907973510253274391714924599929243659550865615947932137195857713895281477954656964766662228312503091472006528767242279069574801 : Int) * 606147521732388668968603671708615592619400357176399744995472857547438813831434202085094454423246109350618534881882718095642333402817819647305361 := rfl
  have hBridge19 : (q11EdgeS001G007082F04LogP5 * (q11EdgeS001G007082F04LogY ^ 2)) = q11EdgeS001G007082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F04LogY ^ 2) 5 q11EdgeS001G007082F04LogP5 q11EdgeS001G007082F04LogP6 q11EdgeS001G007082F04LogP5_exact hBridge19
def q11EdgeS001G007082F04LogPositive : QI := ⟨((2124289647811 : Rat) / 549755813888), ((531072411961 : Rat) / 137438953472)⟩
theorem q11EdgeS001G007082F04LogPositive_exact : logPos q11EdgeS001G007082F04LogArgument q11EdgeS001G007082F04LogK = q11EdgeS001G007082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G007082F04LogArgument q11EdgeS001G007082F04LogK q11EdgeS001G007082F04LogDown q11EdgeS001G007082F04LogUp q11EdgeS001G007082F04LogY q11EdgeS001G007082F04LogH0 q11EdgeS001G007082F04LogP6 q11EdgeS001G007082F04LogPositive
    q11EdgeS001G007082F04LogDown_exact q11EdgeS001G007082F04LogUp_exact q11EdgeS001G007082F04LogY_exact q11EdgeS001G007082F04LogH0_exact q11EdgeS001G007082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F04LogDown = N3.frac (409383136245) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G007082F04LogUp = N3.frac (818766272491) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G007082F04LogY = N3.frac (-140372677643) (959138950133) := rfl
  have hBridge7 : q11EdgeS001G007082F04LogH0 = N3.frac (29864668214743314329339431963582856558879777239139819275051065453900114709152354600344299481843134321947963662747588134076) (29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205) := rfl
  have hBridge8 : q11EdgeS001G007082F04LogP6 = N3.frac (58531682907973510253274391714924599929243659550865615947932137195857713895281477954656964766662228312503091472006528767242279069574801) (606147521732388668968603671708615592619400357176399744995472857547438813831434202085094454423246109350618534881882718095642333402817819647305361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409383136245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409383136244 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G007082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959138950133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959138950132 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140372677643 : Int) * 1 < (0 : Int) * 959138950133 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140372677642 rfl
  have hBridge16 : q11EdgeS001G007082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G007082F04LogY) = N3.frac (140372677643) (959138950133) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140372677643) (959138950133))
  have hInt18 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28438672492838651440481720177565130562424613981254243574707777422863092177805674385532039706833210808266119348177162903243938051932265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140372677643 : Int) * (29864668214743314329339431963582856558879777239139819275051065453900114709152354600344299481843134321947963662747588134076 : Int) * (28438672492838651440481720177565130562424613981254243574707777422863092177805674385532039706833210808266119348177162903243938051932265 : Int) = (-4192183444223311562341786820152746839060739219581422373702021163324014279188566174088558447977418225667550883051144756820382211662868 : Int) * 959138950133 * 29650211253432230380984145766256535797563527912382553500054291202912645188497758927902821347649509561705042399196062535205 := rfl
  have hBridge22 : (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogH0) = N3.frac (-4192183444223311562341786820152746839060739219581422373702021163324014279188566174088558447977418225667550883051144756820382211662868) (28438672492838651440481720177565130562424613981254243574707777422863092177805674385532039706833210808266119348177162903243938051932265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28438672492838651440481720177565130562424613981254243574707777422863092177805674385532039706833210808266119348177162903243938051932265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28438672492838651440481720177565130562424613981254243574707777422863092177805674385532039706833210808266119348177162903243938051932265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4192183444223311562341786820152746839060739219581422373702021163324014279188566174088558447977418225667550883051144756820382211662868 : Int) * (28438672492838651440481720177565130562424613981254243574707777422863092177805674385532039706833210808266119348177162903243938051932265 : Int) = (-8384366888446623124683573640305493678121478439162844747404042326648028558377132348177116895954836451335101766102289513640764423325736 : Int) * 1 * 28438672492838651440481720177565130562424613981254243574707777422863092177805674385532039706833210808266119348177162903243938051932265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogH0)) = N3.frac (-8384366888446623124683573640305493678121478439162844747404042326648028558377132348177116895954836451335101766102289513640764423325736) (28438672492838651440481720177565130562424613981254243574707777422863092177805674385532039706833210808266119348177162903243938051932265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (606147521732388668968603671708615592619400357176399744995472857547438813831434202085094454423246109350618534881882718095642333402817819647305361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (581379697620123069336851801621570553795845282030177263699686757425947929141336639821566054543652691352429175940779629396690788742249040920380604292002563013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140372677643 : Int) * (58531682907973510253274391714924599929243659550865615947932137195857713895281477954656964766662228312503091472006528767242279069574801 : Int) * (581379697620123069336851801621570553795845282030177263699686757425947929141336639821566054543652691352429175940779629396690788742249040920380604292002563013 : Int) = (8216249056743258389166041473426020817918460830935297269071717767034184827517268763677673085835485687975064325640914821035506617914069509848874043 : Int) * 959138950133 * 606147521732388668968603671708615592619400357176399744995472857547438813831434202085094454423246109350618534881882718095642333402817819647305361 := rfl
  have hBridge32 : ((-q11EdgeS001G007082F04LogY) * q11EdgeS001G007082F04LogP6) = N3.frac (8216249056743258389166041473426020817918460830935297269071717767034184827517268763677673085835485687975064325640914821035506617914069509848874043) (581379697620123069336851801621570553795845282030177263699686757425947929141336639821566054543652691352429175940779629396690788742249040920380604292002563013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959138950133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140372677643 : Int) * (-140372677643 : Int) * (919947525662233460717689 : Int) = (19704488628665592035449 : Int) * 959138950133 * 959138950133 := rfl
  have hBridge37 : (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) = N3.frac (19704488628665592035449) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G007082F04LogY ^ 2) = (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogY) := pow_two q11EdgeS001G007082F04LogY
  have hBridge39 : (q11EdgeS001G007082F04LogY ^ 2) = N3.frac (19704488628665592035449) (919947525662233460717689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 919947525662233460717689 - (19704488628665592035449 : Int) * 1) * (919947525662233460717689 : Int) = (900243037033567868682240 : Int) * 1 * 919947525662233460717689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G007082F04LogY ^ 2)) = N3.frac (900243037033567868682240) (919947525662233460717689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (581379697620123069336851801621570553795845282030177263699686757425947929141336639821566054543652691352429175940779629396690788742249040920380604292002563013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (919947525662233460717689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (568927042092356754388900605200038982242363204713361137373665144444551939663809040754111148917661850265107348316120215356519872283607619229453082511361966080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900243037033567868682240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8216249056743258389166041473426020817918460830935297269071717767034184827517268763677673085835485687975064325640914821035506617914069509848874043 : Int) * 919947525662233460717689 * (568927042092356754388900605200038982242363204713361137373665144444551939663809040754111148917661850265107348316120215356519872283607619229453082511361966080 : Int) = (8216249056743258389166041473426020817918460830935297269071717767034184827517268763677673085835485687975064325640914821035506617914069509848874043 : Int) * 581379697620123069336851801621570553795845282030177263699686757425947929141336639821566054543652691352429175940779629396690788742249040920380604292002563013 * (900243037033567868682240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G007082F04LogY) * q11EdgeS001G007082F04LogP6) / ((1 : Rat) - (q11EdgeS001G007082F04LogY ^ 2))) = N3.frac (8216249056743258389166041473426020817918460830935297269071717767034184827517268763677673085835485687975064325640914821035506617914069509848874043) (568927042092356754388900605200038982242363204713361137373665144444551939663809040754111148917661850265107348316120215356519872283607619229453082511361966080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (568927042092356754388900605200038982242363204713361137373665144444551939663809040754111148917661850265107348316120215356519872283607619229453082511361966080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (284463521046178377194450302600019491121181602356680568686832572222275969831904520377055574458830925132553674158060107678259936141803809614726541255680983040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8216249056743258389166041473426020817918460830935297269071717767034184827517268763677673085835485687975064325640914821035506617914069509848874043 : Int) * (284463521046178377194450302600019491121181602356680568686832572222275969831904520377055574458830925132553674158060107678259936141803809614726541255680983040 : Int) = (8216249056743258389166041473426020817918460830935297269071717767034184827517268763677673085835485687975064325640914821035506617914069509848874043 : Int) * 1 * 568927042092356754388900605200038982242363204713361137373665144444551939663809040754111148917661850265107348316120215356519872283607619229453082511361966080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G007082F04LogY) * q11EdgeS001G007082F04LogP6) / ((1 : Rat) - (q11EdgeS001G007082F04LogY ^ 2)))) = N3.frac (8216249056743258389166041473426020817918460830935297269071717767034184827517268763677673085835485687975064325640914821035506617914069509848874043) (284463521046178377194450302600019491121181602356680568686832572222275969831904520377055574458830925132553674158060107678259936141803809614726541255680983040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G007082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G007082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G007082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G007082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((818766272491 : Int) * 549755813888 - (409383136245 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G007082F04LogUp - q11EdgeS001G007082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818766272490 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409383136245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (818766272490 : Int) = (1 : Int) * 1099511627776 * (409383136245 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G007082F04LogUp - q11EdgeS001G007082F04LogDown) / q11EdgeS001G007082F04LogDown) = N3.frac (1) (818766272490) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (28438672492838651440481720177565130562424613981254243574707777422863092177805674385532039706833210808266119348177162903243938051932265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (284463521046178377194450302600019491121181602356680568686832572222275969831904520377055574458830925132553674158060107678259936141803809614726541255680983040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8384366888446623124683573640305493678121478439162844747404042326648028558377132348177116895954836451335101766102289513640764423325736 : Int) * 284463521046178377194450302600019491121181602356680568686832572222275969831904520377055574458830925132553674158060107678259936141803809614726541255680983040 - (8216249056743258389166041473426020817918460830935297269071717767034184827517268763677673085835485687975064325640914821035506617914069509848874043 : Int) * 28438672492838651440481720177565130562424613981254243574707777422863092177805674385532039706833210808266119348177162903243938051932265) * (853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120 : Int) = (-251598930399944531865385356301855229049829921681289228363965051258481109814850193099688273119957994443924878186465909804361512771560439662668926770233226417 : Int) * 28438672492838651440481720177565130562424613981254243574707777422863092177805674385532039706833210808266119348177162903243938051932265 * 284463521046178377194450302600019491121181602356680568686832572222275969831904520377055574458830925132553674158060107678259936141803809614726541255680983040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082F04LogY) * q11EdgeS001G007082F04LogP6) / ((1 : Rat) - (q11EdgeS001G007082F04LogY ^ 2))))) = N3.frac (-251598930399944531865385356301855229049829921681289228363965051258481109814850193099688273119957994443924878186465909804361512771560439662668926770233226417) (853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G007082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (81385666192868722112975207118993613563875656802181406599092265764887610387393337357632324540757443942800619361322433761098843424359457859437906624512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-251598930399944531865385356301855229049829921681289228363965051258481109814850193099688273119957994443924878186465909804361512771560439662668926770233226417 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120) * (81385666192868722112975207118993613563875656802181406599092265764887610387393337357632324540757443942800619361322433761098843424359457859437906624512000000000000000000000 : Int) = (314479126561707799953757850379355752753753352078783807392314986487642596124536321536071614067682538181231840551638859865019935156393179653491934159601305481915469859386399 : Int) * 853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082F04LogY) * q11EdgeS001G007082F04LogP6) / ((1 : Rat) - (q11EdgeS001G007082F04LogY ^ 2))))) + ((q11EdgeS001G007082F04LogK : Rat) * L2.lo)) = N3.frac (314479126561707799953757850379355752753753352078783807392314986487642596124536321536071614067682538181231840551638859865019935156393179653491934159601305481915469859386399) (81385666192868722112975207118993613563875656802181406599092265764887610387393337357632324540757443942800619361322433761098843424359457859437906624512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (28438672492838651440481720177565130562424613981254243574707777422863092177805674385532039706833210808266119348177162903243938051932265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (284463521046178377194450302600019491121181602356680568686832572222275969831904520377055574458830925132553674158060107678259936141803809614726541255680983040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8384366888446623124683573640305493678121478439162844747404042326648028558377132348177116895954836451335101766102289513640764423325736 : Int) * 284463521046178377194450302600019491121181602356680568686832572222275969831904520377055574458830925132553674158060107678259936141803809614726541255680983040 + (8216249056743258389166041473426020817918460830935297269071717767034184827517268763677673085835485687975064325640914821035506617914069509848874043 : Int) * 28438672492838651440481720177565130562424613981254243574707777422863092177805674385532039706833210808266119348177162903243938051932265) * (853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120 : Int) = (-251598930350647037524925805966858980209273796773778463378353267644050803212645084134584660537891955928911964058615523850516023845347399955184509711139982159 : Int) * 28438672492838651440481720177565130562424613981254243574707777422863092177805674385532039706833210808266119348177162903243938051932265 * 284463521046178377194450302600019491121181602356680568686832572222275969831904520377055574458830925132553674158060107678259936141803809614726541255680983040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082F04LogY) * q11EdgeS001G007082F04LogP6) / ((1 : Rat) - (q11EdgeS001G007082F04LogY ^ 2))))) = N3.frac (-251598930350647037524925805966858980209273796773778463378353267644050803212645084134584660537891955928911964058615523850516023845347399955184509711139982159) (853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818766272490 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-251598930350647037524925805966858980209273796773778463378353267644050803212645084134584660537891955928911964058615523850516023845347399955184509711139982159 : Int) * 818766272490 + (1 : Int) * 853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120) * (853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120 : Int) = (-251598930349604749155446153255250555431473557425080148255026024267286318632053774109290932209110430543516575743751082599825858495941557811241691340731829071 : Int) * 853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120 * 818766272490 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082F04LogY) * q11EdgeS001G007082F04LogP6) / ((1 : Rat) - (q11EdgeS001G007082F04LogY ^ 2))))) + ((q11EdgeS001G007082F04LogUp - q11EdgeS001G007082F04LogDown) / q11EdgeS001G007082F04LogDown)) = N3.frac (-251598930349604749155446153255250555431473557425080148255026024267286318632053774109290932209110430543516575743751082599825858495941557811241691340731829071) (853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G007082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (81385666192868722112975207118993613563875656802181406599092265764887610387393337357632324540757443942800619361322433761098843424359457859437906624512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-251598930349604749155446153255250555431473557425080148255026024267286318632053774109290932209110430543516575743751082599825858495941557811241691340731829071 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120) * (81385666192868722112975207118993613563875656802181406599092265764887610387393337357632324540757443942800619361322433761098843424359457859437906624512000000000000000000000 : Int) = (314479126566508575740640207635809828033738443259872200694194897513034655586049784107253703717628926928179634777615211017146401946636706473640012532561764801894668099914721 : Int) * 853390563138535131583350907800058473363544807070041706060497716666827909495713561131166723376492775397661022474180323034779808425411428844179623767042949120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082F04LogY) * q11EdgeS001G007082F04LogP6) / ((1 : Rat) - (q11EdgeS001G007082F04LogY ^ 2))))) + ((q11EdgeS001G007082F04LogUp - q11EdgeS001G007082F04LogDown) / q11EdgeS001G007082F04LogDown)) + ((q11EdgeS001G007082F04LogK : Rat) * L2.hi)) = N3.frac (314479126566508575740640207635809828033738443259872200694194897513034655586049784107253703717628926928179634777615211017146401946636706473640012532561764801894668099914721) (81385666192868722112975207118993613563875656802181406599092265764887610387393337357632324540757443942800619361322433761098843424359457859437906624512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (81385666192868722112975207118993613563875656802181406599092265764887610387393337357632324540757443942800619361322433761098843424359457859437906624512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248579295622 : Int) * 81385666192868722112975207118993613563875656802181406599092265764887610387393337357632324540757443942800619361322433761098843424359457859437906624512000000000000000000000 ≤ (314479126561707799953757850379355752753753352078783807392314986487642596124536321536071614067682538181231840551638859865019935156393179653491934159601305481915469859386399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12647443372610630380656163741839556755524018478511597973126974137124325816064981035522374800485633660327455528748125911862184890826958694449370109046395529805397045018624 rfl
  have hInt115 : (314479126561707799953757850379355752753753352078783807392314986487642596124536321536071614067682538181231840551638859865019935156393179653491934159601305481915469859386399 : Int) * 1099511627776 < ((4248579295622 : Int)+1) * 81385666192868722112975207118993613563875656802181406599092265764887610387393337357632324540757443942800619361322433761098843424359457859437906624512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68738222820258091732319043377154056808351638323669808625965291627763284571328356322109949740271810282473163832574307849236658533532499164988536515465604470194602954981375 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082F04LogY) * q11EdgeS001G007082F04LogP6) / ((1 : Rat) - (q11EdgeS001G007082F04LogY ^ 2))))) + ((q11EdgeS001G007082F04LogK : Rat) * L2.lo))) = N3.frac (4248579295622) 1099511627776 := root129_rdn_cert (4248579295622 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (81385666192868722112975207118993613563875656802181406599092265764887610387393337357632324540757443942800619361322433761098843424359457859437906624512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248579295688 : Int)-1) * 81385666192868722112975207118993613563875656802181406599092265764887610387393337357632324540757443942800619361322433761098843424359457859437906624512000000000000000000000 < (314479126566508575740640207635809828033738443259872200694194897513034655586049784107253703717628926928179634777615211017146401946636706473640012532561764801894668099914721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087940858771588297053493892505232633888033027196501435002266533078906813967712299137201940709958474239035198334435792703491775589043043161690510724691432495893494890495 rfl
  have hInt119 : (314479126566508575740640207635809828033738443259872200694194897513034655586049784107253703717628926928179634777615211017146401946636706473640012532561764801894668099914721 : Int) * 1099511627776 ≤ (4248579295688 : Int) * 81385666192868722112975207118993613563875656802181406599092265764887610387393337357632324540757443942800619361322433761098843424359457859437906624512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80297725334097133815921713226488380929987623774984905164089999231808703573425625058495122600047485468561584162987997968395351648770414816276216113787308567504106505109504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082F04LogY) * q11EdgeS001G007082F04LogP6) / ((1 : Rat) - (q11EdgeS001G007082F04LogY ^ 2))))) + ((q11EdgeS001G007082F04LogUp - q11EdgeS001G007082F04LogDown) / q11EdgeS001G007082F04LogDown)) + ((q11EdgeS001G007082F04LogK : Rat) * L2.hi))) = N3.frac (4248579295688) 1099511627776 := root129_rup_cert (4248579295688 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G007082F04LogPositive.lo = N3.frac (2124289647811) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G007082F04LogPositive.hi = N3.frac (531072411961) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248579295622 : Int) * 549755813888 = (2124289647811 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082F04LogY) * q11EdgeS001G007082F04LogP6) / ((1 : Rat) - (q11EdgeS001G007082F04LogY ^ 2))))) + ((q11EdgeS001G007082F04LogK : Rat) * L2.lo))) = q11EdgeS001G007082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248579295688 : Int) * 137438953472 = (531072411961 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G007082F04LogY * q11EdgeS001G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082F04LogY) * q11EdgeS001G007082F04LogP6) / ((1 : Rat) - (q11EdgeS001G007082F04LogY ^ 2))))) + ((q11EdgeS001G007082F04LogUp - q11EdgeS001G007082F04LogDown) / q11EdgeS001G007082F04LogDown)) + ((q11EdgeS001G007082F04LogK : Rat) * L2.hi))) = q11EdgeS001G007082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G007082F04LogValue : QI := ⟨((2124289647811 : Rat) / 549755813888), ((531072411961 : Rat) / 137438953472)⟩
theorem q11EdgeS001G007082F04LogValue_exact : logI q11EdgeS001G007082F04LogArgument = q11EdgeS001G007082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G007082F04LogArgument q11EdgeS001G007082F04LogK q11EdgeS001G007082F04LogPositive q11EdgeS001G007082F04LogValue q11EdgeS001G007082F04LogK_exact q11EdgeS001G007082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F04LogArgument = N3.frac (1194629482012976004852088438426301473727687081) (25066467579220602928519400240028702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25066467579220602928519400240028702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25066467579220602928519400240028702024999999 rfl
  have hInt7 : (0 : Int) * 25066467579220602928519400240028702025000000 < (1194629482012976004852088438426301473727687081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194629482012976004852088438426301473727687080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G007082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082F04LogPositive.lo = N3.frac (2124289647811) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G007082F04LogPositive.hi = N3.frac (531072411961) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G007082F04LogValue.lo = N3.frac (2124289647811) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G007082F04LogValue.hi = N3.frac (531072411961) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124289647811 : Int) * 549755813888 = (2124289647811 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G007082F04LogPositive.lo = q11EdgeS001G007082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (531072411961 : Int) * 137438953472 = (531072411961 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G007082F04LogPositive.hi = q11EdgeS001G007082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G007082F04AtanMagnitude : Rat := ((34560892875961914746509 : Rat) / 417331557950000000000)
def q11EdgeS001G007082F04AtanReduced : Rat := ((417331557950000000000 : Rat) / 34560892875961914746509)
def q11EdgeS001G007082F04AtanRatio : Rat := ((417331557950000000000 : Rat) / 34560892875961914746509)
def q11EdgeS001G007082F04AtanDown : Rat := ((13276882117 : Rat) / 1099511627776)
def q11EdgeS001G007082F04AtanUp : Rat := ((6638441059 : Rat) / 549755813888)
def q11EdgeS001G007082F04AtanIndex : Nat := 0
theorem q11EdgeS001G007082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G007082F04AtanArgument = q11EdgeS001G007082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G007082F04AtanArgument = N3.frac (34560892875961914746509) (417331557950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (0 : Int) * 417331557950000000000 ≤ (34560892875961914746509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34560892875961914746509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G007082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G007082F04AtanMagnitude = N3.frac (34560892875961914746509) (417331557950000000000) := rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34560892875961914746509 : Int) * 417331557950000000000 = (34560892875961914746509 : Int) * 417331557950000000000 := rfl
  have hBridge11 : q11EdgeS001G007082F04AtanArgument = q11EdgeS001G007082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G007082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G007082F04AtanMagnitude = q11EdgeS001G007082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G007082F04AtanMagnitude = N3.frac (34560892875961914746509) (417331557950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (1 : Int) * 417331557950000000000 < (34560892875961914746509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34143561318011914746508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G007082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34560892875961914746509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34560892875961914746509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 417331557950000000000 * (34560892875961914746509 : Int) = (417331557950000000000 : Int) * 1 * (34560892875961914746509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G007082F04AtanMagnitude) = N3.frac (417331557950000000000) (34560892875961914746509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G007082F04AtanReduced = N3.frac (417331557950000000000) (34560892875961914746509) := rfl
  have hInt14 : (34560892875961914746509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34560892875961914746509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (417331557950000000000 : Int) * 34560892875961914746509 = (417331557950000000000 : Int) * 34560892875961914746509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G007082F04AtanMagnitude) = q11EdgeS001G007082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G007082F04AtanIndex_exact : atIdx q11EdgeS001G007082F04AtanReduced = q11EdgeS001G007082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G007082F04AtanReduced = N3.frac (417331557950000000000) (34560892875961914746509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34560892875961914746509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34560892875961914746508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (417331557950000000000 : Int) * 8 < (1 : Int) * 34560892875961914746509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31222240412361914746508 rfl
  have hBridge13 : q11EdgeS001G007082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G007082F04AtanIndex]
theorem q11EdgeS001G007082F04AtanRatio_exact : (q11EdgeS001G007082F04AtanReduced - (q11EdgeS001G007082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G007082F04AtanReduced * ((q11EdgeS001G007082F04AtanIndex : Rat) / 4)) = q11EdgeS001G007082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G007082F04AtanReduced = N3.frac (417331557950000000000) (34560892875961914746509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G007082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G007082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G007082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G007082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34560892875961914746509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34560892875961914746509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((417331557950000000000 : Int) * 1 - (0 : Int) * 34560892875961914746509) * (34560892875961914746509 : Int) = (417331557950000000000 : Int) * 34560892875961914746509 * 1 := rfl
  have hBridge16 : (q11EdgeS001G007082F04AtanReduced - ((q11EdgeS001G007082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (417331557950000000000) (34560892875961914746509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34560892875961914746509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (417331557950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34560892875961914746509 * 1 := rfl
  have hBridge22 : (q11EdgeS001G007082F04AtanReduced * ((q11EdgeS001G007082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G007082F04AtanReduced * ((q11EdgeS001G007082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34560892875961914746509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34560892875961914746509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (417331557950000000000 : Int) * 1 * (34560892875961914746509 : Int) = (417331557950000000000 : Int) * 34560892875961914746509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082F04AtanReduced - ((q11EdgeS001G007082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082F04AtanReduced * ((q11EdgeS001G007082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (417331557950000000000) (34560892875961914746509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G007082F04AtanRatio = N3.frac (417331557950000000000) (34560892875961914746509) := rfl
  have hInt35 : (34560892875961914746509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34560892875961914746509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (417331557950000000000 : Int) * 34560892875961914746509 = (417331557950000000000 : Int) * 34560892875961914746509 := rfl
  have hBridge38 : ((q11EdgeS001G007082F04AtanReduced - ((q11EdgeS001G007082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082F04AtanReduced * ((q11EdgeS001G007082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G007082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G007082F04AtanDown_exact : rdn q11EdgeS001G007082F04AtanRatio = q11EdgeS001G007082F04AtanDown := by
  have hBridge1 : q11EdgeS001G007082F04AtanRatio = N3.frac (417331557950000000000) (34560892875961914746509) := rfl
  have hInt2 : 0 < (34560892875961914746509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13276882117 : Int) * 34560892875961914746509 ≤ (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31487128548196069720447 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 < ((13276882117 : Int)+1) * 34560892875961914746509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3073764327765845026061 rfl
  have hBridge5 : (rdn q11EdgeS001G007082F04AtanRatio) = N3.frac (13276882117) 1099511627776 := root129_rdn_cert (13276882117 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082F04AtanDown = N3.frac (13276882117) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13276882117 : Int) * 1099511627776 = (13276882117 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G007082F04AtanRatio) = q11EdgeS001G007082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G007082F04AtanUp_exact : rup q11EdgeS001G007082F04AtanRatio = q11EdgeS001G007082F04AtanUp := by
  have hBridge1 : q11EdgeS001G007082F04AtanRatio = N3.frac (417331557950000000000) (34560892875961914746509) := rfl
  have hInt2 : 0 < (34560892875961914746509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13276882118 : Int)-1) * 34560892875961914746509 < (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31487128548196069720446 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 ≤ (13276882118 : Int) * 34560892875961914746509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3073764327765845026062 rfl
  have hBridge5 : (rup q11EdgeS001G007082F04AtanRatio) = N3.frac (13276882118) 1099511627776 := root129_rup_cert (13276882118 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082F04AtanUp = N3.frac (6638441059) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13276882118 : Int) * 549755813888 = (6638441059 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G007082F04AtanRatio) = q11EdgeS001G007082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G007082F04AtanH0 : Rat := ((8947060982249144498518781777206974126487487938256886227633828509041520454109764139243531308051938176301345100603592025144093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G007082F04AtanH1 : Rat := ((2466849212712919610261764563377206328923000100066920032423717608868494484038179693430956869819164123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G007082F04AtanH2 : Rat := ((1224297504949526426101740153300768218657760217710369628447395131317441672813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G007082F04AtanH3 : Rat := ((144672255035916310020337843653825971444475411968719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G007082F04AtanH4 : Rat := ((13296597535372182492152735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G007082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082F04AtanP1 : Rat := ((176275598748714401689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G007082F04AtanP2 : Rat := ((31073086714217762338454625340517246052721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G007082F04AtanP3 : Rat := ((5477426965519458686298934336658083505956561570307000465445769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G007082F04AtanP4 : Rat := ((965536717949296413847735400356597555215684544757352014368827428579335455511503841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G007082F04AtanP5 : Rat := ((170200563070380805118433250176149191916557627903531386505934802653740207024162260294091793770940387449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G007082F04AtanP6 : Rat := ((30002206162599705256344355299522163833027158043962761056384381344823625946365391422511328696410010374778578805763880001361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G007082F04AtanH6_exact : hsum (-q11EdgeS001G007082F04AtanDown ^ 2) 6 0 = q11EdgeS001G007082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G007082F04AtanDown = N3.frac (13276882117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13276882117 : Int) * (13276882117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176275598748714401689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F04AtanDown ^ 2) = (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) := pow_two q11EdgeS001G007082F04AtanDown
  have hBridge8 : (q11EdgeS001G007082F04AtanDown ^ 2) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F04AtanDown ^ 2)) = N3.frac (-176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G007082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G007082F04AtanH5_exact : hsum (-q11EdgeS001G007082F04AtanDown ^ 2) 5 1 = q11EdgeS001G007082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G007082F04AtanDown = N3.frac (13276882117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13276882117 : Int) * (13276882117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176275598748714401689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F04AtanDown ^ 2) = (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) := pow_two q11EdgeS001G007082F04AtanDown
  have hBridge8 : (q11EdgeS001G007082F04AtanDown ^ 2) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F04AtanDown ^ 2)) = N3.frac (-176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-176275598748714401689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH6)) = q11EdgeS001G007082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F04AtanDown ^ 2) 5 0 q11EdgeS001G007082F04AtanH6 q11EdgeS001G007082F04AtanH5 q11EdgeS001G007082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cd0e3e39dc30abcb : q11EdgeS001G007082F04AtanH4 = N3.frac (13296597535372182492152735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F04AtanH4_exact : hsum (-q11EdgeS001G007082F04AtanDown ^ 2) 4 2 = q11EdgeS001G007082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G007082F04AtanDown = N3.frac (13276882117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13276882117 : Int) * (13276882117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176275598748714401689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F04AtanDown ^ 2) = (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) := pow_two q11EdgeS001G007082F04AtanDown
  have hBridge8 : (q11EdgeS001G007082F04AtanDown ^ 2) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F04AtanDown ^ 2)) = N3.frac (-176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F04AtanH4 = N3.frac (13296597535372182492152735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cd0e3e39dc30abcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-176275598748714401689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-176275598748714401689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH5) = N3.frac (-176275598748714401689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-176275598748714401689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296597535372182492152735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH5)) = N3.frac (13296597535372182492152735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296597535372182492152735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296597535372182492152735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH5)) = q11EdgeS001G007082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F04AtanDown ^ 2) 4 1 q11EdgeS001G007082F04AtanH5 q11EdgeS001G007082F04AtanH4 q11EdgeS001G007082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_074beb0483d9a090 : q11EdgeS001G007082F04AtanH3 = N3.frac (144672255035916310020337843653825971444475411968719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F04AtanH3_exact : hsum (-q11EdgeS001G007082F04AtanDown ^ 2) 3 3 = q11EdgeS001G007082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G007082F04AtanDown = N3.frac (13276882117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13276882117 : Int) * (13276882117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176275598748714401689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F04AtanDown ^ 2) = (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) := pow_two q11EdgeS001G007082F04AtanDown
  have hBridge8 : (q11EdgeS001G007082F04AtanDown ^ 2) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F04AtanDown ^ 2)) = N3.frac (-176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F04AtanH3 = N3.frac (144672255035916310020337843653825971444475411968719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_074beb0483d9a090
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F04AtanH4 = N3.frac (13296597535372182492152735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cd0e3e39dc30abcb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-176275598748714401689 : Int) * (13296597535372182492152735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2343865691868411689564969298006785923129969415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH4) = N3.frac (-2343865691868411689564969298006785923129969415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2343865691868411689564969298006785923129969415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144672255035916310020337843653825971444475411968719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH4)) = N3.frac (144672255035916310020337843653825971444475411968719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144672255035916310020337843653825971444475411968719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144672255035916310020337843653825971444475411968719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH4)) = q11EdgeS001G007082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F04AtanDown ^ 2) 3 2 q11EdgeS001G007082F04AtanH4 q11EdgeS001G007082F04AtanH3 q11EdgeS001G007082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e8fcf20b4fca253c : q11EdgeS001G007082F04AtanH2 = N3.frac (1224297504949526426101740153300768218657760217710369628447395131317441672813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F04AtanH2_exact : hsum (-q11EdgeS001G007082F04AtanDown ^ 2) 2 4 = q11EdgeS001G007082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G007082F04AtanDown = N3.frac (13276882117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13276882117 : Int) * (13276882117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176275598748714401689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F04AtanDown ^ 2) = (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) := pow_two q11EdgeS001G007082F04AtanDown
  have hBridge8 : (q11EdgeS001G007082F04AtanDown ^ 2) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F04AtanDown ^ 2)) = N3.frac (-176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F04AtanH2 = N3.frac (1224297504949526426101740153300768218657760217710369628447395131317441672813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8fcf20b4fca253c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F04AtanH3 = N3.frac (144672255035916310020337843653825971444475411968719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_074beb0483d9a090
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-176275598748714401689 : Int) * (144672255035916310020337843653825971444475411968719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-25502188378782859897002942814862562137224564886861906175593235668766391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH3) = N3.frac (-25502188378782859897002942814862562137224564886861906175593235668766391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-25502188378782859897002942814862562137224564886861906175593235668766391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224297504949526426101740153300768218657760217710369628447395131317441672813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH3)) = N3.frac (1224297504949526426101740153300768218657760217710369628447395131317441672813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224297504949526426101740153300768218657760217710369628447395131317441672813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224297504949526426101740153300768218657760217710369628447395131317441672813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH3)) = q11EdgeS001G007082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F04AtanDown ^ 2) 2 3 q11EdgeS001G007082F04AtanH3 q11EdgeS001G007082F04AtanH2 q11EdgeS001G007082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_74ef8cf1761ccd81 : q11EdgeS001G007082F04AtanH1 = N3.frac (2466849212712919610261764563377206328923000100066920032423717608868494484038179693430956869819164123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F04AtanH1_exact : hsum (-q11EdgeS001G007082F04AtanDown ^ 2) 1 5 = q11EdgeS001G007082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G007082F04AtanDown = N3.frac (13276882117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13276882117 : Int) * (13276882117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176275598748714401689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F04AtanDown ^ 2) = (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) := pow_two q11EdgeS001G007082F04AtanDown
  have hBridge8 : (q11EdgeS001G007082F04AtanDown ^ 2) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F04AtanDown ^ 2)) = N3.frac (-176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F04AtanH1 = N3.frac (2466849212712919610261764563377206328923000100066920032423717608868494484038179693430956869819164123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74ef8cf1761ccd81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F04AtanH2 = N3.frac (1224297504949526426101740153300768218657760217710369628447395131317441672813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8fcf20b4fca253c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-176275598748714401689 : Int) * (1224297504949526426101740153300768218657760217710369628447395131317441672813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-215813775731534904485507248626363443123623255013916865115448166169299238460141845564340592581157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH2) = N3.frac (-215813775731534904485507248626363443123623255013916865115448166169299238460141845564340592581157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-215813775731534904485507248626363443123623255013916865115448166169299238460141845564340592581157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466849212712919610261764563377206328923000100066920032423717608868494484038179693430956869819164123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH2)) = N3.frac (2466849212712919610261764563377206328923000100066920032423717608868494484038179693430956869819164123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466849212712919610261764563377206328923000100066920032423717608868494484038179693430956869819164123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466849212712919610261764563377206328923000100066920032423717608868494484038179693430956869819164123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH2)) = q11EdgeS001G007082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F04AtanDown ^ 2) 1 4 q11EdgeS001G007082F04AtanH2 q11EdgeS001G007082F04AtanH1 q11EdgeS001G007082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c5f91f798a9a2c4 : q11EdgeS001G007082F04AtanH0 = N3.frac (8947060982249144498518781777206974126487487938256886227633828509041520454109764139243531308051938176301345100603592025144093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F04AtanH0_exact : hsum (-q11EdgeS001G007082F04AtanDown ^ 2) 0 6 = q11EdgeS001G007082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G007082F04AtanDown = N3.frac (13276882117) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13276882117 : Int) * (13276882117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176275598748714401689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F04AtanDown ^ 2) = (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) := pow_two q11EdgeS001G007082F04AtanDown
  have hBridge8 : (q11EdgeS001G007082F04AtanDown ^ 2) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F04AtanDown ^ 2)) = N3.frac (-176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F04AtanH0 = N3.frac (8947060982249144498518781777206974126487487938256886227633828509041520454109764139243531308051938176301345100603592025144093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c5f91f798a9a2c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F04AtanH1 = N3.frac (2466849212712919610261764563377206328923000100066920032423717608868494484038179693430956869819164123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74ef8cf1761ccd81
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-176275598748714401689 : Int) * (2466849212712919610261764563377206328923000100066920032423717608868494484038179693430956869819164123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-434845321993764638978153783462018064942633896373244324406161371823556178590600148189841063739409624059390281978039403747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH1) = N3.frac (-434845321993764638978153783462018064942633896373244324406161371823556178590600148189841063739409624059390281978039403747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-434845321993764638978153783462018064942633896373244324406161371823556178590600148189841063739409624059390281978039403747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947060982249144498518781777206974126487487938256886227633828509041520454109764139243531308051938176301345100603592025144093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH1)) = N3.frac (8947060982249144498518781777206974126487487938256886227633828509041520454109764139243531308051938176301345100603592025144093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947060982249144498518781777206974126487487938256886227633828509041520454109764139243531308051938176301345100603592025144093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947060982249144498518781777206974126487487938256886227633828509041520454109764139243531308051938176301345100603592025144093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082F04AtanDown ^ 2)) * q11EdgeS001G007082F04AtanH1)) = q11EdgeS001G007082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F04AtanDown ^ 2) 0 5 q11EdgeS001G007082F04AtanH1 q11EdgeS001G007082F04AtanH0 q11EdgeS001G007082F04AtanH1_exact hBridge33
theorem q11EdgeS001G007082F04AtanP0_exact : (q11EdgeS001G007082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G007082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G007082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a2275b4c375a643 : q11EdgeS001G007082F04AtanP1 = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F04AtanP1_exact : (q11EdgeS001G007082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G007082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G007082F04AtanP1 = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a2275b4c375a643
  have hBridge2 : q11EdgeS001G007082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082F04AtanDown = N3.frac (13276882117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13276882117 : Int) * (13276882117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176275598748714401689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F04AtanDown ^ 2) = (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) := pow_two q11EdgeS001G007082F04AtanDown
  have hBridge10 : (q11EdgeS001G007082F04AtanDown ^ 2) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (176275598748714401689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176275598748714401689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F04AtanP0 * (q11EdgeS001G007082F04AtanDown ^ 2)) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176275598748714401689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (176275598748714401689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F04AtanP0 * (q11EdgeS001G007082F04AtanDown ^ 2)) = q11EdgeS001G007082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F04AtanDown ^ 2) 0 q11EdgeS001G007082F04AtanP0 q11EdgeS001G007082F04AtanP1 q11EdgeS001G007082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0b24fc512a0ec76c : q11EdgeS001G007082F04AtanP2 = N3.frac (31073086714217762338454625340517246052721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F04AtanP2_exact : (q11EdgeS001G007082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G007082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G007082F04AtanP2 = N3.frac (31073086714217762338454625340517246052721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b24fc512a0ec76c
  have hBridge2 : q11EdgeS001G007082F04AtanP1 = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a2275b4c375a643
  have hBridge3 : q11EdgeS001G007082F04AtanDown = N3.frac (13276882117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13276882117 : Int) * (13276882117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176275598748714401689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F04AtanDown ^ 2) = (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) := pow_two q11EdgeS001G007082F04AtanDown
  have hBridge10 : (q11EdgeS001G007082F04AtanDown ^ 2) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176275598748714401689 : Int) * (176275598748714401689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (31073086714217762338454625340517246052721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F04AtanP1 * (q11EdgeS001G007082F04AtanDown ^ 2)) = N3.frac (31073086714217762338454625340517246052721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31073086714217762338454625340517246052721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (31073086714217762338454625340517246052721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F04AtanP1 * (q11EdgeS001G007082F04AtanDown ^ 2)) = q11EdgeS001G007082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F04AtanDown ^ 2) 1 q11EdgeS001G007082F04AtanP1 q11EdgeS001G007082F04AtanP2 q11EdgeS001G007082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_555917effb57fa76 : q11EdgeS001G007082F04AtanP3 = N3.frac (5477426965519458686298934336658083505956561570307000465445769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F04AtanP3_exact : (q11EdgeS001G007082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G007082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G007082F04AtanP3 = N3.frac (5477426965519458686298934336658083505956561570307000465445769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_555917effb57fa76
  have hBridge2 : q11EdgeS001G007082F04AtanP2 = N3.frac (31073086714217762338454625340517246052721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b24fc512a0ec76c
  have hBridge3 : q11EdgeS001G007082F04AtanDown = N3.frac (13276882117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13276882117 : Int) * (13276882117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176275598748714401689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F04AtanDown ^ 2) = (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) := pow_two q11EdgeS001G007082F04AtanDown
  have hBridge10 : (q11EdgeS001G007082F04AtanDown ^ 2) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31073086714217762338454625340517246052721 : Int) * (176275598748714401689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5477426965519458686298934336658083505956561570307000465445769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F04AtanP2 * (q11EdgeS001G007082F04AtanDown ^ 2)) = N3.frac (5477426965519458686298934336658083505956561570307000465445769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5477426965519458686298934336658083505956561570307000465445769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5477426965519458686298934336658083505956561570307000465445769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F04AtanP2 * (q11EdgeS001G007082F04AtanDown ^ 2)) = q11EdgeS001G007082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F04AtanDown ^ 2) 2 q11EdgeS001G007082F04AtanP2 q11EdgeS001G007082F04AtanP3 q11EdgeS001G007082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9d837089b9082084 : q11EdgeS001G007082F04AtanP4 = N3.frac (965536717949296413847735400356597555215684544757352014368827428579335455511503841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F04AtanP4_exact : (q11EdgeS001G007082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G007082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G007082F04AtanP4 = N3.frac (965536717949296413847735400356597555215684544757352014368827428579335455511503841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d837089b9082084
  have hBridge2 : q11EdgeS001G007082F04AtanP3 = N3.frac (5477426965519458686298934336658083505956561570307000465445769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_555917effb57fa76
  have hBridge3 : q11EdgeS001G007082F04AtanDown = N3.frac (13276882117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13276882117 : Int) * (13276882117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176275598748714401689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F04AtanDown ^ 2) = (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) := pow_two q11EdgeS001G007082F04AtanDown
  have hBridge10 : (q11EdgeS001G007082F04AtanDown ^ 2) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5477426965519458686298934336658083505956561570307000465445769 : Int) * (176275598748714401689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (965536717949296413847735400356597555215684544757352014368827428579335455511503841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F04AtanP3 * (q11EdgeS001G007082F04AtanDown ^ 2)) = N3.frac (965536717949296413847735400356597555215684544757352014368827428579335455511503841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (965536717949296413847735400356597555215684544757352014368827428579335455511503841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (965536717949296413847735400356597555215684544757352014368827428579335455511503841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F04AtanP3 * (q11EdgeS001G007082F04AtanDown ^ 2)) = q11EdgeS001G007082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F04AtanDown ^ 2) 3 q11EdgeS001G007082F04AtanP3 q11EdgeS001G007082F04AtanP4 q11EdgeS001G007082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3d281f33837b8658 : q11EdgeS001G007082F04AtanP5 = N3.frac (170200563070380805118433250176149191916557627903531386505934802653740207024162260294091793770940387449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F04AtanP5_exact : (q11EdgeS001G007082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G007082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G007082F04AtanP5 = N3.frac (170200563070380805118433250176149191916557627903531386505934802653740207024162260294091793770940387449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d281f33837b8658
  have hBridge2 : q11EdgeS001G007082F04AtanP4 = N3.frac (965536717949296413847735400356597555215684544757352014368827428579335455511503841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d837089b9082084
  have hBridge3 : q11EdgeS001G007082F04AtanDown = N3.frac (13276882117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13276882117 : Int) * (13276882117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176275598748714401689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F04AtanDown ^ 2) = (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) := pow_two q11EdgeS001G007082F04AtanDown
  have hBridge10 : (q11EdgeS001G007082F04AtanDown ^ 2) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (965536717949296413847735400356597555215684544757352014368827428579335455511503841 : Int) * (176275598748714401689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (170200563070380805118433250176149191916557627903531386505934802653740207024162260294091793770940387449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F04AtanP4 * (q11EdgeS001G007082F04AtanDown ^ 2)) = N3.frac (170200563070380805118433250176149191916557627903531386505934802653740207024162260294091793770940387449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (170200563070380805118433250176149191916557627903531386505934802653740207024162260294091793770940387449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (170200563070380805118433250176149191916557627903531386505934802653740207024162260294091793770940387449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F04AtanP4 * (q11EdgeS001G007082F04AtanDown ^ 2)) = q11EdgeS001G007082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F04AtanDown ^ 2) 4 q11EdgeS001G007082F04AtanP4 q11EdgeS001G007082F04AtanP5 q11EdgeS001G007082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2f502399cf0ba2a4 : q11EdgeS001G007082F04AtanP6 = N3.frac (30002206162599705256344355299522163833027158043962761056384381344823625946365391422511328696410010374778578805763880001361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F04AtanP6_exact : (q11EdgeS001G007082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G007082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G007082F04AtanP6 = N3.frac (30002206162599705256344355299522163833027158043962761056384381344823625946365391422511328696410010374778578805763880001361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2f502399cf0ba2a4
  have hBridge2 : q11EdgeS001G007082F04AtanP5 = N3.frac (170200563070380805118433250176149191916557627903531386505934802653740207024162260294091793770940387449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d281f33837b8658
  have hBridge3 : q11EdgeS001G007082F04AtanDown = N3.frac (13276882117) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13276882117 : Int) * (13276882117 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (176275598748714401689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F04AtanDown ^ 2) = (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanDown) := pow_two q11EdgeS001G007082F04AtanDown
  have hBridge10 : (q11EdgeS001G007082F04AtanDown ^ 2) = N3.frac (176275598748714401689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (170200563070380805118433250176149191916557627903531386505934802653740207024162260294091793770940387449 : Int) * (176275598748714401689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (30002206162599705256344355299522163833027158043962761056384381344823625946365391422511328696410010374778578805763880001361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F04AtanP5 * (q11EdgeS001G007082F04AtanDown ^ 2)) = N3.frac (30002206162599705256344355299522163833027158043962761056384381344823625946365391422511328696410010374778578805763880001361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30002206162599705256344355299522163833027158043962761056384381344823625946365391422511328696410010374778578805763880001361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (30002206162599705256344355299522163833027158043962761056384381344823625946365391422511328696410010374778578805763880001361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F04AtanP5 * (q11EdgeS001G007082F04AtanDown ^ 2)) = q11EdgeS001G007082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F04AtanDown ^ 2) 5 q11EdgeS001G007082F04AtanP5 q11EdgeS001G007082F04AtanP6 q11EdgeS001G007082F04AtanP5_exact hBridge19
def q11EdgeS001G007082F04AtanSeries : QI := ⟨((1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523 : Rat) / (45045 * 2 ^ 520)), ((1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G007082F04AtanShifted : QI := ⟨((1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523 : Rat) / (45045 * 2 ^ 520)), ((1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G007082F04AtanPositive : QI := ⟨((4596666431441923954830923248705738297487840337232270894494423035890343317667658062875451594742817389606743831904226206533733898895858384093255050471811025898211201323138186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4596666431444606052537184857917294175481639044157927245029771311885113512056417708806841409417487646528616958188417934480214025006744221724049310475655288992191484922246562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G007082F04AtanValue : QI := ⟨((836832319 : Rat) / 536870912), ((856916294657 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_16217ed4eeeb97cd : q11EdgeS001G007082F04AtanSeries.lo = N3.frac (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c55c672b8021b1b6 : q11EdgeS001G007082F04AtanSeries.hi = N3.frac (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F04AtanSeries_exact : atser q11EdgeS001G007082F04AtanRatio = q11EdgeS001G007082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G007082F04AtanRatio q11EdgeS001G007082F04AtanDown q11EdgeS001G007082F04AtanUp q11EdgeS001G007082F04AtanH0 q11EdgeS001G007082F04AtanP6 q11EdgeS001G007082F04AtanSeries
    q11EdgeS001G007082F04AtanDown_exact q11EdgeS001G007082F04AtanUp_exact q11EdgeS001G007082F04AtanH0_exact q11EdgeS001G007082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F04AtanDown = N3.frac (13276882117) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082F04AtanUp = N3.frac (6638441059) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G007082F04AtanH0 = N3.frac (8947060982249144498518781777206974126487487938256886227633828509041520454109764139243531308051938176301345100603592025144093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c5f91f798a9a2c4
  have hBridge7 : q11EdgeS001G007082F04AtanP6 = N3.frac (30002206162599705256344355299522163833027158043962761056384381344823625946365391422511328696410010374778578805763880001361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2f502399cf0ba2a4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (13276882117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13276882117 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G007082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13276882117 : Int) * (8947060982249144498518781777206974126487487938256886227633828509041520454109764139243531308051938176301345100603592025144093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (118789073954932121030932946766424752987643424631696052907775168955938135727659646655410338731804396080124921969249396864599422699884881 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanH0) = N3.frac (118789073954932121030932946766424752987643424631696052907775168955938135727659646655410338731804396080124921969249396864599422699884881) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13276882117 : Int) * (30002206162599705256344355299522163833027158043962761056384381344823625946365391422511328696410010374778578805763880001361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (398335754470767220947429271670119995639862448609221882083453821355197209846395866525245851199274988844682180780921674914603796561237 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanP6) = N3.frac (398335754470767220947429271670119995639862448609221882083453821355197209846395866525245851199274988844682180780921674914603796561237) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (398335754470767220947429271670119995639862448609221882083453821355197209846395866525245851199274988844682180780921674914603796561237 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (398335754470767220947429271670119995639862448609221882083453821355197209846395866525245851199274988844682180780921674914603796561237 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanP6) / (13 : Rat)) = N3.frac (398335754470767220947429271670119995639862448609221882083453821355197209846395866525245851199274988844682180780921674914603796561237) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((118789073954932121030932946766424752987643424631696052907775168955938135727659646655410338731804396080124921969249396864599422699884881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (398335754470767220947429271670119995639862448609221882083453821355197209846395866525245851199274988844682180780921674914603796561237 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanH0) - ((q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanP6) / (13 : Rat))) = N3.frac (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((118789073954932121030932946766424752987643424631696052907775168955938135727659646655410338731804396080124921969249396864599422699884881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (398335754470767220947429271670119995639862448609221882083453821355197209846395866525245851199274988844682180780921674914603796561237 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1866893321698978481944862827519884425185852774089108347031842320152579592083341283997602989343027250098390384994058722014813498539534914723068517074373681111933 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanH0) + ((q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanP6) / (13 : Rat))) = N3.frac (1866893321698978481944862827519884425185852774089108347031842320152579592083341283997602989343027250098390384994058722014813498539534914723068517074373681111933) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6638441059 : Int) * 1099511627776 - (13276882117 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G007082F04AtanUp - q11EdgeS001G007082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1866893321698978481944862827519884425185852774089108347031842320152579592083341283997602989343027250098390384994058722014813498539534914723068517074373681111933 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanH0) + ((q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G007082F04AtanUp - q11EdgeS001G007082F04AtanDown)) = N3.frac (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G007082F04AtanSeries.lo = N3.frac (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16217ed4eeeb97cd
  have hBridge52 : q11EdgeS001G007082F04AtanSeries.hi = N3.frac (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c55c672b8021b1b6
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanH0) - ((q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanP6) / (13 : Rat))) = q11EdgeS001G007082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanH0) + ((q11EdgeS001G007082F04AtanDown * q11EdgeS001G007082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G007082F04AtanUp - q11EdgeS001G007082F04AtanDown)) = q11EdgeS001G007082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_72b96380bfa1ff8e : q11EdgeS001G007082F04AtanShifted.lo = N3.frac (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df8a028ccba4e87e : q11EdgeS001G007082F04AtanShifted.hi = N3.frac (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F04AtanShifted_exact : atanS q11EdgeS001G007082F04AtanReduced = q11EdgeS001G007082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G007082F04AtanReduced q11EdgeS001G007082F04AtanRatio q11EdgeS001G007082F04AtanIndex q11EdgeS001G007082F04AtanSeries q11EdgeS001G007082F04AtanShifted
    q11EdgeS001G007082F04AtanIndex_exact q11EdgeS001G007082F04AtanRatio_exact q11EdgeS001G007082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F04AtanSeries.lo = N3.frac (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16217ed4eeeb97cd
  have hBridge5 : q11EdgeS001G007082F04AtanSeries.hi = N3.frac (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c55c672b8021b1b6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G007082F04AtanSeries.lo) = N3.frac (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G007082F04AtanSeries.hi) = N3.frac (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G007082F04AtanShifted.lo = N3.frac (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72b96380bfa1ff8e
  have hBridge17 : q11EdgeS001G007082F04AtanShifted.hi = N3.frac (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df8a028ccba4e87e
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G007082F04AtanSeries.lo) = q11EdgeS001G007082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G007082F04AtanSeries.hi) = q11EdgeS001G007082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G007082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ef6c319529895542 : q11EdgeS001G007082F04AtanPositive.lo = N3.frac (4596666431441923954830923248705738297487840337232270894494423035890343317667658062875451594742817389606743831904226206533733898895858384093255050471811025898211201323138186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d7376ae28cb1fc6 : q11EdgeS001G007082F04AtanPositive.hi = N3.frac (4596666431444606052537184857917294175481639044157927245029771311885113512056417708806841409417487646528616958188417934480214025006744221724049310475655288992191484922246562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F04AtanPositive_exact : atanP q11EdgeS001G007082F04AtanMagnitude = q11EdgeS001G007082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G007082F04AtanMagnitude q11EdgeS001G007082F04AtanReduced q11EdgeS001G007082F04AtanShifted q11EdgeS001G007082F04AtanPositive
    q11EdgeS001G007082F04AtanReduced_exact q11EdgeS001G007082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F04AtanMagnitude = N3.frac (34560892875961914746509) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (1 : Int) * 417331557950000000000 < (34560892875961914746509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34143561318011914746508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G007082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G007082F04AtanShifted.lo = N3.frac (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72b96380bfa1ff8e
  have hBridge24 : q11EdgeS001G007082F04AtanShifted.hi = N3.frac (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df8a028ccba4e87e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1866893321839597645393846697582468472401885950331553950368185945643030317329666153972739331701346438510885380834953126127177259867860368787542057885995522089853 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4596666431441923954830923248705738297487840337232270894494423035890343317667658062875451594742817389606743831904226206533733898895858384093255050471811025898211201323138186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082F04AtanShifted.hi) = N3.frac (4596666431441923954830923248705738297487840337232270894494423035890343317667658062875451594742817389606743831904226206533733898895858384093255050471811025898211201323138186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1866893321698978481944860067053105942769011608404255673100272535905810730175698445662620997826363014575035365040309911039140804892022102935861358870063511739523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4596666431444606052537184857917294175481639044157927245029771311885113512056417708806841409417487646528616958188417934480214025006744221724049310475655288992191484922246562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082F04AtanShifted.lo) = N3.frac (4596666431444606052537184857917294175481639044157927245029771311885113512056417708806841409417487646528616958188417934480214025006744221724049310475655288992191484922246562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G007082F04AtanPositive.lo = N3.frac (4596666431441923954830923248705738297487840337232270894494423035890343317667658062875451594742817389606743831904226206533733898895858384093255050471811025898211201323138186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef6c319529895542
  have hBridge46 : q11EdgeS001G007082F04AtanPositive.hi = N3.frac (4596666431444606052537184857917294175481639044157927245029771311885113512056417708806841409417487646528616958188417934480214025006744221724049310475655288992191484922246562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d7376ae28cb1fc6
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4596666431441923954830923248705738297487840337232270894494423035890343317667658062875451594742817389606743831904226206533733898895858384093255050471811025898211201323138186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4596666431441923954830923248705738297487840337232270894494423035890343317667658062875451594742817389606743831904226206533733898895858384093255050471811025898211201323138186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082F04AtanShifted.hi) = q11EdgeS001G007082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4596666431444606052537184857917294175481639044157927245029771311885113512056417708806841409417487646528616958188417934480214025006744221724049310475655288992191484922246562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4596666431444606052537184857917294175481639044157927245029771311885113512056417708806841409417487646528616958188417934480214025006744221724049310475655288992191484922246562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082F04AtanShifted.lo) = q11EdgeS001G007082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G007082F04AtanValue_exact : atanI q11EdgeS001G007082F04AtanArgument = q11EdgeS001G007082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G007082F04AtanArgument q11EdgeS001G007082F04AtanMagnitude q11EdgeS001G007082F04AtanPositive q11EdgeS001G007082F04AtanValue
    q11EdgeS001G007082F04AtanMagnitude_exact q11EdgeS001G007082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F04AtanArgument = N3.frac (34560892875961914746509) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (0 : Int) * 417331557950000000000 ≤ (34560892875961914746509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34560892875961914746509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G007082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082F04AtanPositive.lo = N3.frac (4596666431441923954830923248705738297487840337232270894494423035890343317667658062875451594742817389606743831904226206533733898895858384093255050471811025898211201323138186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef6c319529895542
  have hBridge10 : q11EdgeS001G007082F04AtanPositive.hi = N3.frac (4596666431444606052537184857917294175481639044157927245029771311885113512056417708806841409417487646528616958188417934480214025006744221724049310475655288992191484922246562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d7376ae28cb1fc6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1713832589312 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4596666431441923954830923248705738297487840337232270894494423035890343317667658062875451594742817389606743831904226206533733898895858384093255050471811025898211201323138186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2578830031239914546576670231243887528062171257439447107090845519670796357591837217475293871526613064647628385550175150043341964520920602442121234268195272640112748749737951232 rfl
  have hInt13 : (4596666431441923954830923248705738297487840337232270894494423035890343317667658062875451594742817389606743831904226206533733898895858384093255050471811025898211201323138186807 : Int) * 1099511627776 < ((1713832589312 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 370167567413719664118212366628096548169801561840749961754651673847010579589134089019044154649793990529605428180343717928861861901267548159622436237073565759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G007082F04AtanPositive.lo) = N3.frac (1713832589312) 1099511627776 := root129_rdn_cert (1713832589312 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1713832589314 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4596666431444606052537184857917294175481639044157927245029771311885113512056417708806841409417487646528616958188417934480214025006744221724049310475655288992191484922246562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2578830047452258187776786995914376937342577032471682004330430421586049076054696657914621909571058349152051742728169551884985744838564572424555295824390121145878453218101428223 rfl
  have hInt17 : (4596666431444606052537184857917294175481639044157927245029771311885113512056417708806841409417487646528616958188417934480214025006744221724049310475655288992191484922246562249 : Int) * 1099511627776 ≤ (1713832589314 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 370167551201376022918095601957607138889395786808515064515066771931757861126274648579716116605348706025182071002349316087218081583623578177188374680878717254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G007082F04AtanPositive.hi) = N3.frac (1713832589314) 1099511627776 := root129_rup_cert (1713832589314 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G007082F04AtanValue.lo = N3.frac (836832319) (536870912) := rfl
  have hBridge20 : q11EdgeS001G007082F04AtanValue.hi = N3.frac (856916294657) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713832589312 : Int) * 536870912 = (836832319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G007082F04AtanPositive.lo) = q11EdgeS001G007082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713832589314 : Int) * 549755813888 = (856916294657 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G007082F04AtanPositive.hi) = q11EdgeS001G007082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G007082F04 : EV := ⟨⟨((3608454259431 : Rat) / 549755813888), ((7216908519091 : Rat) / 1099511627776)⟩, ⟨((2124289647811 : Rat) / 1099511627776), ((531072411961 : Rat) / 274877906944)⟩, ⟨((836832319 : Rat) / 536870912), ((856916294657 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G007082F04AtU_exact : edge q11EdgeS001G007082F04U q11EdgeS001G007082Y = q11EdgeS001G007082F04 := by
  refine q11Edge082_exact q11EdgeS001G007082F04U q11EdgeS001G007082Y q11EdgeS001G007082F04LogArgument q11EdgeS001G007082F04AtanArgument q11EdgeS001G007082F04LogValue q11EdgeS001G007082F04AtanValue q11EdgeS001G007082F04
    q11EdgeS001G007082F04LogArgument_exact q11EdgeS001G007082F04AtanArgument_exact q11EdgeS001G007082F04LogValue_exact q11EdgeS001G007082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F04U = N3.frac (34560892875961914746509) (5006642345846226205000) := rfl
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
  have hInt18 : (0 : Int) * 5006642345846226205000 ≤ (34560892875961914746509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34560892875961914746509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G007082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001328469169245241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001328469169245240 rfl
  have hInt22 : (0 : Int) * 1001328469169245241 ≤ (83466311590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83466311590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G007082F04LogValue.lo = N3.frac (2124289647811) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G007082F04LogValue.hi = N3.frac (531072411961) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124289647811 : Int) * (1099511627776 : Int) = (2124289647811 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F04LogValue.lo) = N3.frac (2124289647811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (531072411961 : Int) * (274877906944 : Int) = (531072411961 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F04LogValue.hi) = N3.frac (531072411961) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G007082F04AtanValue.lo = N3.frac (836832319) (536870912) := rfl
  have hBridge37 : q11EdgeS001G007082F04AtanValue.hi = N3.frac (856916294657) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124289647811 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024778020035 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F04LogValue.lo) - (1 : Rat)) = N3.frac (1024778020035) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1100972295074727065369251414016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34560892875961914746509 : Int) * (1024778020035 : Int) * (1100972295074727065369251414016000 : Int) = (7083448674413997567998992389661563 : Int) * 5006642345846226205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F04LogValue.lo) - (1 : Rat))) = N3.frac (7083448674413997567998992389661563) (1100972295074727065369251414016000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4199876003550441991307264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83466311590000000 : Int) * (836832319 : Int) * (4199876003550441991307264 : Int) = (545682086611220915703125 : Int) * 1001328469169245241 * 536870912 := rfl
  have hBridge52 : (q11EdgeS001G007082Y * q11EdgeS001G007082F04AtanValue.lo) = N3.frac (545682086611220915703125) (4199876003550441991307264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1100972295074727065369251414016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4199876003550441991307264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1100972295074727065369251414016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7083448674413997567998992389661563 : Int) * 4199876003550441991307264 + (545682086611220915703125 : Int) * 1100972295074727065369251414016000) * (1100972295074727065369251414016000 : Int) = (7226495959326609463725072389661563 : Int) * 1100972295074727065369251414016000 * 4199876003550441991307264 := rfl
  have hBridge57 : ((q11EdgeS001G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F04AtanValue.lo)) = N3.frac (7226495959326609463725072389661563) (1100972295074727065369251414016000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((531072411961 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (256194505017 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F04LogValue.hi) - (1 : Rat)) = N3.frac (256194505017) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1376215368843408831711564267520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34560892875961914746509 : Int) * (256194505017 : Int) * (1376215368843408831711564267520000 : Int) = (8854310843302624326225426283735653 : Int) * 5006642345846226205000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F04LogValue.hi) - (1 : Rat))) = N3.frac (8854310843302624326225426283735653) (1376215368843408831711564267520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (83466311590000000 : Int) * (856916294657 : Int) * (4300673027635652599098638336 : Int) = (558778456690542298239296875 : Int) * 1001328469169245241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G007082Y * q11EdgeS001G007082F04AtanValue.hi) = N3.frac (558778456690542298239296875) (4300673027635652599098638336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1376215368843408831711564267520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376215368843408831711564267520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((8854310843302624326225426283735653 : Int) * 4300673027635652599098638336 + (558778456690542298239296875 : Int) * 1376215368843408831711564267520000) * (1376215368843408831711564267520000 : Int) = (9033119949443597861662001283735653 : Int) * 1376215368843408831711564267520000 * 4300673027635652599098638336 := rfl
  have hBridge77 : ((q11EdgeS001G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F04AtanValue.hi)) = N3.frac (9033119949443597861662001283735653) (1376215368843408831711564267520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1100972295074727065369251414016000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7216908518862 : Int) * 1100972295074727065369251414016000 ≤ (7226495959326609463725072389661563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41737348492692256309580700581888 rfl
  have hInt80 : (7226495959326609463725072389661563 : Int) * 1099511627776 < ((7216908518862 : Int)+1) * 1100972295074727065369251414016000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1059234946582034809059670713434111 rfl
  have hBridge81 : (rdn ((q11EdgeS001G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F04AtanValue.lo))) = N3.frac (7216908518862) 1099511627776 := root129_rdn_cert (7216908518862 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376215368843408831711564267520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7216908519091 : Int)-1) * 1376215368843408831711564267520000 < (9033119949443597861662001283735653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5352603007588270865677159497727 rfl
  have hInt84 : (9033119949443597861662001283735653 : Int) * 1099511627776 ≤ (7216908519091 : Int) * 1376215368843408831711564267520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1370862765835820560845887108022272 rfl
  have hBridge85 : (rup ((q11EdgeS001G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F04AtanValue.hi))) = N3.frac (7216908519091) 1099511627776 := root129_rup_cert (7216908519091 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G007082F04.g.lo = N3.frac (3608454259431) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7216908518862 : Int) * 549755813888 = (3608454259431 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F04AtanValue.lo))) = q11EdgeS001G007082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G007082F04.g.hi = N3.frac (7216908519091) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7216908519091 : Int) * 1099511627776 = (7216908519091 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F04AtanValue.hi))) = q11EdgeS001G007082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G007082F04.l.lo = N3.frac (2124289647811) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124289647811 : Int) * 1099511627776 = (2124289647811 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F04LogValue.lo) = q11EdgeS001G007082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G007082F04.l.hi = N3.frac (531072411961) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (531072411961 : Int) * 274877906944 = (531072411961 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F04LogValue.hi) = q11EdgeS001G007082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G007082F04.a.lo = N3.frac (836832319) (536870912) := rfl
  have hInt107 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (836832319 : Int) * 536870912 = (836832319 : Int) * 536870912 := rfl
  have hBridge110 : q11EdgeS001G007082F04AtanValue.lo = q11EdgeS001G007082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G007082F04.a.hi = N3.frac (856916294657) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856916294657 : Int) * 549755813888 = (856916294657 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G007082F04AtanValue.hi = q11EdgeS001G007082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G007082F04_exact : edge (q11EdgeS001G007082X + frequencyEdge 4) q11EdgeS001G007082Y = q11EdgeS001G007082F04 := by
  rw [q11EdgeS001G007082F04U_exact]
  exact q11EdgeS001G007082F04AtU_exact

end Li2Lean.P0.Q11Data
end
