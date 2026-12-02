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
def q11EdgeS001G007082F00U : Rat := ((14534323492577009926509 : Rat) / 5006642345846226205000)
def q11EdgeS001G007082F00LogArgument : Rat := ((211420725016136946132489344954145921580927081 : Rat) / 25066467579220602928519400240028702025000000)
def q11EdgeS001G007082F00AtanArgument : Rat := ((14534323492577009926509 : Rat) / 417331557950000000000)
theorem q11EdgeS001G007082F00U_exact : q11EdgeS001G007082X + frequencyEdge 0 = q11EdgeS001G007082F00U := by
  have hBridge1 : q11EdgeS001G007082X = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031002319653896824009 : Int) * 2 + (1 : Int) * 5006642345846226205000) * (5006642345846226205000 : Int) = (14534323492577009926509 : Int) * 5006642345846226205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G007082X + frequencyEdge 0) = N3.frac (14534323492577009926509) (5006642345846226205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G007082F00U = N3.frac (14534323492577009926509) (5006642345846226205000) := rfl
  have hInt9 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14534323492577009926509 : Int) * 5006642345846226205000 = (14534323492577009926509 : Int) * 5006642345846226205000 := rfl
  have hBridge12 : (q11EdgeS001G007082X + frequencyEdge 0) = q11EdgeS001G007082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G007082F00LogArgument_exact : q11EdgeS001G007082F00U ^ 2 + q11EdgeS001G007082Y ^ 2 = q11EdgeS001G007082F00LogArgument := by
  have hBridge1 : q11EdgeS001G007082F00U = N3.frac (14534323492577009926509) (5006642345846226205000) := rfl
  have hInt2 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14534323492577009926509 : Int) * (14534323492577009926509 : Int) * (25066467579220602928519400240028702025000000 : Int) = (211246559386875971924286844954145921580927081 : Int) * 5006642345846226205000 * 5006642345846226205000 := rfl
  have hBridge6 : (q11EdgeS001G007082F00U * q11EdgeS001G007082F00U) = N3.frac (211246559386875971924286844954145921580927081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F00U ^ 2) = (q11EdgeS001G007082F00U * q11EdgeS001G007082F00U) := pow_two q11EdgeS001G007082F00U
  have hBridge8 : (q11EdgeS001G007082F00U ^ 2) = N3.frac (211246559386875971924286844954145921580927081) (25066467579220602928519400240028702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211246559386875971924286844954145921580927081 : Int) * 1002658703168824117140776009601148081 + (6966625170438968328100000000000000 : Int) * 25066467579220602928519400240028702025000000) * (25066467579220602928519400240028702025000000 : Int) = (211420725016136946132489344954145921580927081 : Int) * 25066467579220602928519400240028702025000000 * 1002658703168824117140776009601148081 := rfl
  have hBridge21 : ((q11EdgeS001G007082F00U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = N3.frac (211420725016136946132489344954145921580927081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G007082F00LogArgument = N3.frac (211420725016136946132489344954145921580927081) (25066467579220602928519400240028702025000000) := rfl
  have hInt23 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211420725016136946132489344954145921580927081 : Int) * 25066467579220602928519400240028702025000000 = (211420725016136946132489344954145921580927081 : Int) * 25066467579220602928519400240028702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G007082F00U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = q11EdgeS001G007082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G007082F00AtanArgument_exact : q11EdgeS001G007082F00U / q11EdgeS001G007082Y = q11EdgeS001G007082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G007082F00U = N3.frac (14534323492577009926509) (5006642345846226205000) := rfl
  have hBridge2 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83466311590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14534323492577009926509 : Int) * 1001328469169245241 * (417331557950000000000 : Int) = (14534323492577009926509 : Int) * 5006642345846226205000 * (83466311590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G007082F00U / q11EdgeS001G007082Y) = N3.frac (14534323492577009926509) (417331557950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G007082F00AtanArgument = N3.frac (14534323492577009926509) (417331557950000000000) := rfl
  have hInt10 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14534323492577009926509 : Int) * 417331557950000000000 = (14534323492577009926509 : Int) * 417331557950000000000 := rfl
  have hBridge13 : (q11EdgeS001G007082F00U / q11EdgeS001G007082Y) = q11EdgeS001G007082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G007082F00LogK : Int := 3
def q11EdgeS001G007082F00LogDown : Rat := ((72450982315 : Rat) / 68719476736)
def q11EdgeS001G007082F00LogUp : Rat := ((1159215717041 : Rat) / 1099511627776)
def q11EdgeS001G007082F00LogY : Rat := ((3731505579 : Rat) / 141170459051)
theorem q11EdgeS001G007082F00LogK_exact : logRed q11EdgeS001G007082F00LogArgument = q11EdgeS001G007082F00LogK := by
  have hBridge1 : q11EdgeS001G007082F00LogArgument = N3.frac (211420725016136946132489344954145921580927081) (25066467579220602928519400240028702025000000) := rfl
  have hInt2 : (25066467579220602928519400240028702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6073205385514148435097650415030213228352679 : Int) * 211420725016136946132489344954145921580927081 + (51223870364634460497670357255569407585315490 : Int) * 25066467579220602928519400240028702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G007082F00LogArgument.num = (211420725016136946132489344954145921580927081 : Int) ∧ q11EdgeS001G007082F00LogArgument.den = (25066467579220602928519400240028702025000000 : Nat) := N3.canonical hInt2 (-6073205385514148435097650415030213228352679) (51223870364634460497670357255569407585315490) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211420725016136946132489344954145921580927081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211420725016136946132489344954145921580927081 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211420725016136946132489344954145921580927081 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25066467579220602928519400240028702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25066467579220602928519400240028702025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25066467579220602928519400240028702025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200531740633764823428155201920229616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211420725016136946132489344954145921580927081 : Int) * 1 * (200531740633764823428155201920229616200000000 : Int) = (211420725016136946132489344954145921580927081 : Int) * 25066467579220602928519400240028702025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G007082F00LogArgument / pow2z (3 : Int)) = N3.frac (211420725016136946132489344954145921580927081) (200531740633764823428155201920229616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200531740633764823428155201920229616200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200531740633764823428155201920229616199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211420725016136946132489344954145921580927081 : Int) * 3 ≤ (4 : Int) * 200531740633764823428155201920229616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167864787486648455315152772818480700057218757 rfl
  have hBridge42 : (q11EdgeS001G007082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200531740633764823428155201920229616200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200531740633764823428155201920229616199999999 rfl
  have hInt45 : (2 : Int) * 200531740633764823428155201920229616200000000 ≤ (211420725016136946132489344954145921580927081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233198693780881191541157631021978532342781243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G007082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G007082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G007082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211420725016136946132489344954145921580927081 : Int) - (Nat.log2 25066467579220602928519400240028702025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G007082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G007082F00LogDown_exact : rdn (q11EdgeS001G007082F00LogArgument / pow2z q11EdgeS001G007082F00LogK) = q11EdgeS001G007082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G007082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G007082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F00LogArgument = N3.frac (211420725016136946132489344954145921580927081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200531740633764823428155201920229616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211420725016136946132489344954145921580927081 : Int) * 1 * (200531740633764823428155201920229616200000000 : Int) = (211420725016136946132489344954145921580927081 : Int) * 25066467579220602928519400240028702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F00LogArgument / pow2z q11EdgeS001G007082F00LogK) = N3.frac (211420725016136946132489344954145921580927081) (200531740633764823428155201920229616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200531740633764823428155201920229616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159215717040 : Int) * 200531740633764823428155201920229616200000000 ≤ (211420725016136946132489344954145921580927081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25823684469064111143994892549782097470201856 rfl
  have hInt18 : (211420725016136946132489344954145921580927081 : Int) * 1099511627776 < ((1159215717040 : Int)+1) * 200531740633764823428155201920229616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174708056164700712284160309370447518729798143 rfl
  have hBridge19 : (rdn (q11EdgeS001G007082F00LogArgument / pow2z q11EdgeS001G007082F00LogK)) = N3.frac (1159215717040) 1099511627776 := root129_rdn_cert (1159215717040 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082F00LogDown = N3.frac (72450982315) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159215717040 : Int) * 68719476736 = (72450982315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G007082F00LogArgument / pow2z q11EdgeS001G007082F00LogK)) = q11EdgeS001G007082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082F00LogUp_exact : rup (q11EdgeS001G007082F00LogArgument / pow2z q11EdgeS001G007082F00LogK) = q11EdgeS001G007082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G007082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G007082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F00LogArgument = N3.frac (211420725016136946132489344954145921580927081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200531740633764823428155201920229616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211420725016136946132489344954145921580927081 : Int) * 1 * (200531740633764823428155201920229616200000000 : Int) = (211420725016136946132489344954145921580927081 : Int) * 25066467579220602928519400240028702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F00LogArgument / pow2z q11EdgeS001G007082F00LogK) = N3.frac (211420725016136946132489344954145921580927081) (200531740633764823428155201920229616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200531740633764823428155201920229616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159215717041 : Int)-1) * 200531740633764823428155201920229616200000000 < (211420725016136946132489344954145921580927081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25823684469064111143994892549782097470201855 rfl
  have hInt18 : (211420725016136946132489344954145921580927081 : Int) * 1099511627776 ≤ (1159215717041 : Int) * 200531740633764823428155201920229616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174708056164700712284160309370447518729798144 rfl
  have hBridge19 : (rup (q11EdgeS001G007082F00LogArgument / pow2z q11EdgeS001G007082F00LogK)) = N3.frac (1159215717041) 1099511627776 := root129_rup_cert (1159215717041 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082F00LogUp = N3.frac (1159215717041) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159215717041 : Int) * 1099511627776 = (1159215717041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G007082F00LogArgument / pow2z q11EdgeS001G007082F00LogK)) = q11EdgeS001G007082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082F00LogY_exact : logCoordinate q11EdgeS001G007082F00LogDown = q11EdgeS001G007082F00LogY := by
  have hBridge1 : q11EdgeS001G007082F00LogDown = N3.frac (72450982315) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((72450982315 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (3731505579 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G007082F00LogDown - (1 : Rat)) = N3.frac (3731505579) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((72450982315 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (141170459051 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G007082F00LogDown + (1 : Rat)) = N3.frac (141170459051) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3731505579 : Int) * 68719476736 * (141170459051 : Int) = (3731505579 : Int) * 68719476736 * (141170459051 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G007082F00LogDown - (1 : Rat)) / (q11EdgeS001G007082F00LogDown + (1 : Rat))) = N3.frac (3731505579) (141170459051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G007082F00LogDown = ((q11EdgeS001G007082F00LogDown - (1 : Rat)) / (q11EdgeS001G007082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G007082F00LogDown = N3.frac (3731505579) (141170459051) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G007082F00LogY = N3.frac (3731505579) (141170459051) := rfl
  have hInt23 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3731505579 : Int) * 141170459051 = (3731505579 : Int) * 141170459051 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G007082F00LogDown = q11EdgeS001G007082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G007082F00LogH0 : Rat := ((1210598619353781018311690953204879442102878556791461060925529806175848302427116097577280876887725140530531582256172 : Rat) / 1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385)
def q11EdgeS001G007082F00LogH1 : Rat := ((60756599444058293406969831921989069188976563219483585360583129531718706631001041414992600321 : Rat) / 182193382879641563251710098052181843341891219968395455234856931154179424056928155996865973155)
def q11EdgeS001G007082F00LogH2 : Rat := ((609776227841801621006160842321811045073894664806611491745781259553632 : Rat) / 3047359497978615250927824080479351034303149210358659475403788428593385)
def q11EdgeS001G007082F00LogH3 : Rat := ((4371234125839511004532538845876507524836671751 : Rat) / 30582010487357215137947495215633214991840092477)
def q11EdgeS001G007082F00LogH4 : Rat := ((219345400800345719153780 : Rat) / 1972980752358336714239499)
def q11EdgeS001G007082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082F00LogP1 : Rat := ((13924133886108125241 : Rat) / 19929098508670067820601)
def q11EdgeS001G007082F00LogP2 : Rat := ((193881504478264561660291724119741308081 : Rat) / 397168967368275521272045392410820973920001201)
def q11EdgeS001G007082F00LogP3 : Rat := ((2699632026395427817884159351452331872205370274559913372521 : Rat) / 7915219475269130521890452157089223465722465481451063572477372541801)
def q11EdgeS001G007082F00LogP4 : Rat := ((37590037778755321277933184042288026375450804874871000389975224148948955902561 : Rat) / 157743188640382305845636448530027569992979411228048013190352321345609890958379355841442401)
def q11EdgeS001G007082F00LogP5 : Rat := ((523408718815251571802913295760306118532946057727425261169512635033902833262303460035708780642201 : Rat) / 3143679545485904194604786416727619875738236838711249806376457048524978111172074741931321348504703276154342703001)
def q11EdgeS001G007082F00LogP6 : Rat := ((7288013077939883878419107445692837363403914187112703589514588640254158694974633321315328780399306666235840117895441 : Rat) / 62650699341679729921440872698509788924745805601288895953549958159384780683553069855352282936971030097402954054548841290009547492323601)
theorem q11EdgeS001G007082F00LogH6_exact : hsum (q11EdgeS001G007082F00LogY ^ 2) 6 0 = q11EdgeS001G007082F00LogH6 := by
  have hBridge1 : q11EdgeS001G007082F00LogY = N3.frac (3731505579) (141170459051) := rfl
  have hInt2 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3731505579 : Int) * (3731505579 : Int) * (19929098508670067820601 : Int) = (13924133886108125241 : Int) * 141170459051 * 141170459051 := rfl
  have hBridge6 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) = N3.frac (13924133886108125241) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F00LogY ^ 2) = (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) := pow_two q11EdgeS001G007082F00LogY
  have hBridge8 : (q11EdgeS001G007082F00LogY ^ 2) = N3.frac (13924133886108125241) (19929098508670067820601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G007082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G007082F00LogH5_exact : hsum (q11EdgeS001G007082F00LogY ^ 2) 5 1 = q11EdgeS001G007082F00LogH5 := by
  have hBridge1 : q11EdgeS001G007082F00LogY = N3.frac (3731505579) (141170459051) := rfl
  have hInt2 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3731505579 : Int) * (3731505579 : Int) * (19929098508670067820601 : Int) = (13924133886108125241 : Int) * 141170459051 * 141170459051 := rfl
  have hBridge6 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) = N3.frac (13924133886108125241) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F00LogY ^ 2) = (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) := pow_two q11EdgeS001G007082F00LogY
  have hBridge8 : (q11EdgeS001G007082F00LogY ^ 2) = N3.frac (13924133886108125241) (19929098508670067820601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13924133886108125241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19929098508670067820601 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH6)) = q11EdgeS001G007082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F00LogY ^ 2) 5 0 q11EdgeS001G007082F00LogH6 q11EdgeS001G007082F00LogH5 q11EdgeS001G007082F00LogH6_exact hBridge32
theorem q11EdgeS001G007082F00LogH4_exact : hsum (q11EdgeS001G007082F00LogY ^ 2) 4 2 = q11EdgeS001G007082F00LogH4 := by
  have hBridge1 : q11EdgeS001G007082F00LogY = N3.frac (3731505579) (141170459051) := rfl
  have hInt2 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3731505579 : Int) * (3731505579 : Int) * (19929098508670067820601 : Int) = (13924133886108125241 : Int) * 141170459051 * 141170459051 := rfl
  have hBridge6 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) = N3.frac (13924133886108125241) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F00LogY ^ 2) = (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) := pow_two q11EdgeS001G007082F00LogY
  have hBridge8 : (q11EdgeS001G007082F00LogY ^ 2) = N3.frac (13924133886108125241) (19929098508670067820601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F00LogH4 = N3.frac (219345400800345719153780) (1972980752358336714239499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (219220083595370746026611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13924133886108125241 : Int) * (1 : Int) * (219220083595370746026611 : Int) = (13924133886108125241 : Int) * 19929098508670067820601 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH5) = N3.frac (13924133886108125241) (219220083595370746026611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (219220083595370746026611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1972980752358336714239499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 219220083595370746026611 + (13924133886108125241 : Int) * 9) * (1972980752358336714239499 : Int) = (219345400800345719153780 : Int) * 9 * 219220083595370746026611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH5)) = N3.frac (219345400800345719153780) (1972980752358336714239499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1972980752358336714239499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1972980752358336714239499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (219345400800345719153780 : Int) * 1972980752358336714239499 = (219345400800345719153780 : Int) * 1972980752358336714239499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH5)) = q11EdgeS001G007082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F00LogY ^ 2) 4 1 q11EdgeS001G007082F00LogH5 q11EdgeS001G007082F00LogH4 q11EdgeS001G007082F00LogH5_exact hBridge32
theorem q11EdgeS001G007082F00LogH3_exact : hsum (q11EdgeS001G007082F00LogY ^ 2) 3 3 = q11EdgeS001G007082F00LogH3 := by
  have hBridge1 : q11EdgeS001G007082F00LogY = N3.frac (3731505579) (141170459051) := rfl
  have hInt2 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3731505579 : Int) * (3731505579 : Int) * (19929098508670067820601 : Int) = (13924133886108125241 : Int) * 141170459051 * 141170459051 := rfl
  have hBridge6 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) = N3.frac (13924133886108125241) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F00LogY ^ 2) = (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) := pow_two q11EdgeS001G007082F00LogY
  have hBridge8 : (q11EdgeS001G007082F00LogY ^ 2) = N3.frac (13924133886108125241) (19929098508670067820601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F00LogH3 = N3.frac (4371234125839511004532538845876507524836671751) (30582010487357215137947495215633214991840092477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F00LogH4 = N3.frac (219345400800345719153780) (1972980752358336714239499) := rfl
  have hInt19 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1972980752358336714239499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4368858641051030733992499316519030713120013211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13924133886108125241 : Int) * (219345400800345719153780 : Int) * (4368858641051030733992499316519030713120013211 : Int) = (339354969782895791434218479639544530951220 : Int) * 19929098508670067820601 * 1972980752358336714239499 := rfl
  have hBridge23 : ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH4) = N3.frac (339354969782895791434218479639544530951220) (4368858641051030733992499316519030713120013211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4368858641051030733992499316519030713120013211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30582010487357215137947495215633214991840092477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4368858641051030733992499316519030713120013211 + (339354969782895791434218479639544530951220 : Int) * 7) * (30582010487357215137947495215633214991840092477 : Int) = (4371234125839511004532538845876507524836671751 : Int) * 7 * 4368858641051030733992499316519030713120013211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH4)) = N3.frac (4371234125839511004532538845876507524836671751) (30582010487357215137947495215633214991840092477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30582010487357215137947495215633214991840092477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30582010487357215137947495215633214991840092477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4371234125839511004532538845876507524836671751 : Int) * 30582010487357215137947495215633214991840092477 = (4371234125839511004532538845876507524836671751 : Int) * 30582010487357215137947495215633214991840092477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH4)) = q11EdgeS001G007082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F00LogY ^ 2) 3 2 q11EdgeS001G007082F00LogH4 q11EdgeS001G007082F00LogH3 q11EdgeS001G007082F00LogH4_exact hBridge32
theorem q11EdgeS001G007082F00LogH2_exact : hsum (q11EdgeS001G007082F00LogY ^ 2) 2 4 = q11EdgeS001G007082F00LogH2 := by
  have hBridge1 : q11EdgeS001G007082F00LogY = N3.frac (3731505579) (141170459051) := rfl
  have hInt2 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3731505579 : Int) * (3731505579 : Int) * (19929098508670067820601 : Int) = (13924133886108125241 : Int) * 141170459051 * 141170459051 := rfl
  have hBridge6 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) = N3.frac (13924133886108125241) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F00LogY ^ 2) = (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) := pow_two q11EdgeS001G007082F00LogY
  have hBridge8 : (q11EdgeS001G007082F00LogY ^ 2) = N3.frac (13924133886108125241) (19929098508670067820601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F00LogH2 = N3.frac (609776227841801621006160842321811045073894664806611491745781259553632) (3047359497978615250927824080479351034303149210358659475403788428593385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F00LogH3 = N3.frac (4371234125839511004532538845876507524836671751) (30582010487357215137947495215633214991840092477) := rfl
  have hInt19 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30582010487357215137947495215633214991840092477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (609471899595723050185564816095870206860629842071731895080757685718677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13924133886108125241 : Int) * (4371234125839511004532538845876507524836671751 : Int) * (609471899595723050185564816095870206860629842071731895080757685718677 : Int) = (60865649215714164119205245188167642652964546975919333004714766991 : Int) * 19929098508670067820601 * 30582010487357215137947495215633214991840092477 := rfl
  have hBridge23 : ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH3) = N3.frac (60865649215714164119205245188167642652964546975919333004714766991) (609471899595723050185564816095870206860629842071731895080757685718677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (609471899595723050185564816095870206860629842071731895080757685718677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3047359497978615250927824080479351034303149210358659475403788428593385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 609471899595723050185564816095870206860629842071731895080757685718677 + (60865649215714164119205245188167642652964546975919333004714766991 : Int) * 5) * (3047359497978615250927824080479351034303149210358659475403788428593385 : Int) = (609776227841801621006160842321811045073894664806611491745781259553632 : Int) * 5 * 609471899595723050185564816095870206860629842071731895080757685718677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH3)) = N3.frac (609776227841801621006160842321811045073894664806611491745781259553632) (3047359497978615250927824080479351034303149210358659475403788428593385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3047359497978615250927824080479351034303149210358659475403788428593385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3047359497978615250927824080479351034303149210358659475403788428593385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (609776227841801621006160842321811045073894664806611491745781259553632 : Int) * 3047359497978615250927824080479351034303149210358659475403788428593385 = (609776227841801621006160842321811045073894664806611491745781259553632 : Int) * 3047359497978615250927824080479351034303149210358659475403788428593385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH3)) = q11EdgeS001G007082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F00LogY ^ 2) 2 3 q11EdgeS001G007082F00LogH3 q11EdgeS001G007082F00LogH2 q11EdgeS001G007082F00LogH3_exact hBridge32
theorem q11EdgeS001G007082F00LogH1_exact : hsum (q11EdgeS001G007082F00LogY ^ 2) 1 5 = q11EdgeS001G007082F00LogH1 := by
  have hBridge1 : q11EdgeS001G007082F00LogY = N3.frac (3731505579) (141170459051) := rfl
  have hInt2 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3731505579 : Int) * (3731505579 : Int) * (19929098508670067820601 : Int) = (13924133886108125241 : Int) * 141170459051 * 141170459051 := rfl
  have hBridge6 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) = N3.frac (13924133886108125241) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F00LogY ^ 2) = (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) := pow_two q11EdgeS001G007082F00LogY
  have hBridge8 : (q11EdgeS001G007082F00LogY ^ 2) = N3.frac (13924133886108125241) (19929098508670067820601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F00LogH1 = N3.frac (60756599444058293406969831921989069188976563219483585360583129531718706631001041414992600321) (182193382879641563251710098052181843341891219968395455234856931154179424056928155996865973155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F00LogH2 = N3.frac (609776227841801621006160842321811045073894664806611491745781259553632) (3047359497978615250927824080479351034303149210358659475403788428593385) := rfl
  have hInt19 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3047359497978615250927824080479351034303149210358659475403788428593385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60731127626547187750570032684060614447297073322798485078285643718059808018976051998955324385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13924133886108125241 : Int) * (609776227841801621006160842321811045073894664806611491745781259553632 : Int) * (60731127626547187750570032684060614447297073322798485078285643718059808018976051998955324385 : Int) = (8490605837035218799933079309484913893163298895033427432495271219632870674996472012425312 : Int) * 19929098508670067820601 * 3047359497978615250927824080479351034303149210358659475403788428593385 := rfl
  have hBridge23 : ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH2) = N3.frac (8490605837035218799933079309484913893163298895033427432495271219632870674996472012425312) (60731127626547187750570032684060614447297073322798485078285643718059808018976051998955324385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60731127626547187750570032684060614447297073322798485078285643718059808018976051998955324385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (182193382879641563251710098052181843341891219968395455234856931154179424056928155996865973155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60731127626547187750570032684060614447297073322798485078285643718059808018976051998955324385 + (8490605837035218799933079309484913893163298895033427432495271219632870674996472012425312 : Int) * 3) * (182193382879641563251710098052181843341891219968395455234856931154179424056928155996865973155 : Int) = (60756599444058293406969831921989069188976563219483585360583129531718706631001041414992600321 : Int) * 3 * 60731127626547187750570032684060614447297073322798485078285643718059808018976051998955324385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH2)) = N3.frac (60756599444058293406969831921989069188976563219483585360583129531718706631001041414992600321) (182193382879641563251710098052181843341891219968395455234856931154179424056928155996865973155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (182193382879641563251710098052181843341891219968395455234856931154179424056928155996865973155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182193382879641563251710098052181843341891219968395455234856931154179424056928155996865973155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60756599444058293406969831921989069188976563219483585360583129531718706631001041414992600321 : Int) * 182193382879641563251710098052181843341891219968395455234856931154179424056928155996865973155 = (60756599444058293406969831921989069188976563219483585360583129531718706631001041414992600321 : Int) * 182193382879641563251710098052181843341891219968395455234856931154179424056928155996865973155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH2)) = q11EdgeS001G007082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F00LogY ^ 2) 1 4 q11EdgeS001G007082F00LogH2 q11EdgeS001G007082F00LogH1 q11EdgeS001G007082F00LogH2_exact hBridge32
theorem q11EdgeS001G007082F00LogH0_exact : hsum (q11EdgeS001G007082F00LogY ^ 2) 0 6 = q11EdgeS001G007082F00LogH0 := by
  have hBridge1 : q11EdgeS001G007082F00LogY = N3.frac (3731505579) (141170459051) := rfl
  have hInt2 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3731505579 : Int) * (3731505579 : Int) * (19929098508670067820601 : Int) = (13924133886108125241 : Int) * 141170459051 * 141170459051 := rfl
  have hBridge6 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) = N3.frac (13924133886108125241) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F00LogY ^ 2) = (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) := pow_two q11EdgeS001G007082F00LogY
  have hBridge8 : (q11EdgeS001G007082F00LogY ^ 2) = N3.frac (13924133886108125241) (19929098508670067820601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F00LogH0 = N3.frac (1210598619353781018311690953204879442102878556791461060925529806175848302427116097577280876887725140530531582256172) (1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F00LogH1 = N3.frac (60756599444058293406969831921989069188976563219483585360583129531718706631001041414992600321) (182193382879641563251710098052181843341891219968395455234856931154179424056928155996865973155) := rfl
  have hInt19 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182193382879641563251710098052181843341891219968395455234856931154179424056928155996865973155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13924133886108125241 : Int) * (60756599444058293406969831921989069188976563219483585360583129531718706631001041414992600321 : Int) * (1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385 : Int) = (281994341707903388848182764745789943657373887629885470593842493731729625867321933722157713414379211109641600787 : Int) * 19929098508670067820601 * 182193382879641563251710098052181843341891219968395455234856931154179424056928155996865973155 := rfl
  have hBridge23 : ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH1) = N3.frac (281994341707903388848182764745789943657373887629885470593842493731729625867321933722157713414379211109641600787) (1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385 + (281994341707903388848182764745789943657373887629885470593842493731729625867321933722157713414379211109641600787 : Int) * 1) * (1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385 : Int) = (1210598619353781018311690953204879442102878556791461060925529806175848302427116097577280876887725140530531582256172 : Int) * 1 * 1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH1)) = N3.frac (1210598619353781018311690953204879442102878556791461060925529806175848302427116097577280876887725140530531582256172) (1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1210598619353781018311690953204879442102878556791461060925529806175848302427116097577280876887725140530531582256172 : Int) * 1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385 = (1210598619353781018311690953204879442102878556791461060925529806175848302427116097577280876887725140530531582256172 : Int) * 1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082F00LogY ^ 2) * q11EdgeS001G007082F00LogH1)) = q11EdgeS001G007082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F00LogY ^ 2) 0 5 q11EdgeS001G007082F00LogH1 q11EdgeS001G007082F00LogH0 q11EdgeS001G007082F00LogH1_exact hBridge32
theorem q11EdgeS001G007082F00LogP0_exact : (q11EdgeS001G007082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G007082F00LogP0 := by
  have hBridge1 : q11EdgeS001G007082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G007082F00LogP1_exact : (q11EdgeS001G007082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G007082F00LogP1 := by
  have hBridge1 : q11EdgeS001G007082F00LogP1 = N3.frac (13924133886108125241) (19929098508670067820601) := rfl
  have hBridge2 : q11EdgeS001G007082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082F00LogY = N3.frac (3731505579) (141170459051) := rfl
  have hInt4 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3731505579 : Int) * (3731505579 : Int) * (19929098508670067820601 : Int) = (13924133886108125241 : Int) * 141170459051 * 141170459051 := rfl
  have hBridge8 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) = N3.frac (13924133886108125241) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F00LogY ^ 2) = (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) := pow_two q11EdgeS001G007082F00LogY
  have hBridge10 : (q11EdgeS001G007082F00LogY ^ 2) = N3.frac (13924133886108125241) (19929098508670067820601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13924133886108125241 : Int) * (19929098508670067820601 : Int) = (13924133886108125241 : Int) * 1 * 19929098508670067820601 := rfl
  have hBridge15 : (q11EdgeS001G007082F00LogP0 * (q11EdgeS001G007082F00LogY ^ 2)) = N3.frac (13924133886108125241) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13924133886108125241 : Int) * 19929098508670067820601 = (13924133886108125241 : Int) * 19929098508670067820601 := rfl
  have hBridge19 : (q11EdgeS001G007082F00LogP0 * (q11EdgeS001G007082F00LogY ^ 2)) = q11EdgeS001G007082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F00LogY ^ 2) 0 q11EdgeS001G007082F00LogP0 q11EdgeS001G007082F00LogP1 q11EdgeS001G007082F00LogP0_exact hBridge19
theorem q11EdgeS001G007082F00LogP2_exact : (q11EdgeS001G007082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G007082F00LogP2 := by
  have hBridge1 : q11EdgeS001G007082F00LogP2 = N3.frac (193881504478264561660291724119741308081) (397168967368275521272045392410820973920001201) := rfl
  have hBridge2 : q11EdgeS001G007082F00LogP1 = N3.frac (13924133886108125241) (19929098508670067820601) := rfl
  have hBridge3 : q11EdgeS001G007082F00LogY = N3.frac (3731505579) (141170459051) := rfl
  have hInt4 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3731505579 : Int) * (3731505579 : Int) * (19929098508670067820601 : Int) = (13924133886108125241 : Int) * 141170459051 * 141170459051 := rfl
  have hBridge8 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) = N3.frac (13924133886108125241) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F00LogY ^ 2) = (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) := pow_two q11EdgeS001G007082F00LogY
  have hBridge10 : (q11EdgeS001G007082F00LogY ^ 2) = N3.frac (13924133886108125241) (19929098508670067820601) := hBridge9.trans hBridge8
  have hInt11 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (397168967368275521272045392410820973920001201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13924133886108125241 : Int) * (13924133886108125241 : Int) * (397168967368275521272045392410820973920001201 : Int) = (193881504478264561660291724119741308081 : Int) * 19929098508670067820601 * 19929098508670067820601 := rfl
  have hBridge15 : (q11EdgeS001G007082F00LogP1 * (q11EdgeS001G007082F00LogY ^ 2)) = N3.frac (193881504478264561660291724119741308081) (397168967368275521272045392410820973920001201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (397168967368275521272045392410820973920001201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (397168967368275521272045392410820973920001201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (193881504478264561660291724119741308081 : Int) * 397168967368275521272045392410820973920001201 = (193881504478264561660291724119741308081 : Int) * 397168967368275521272045392410820973920001201 := rfl
  have hBridge19 : (q11EdgeS001G007082F00LogP1 * (q11EdgeS001G007082F00LogY ^ 2)) = q11EdgeS001G007082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F00LogY ^ 2) 1 q11EdgeS001G007082F00LogP1 q11EdgeS001G007082F00LogP2 q11EdgeS001G007082F00LogP1_exact hBridge19
theorem q11EdgeS001G007082F00LogP3_exact : (q11EdgeS001G007082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G007082F00LogP3 := by
  have hBridge1 : q11EdgeS001G007082F00LogP3 = N3.frac (2699632026395427817884159351452331872205370274559913372521) (7915219475269130521890452157089223465722465481451063572477372541801) := rfl
  have hBridge2 : q11EdgeS001G007082F00LogP2 = N3.frac (193881504478264561660291724119741308081) (397168967368275521272045392410820973920001201) := rfl
  have hBridge3 : q11EdgeS001G007082F00LogY = N3.frac (3731505579) (141170459051) := rfl
  have hInt4 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3731505579 : Int) * (3731505579 : Int) * (19929098508670067820601 : Int) = (13924133886108125241 : Int) * 141170459051 * 141170459051 := rfl
  have hBridge8 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) = N3.frac (13924133886108125241) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F00LogY ^ 2) = (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) := pow_two q11EdgeS001G007082F00LogY
  have hBridge10 : (q11EdgeS001G007082F00LogY ^ 2) = N3.frac (13924133886108125241) (19929098508670067820601) := hBridge9.trans hBridge8
  have hInt11 : (397168967368275521272045392410820973920001201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7915219475269130521890452157089223465722465481451063572477372541801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193881504478264561660291724119741308081 : Int) * (13924133886108125241 : Int) * (7915219475269130521890452157089223465722465481451063572477372541801 : Int) = (2699632026395427817884159351452331872205370274559913372521 : Int) * 397168967368275521272045392410820973920001201 * 19929098508670067820601 := rfl
  have hBridge15 : (q11EdgeS001G007082F00LogP2 * (q11EdgeS001G007082F00LogY ^ 2)) = N3.frac (2699632026395427817884159351452331872205370274559913372521) (7915219475269130521890452157089223465722465481451063572477372541801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7915219475269130521890452157089223465722465481451063572477372541801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7915219475269130521890452157089223465722465481451063572477372541801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2699632026395427817884159351452331872205370274559913372521 : Int) * 7915219475269130521890452157089223465722465481451063572477372541801 = (2699632026395427817884159351452331872205370274559913372521 : Int) * 7915219475269130521890452157089223465722465481451063572477372541801 := rfl
  have hBridge19 : (q11EdgeS001G007082F00LogP2 * (q11EdgeS001G007082F00LogY ^ 2)) = q11EdgeS001G007082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F00LogY ^ 2) 2 q11EdgeS001G007082F00LogP2 q11EdgeS001G007082F00LogP3 q11EdgeS001G007082F00LogP2_exact hBridge19
theorem q11EdgeS001G007082F00LogP4_exact : (q11EdgeS001G007082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G007082F00LogP4 := by
  have hBridge1 : q11EdgeS001G007082F00LogP4 = N3.frac (37590037778755321277933184042288026375450804874871000389975224148948955902561) (157743188640382305845636448530027569992979411228048013190352321345609890958379355841442401) := rfl
  have hBridge2 : q11EdgeS001G007082F00LogP3 = N3.frac (2699632026395427817884159351452331872205370274559913372521) (7915219475269130521890452157089223465722465481451063572477372541801) := rfl
  have hBridge3 : q11EdgeS001G007082F00LogY = N3.frac (3731505579) (141170459051) := rfl
  have hInt4 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3731505579 : Int) * (3731505579 : Int) * (19929098508670067820601 : Int) = (13924133886108125241 : Int) * 141170459051 * 141170459051 := rfl
  have hBridge8 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) = N3.frac (13924133886108125241) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F00LogY ^ 2) = (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) := pow_two q11EdgeS001G007082F00LogY
  have hBridge10 : (q11EdgeS001G007082F00LogY ^ 2) = N3.frac (13924133886108125241) (19929098508670067820601) := hBridge9.trans hBridge8
  have hInt11 : (7915219475269130521890452157089223465722465481451063572477372541801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (157743188640382305845636448530027569992979411228048013190352321345609890958379355841442401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2699632026395427817884159351452331872205370274559913372521 : Int) * (13924133886108125241 : Int) * (157743188640382305845636448530027569992979411228048013190352321345609890958379355841442401 : Int) = (37590037778755321277933184042288026375450804874871000389975224148948955902561 : Int) * 7915219475269130521890452157089223465722465481451063572477372541801 * 19929098508670067820601 := rfl
  have hBridge15 : (q11EdgeS001G007082F00LogP3 * (q11EdgeS001G007082F00LogY ^ 2)) = N3.frac (37590037778755321277933184042288026375450804874871000389975224148948955902561) (157743188640382305845636448530027569992979411228048013190352321345609890958379355841442401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (157743188640382305845636448530027569992979411228048013190352321345609890958379355841442401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (157743188640382305845636448530027569992979411228048013190352321345609890958379355841442401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37590037778755321277933184042288026375450804874871000389975224148948955902561 : Int) * 157743188640382305845636448530027569992979411228048013190352321345609890958379355841442401 = (37590037778755321277933184042288026375450804874871000389975224148948955902561 : Int) * 157743188640382305845636448530027569992979411228048013190352321345609890958379355841442401 := rfl
  have hBridge19 : (q11EdgeS001G007082F00LogP3 * (q11EdgeS001G007082F00LogY ^ 2)) = q11EdgeS001G007082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F00LogY ^ 2) 3 q11EdgeS001G007082F00LogP3 q11EdgeS001G007082F00LogP4 q11EdgeS001G007082F00LogP3_exact hBridge19
theorem q11EdgeS001G007082F00LogP5_exact : (q11EdgeS001G007082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G007082F00LogP5 := by
  have hBridge1 : q11EdgeS001G007082F00LogP5 = N3.frac (523408718815251571802913295760306118532946057727425261169512635033902833262303460035708780642201) (3143679545485904194604786416727619875738236838711249806376457048524978111172074741931321348504703276154342703001) := rfl
  have hBridge2 : q11EdgeS001G007082F00LogP4 = N3.frac (37590037778755321277933184042288026375450804874871000389975224148948955902561) (157743188640382305845636448530027569992979411228048013190352321345609890958379355841442401) := rfl
  have hBridge3 : q11EdgeS001G007082F00LogY = N3.frac (3731505579) (141170459051) := rfl
  have hInt4 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3731505579 : Int) * (3731505579 : Int) * (19929098508670067820601 : Int) = (13924133886108125241 : Int) * 141170459051 * 141170459051 := rfl
  have hBridge8 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) = N3.frac (13924133886108125241) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F00LogY ^ 2) = (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) := pow_two q11EdgeS001G007082F00LogY
  have hBridge10 : (q11EdgeS001G007082F00LogY ^ 2) = N3.frac (13924133886108125241) (19929098508670067820601) := hBridge9.trans hBridge8
  have hInt11 : (157743188640382305845636448530027569992979411228048013190352321345609890958379355841442401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3143679545485904194604786416727619875738236838711249806376457048524978111172074741931321348504703276154342703001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37590037778755321277933184042288026375450804874871000389975224148948955902561 : Int) * (13924133886108125241 : Int) * (3143679545485904194604786416727619875738236838711249806376457048524978111172074741931321348504703276154342703001 : Int) = (523408718815251571802913295760306118532946057727425261169512635033902833262303460035708780642201 : Int) * 157743188640382305845636448530027569992979411228048013190352321345609890958379355841442401 * 19929098508670067820601 := rfl
  have hBridge15 : (q11EdgeS001G007082F00LogP4 * (q11EdgeS001G007082F00LogY ^ 2)) = N3.frac (523408718815251571802913295760306118532946057727425261169512635033902833262303460035708780642201) (3143679545485904194604786416727619875738236838711249806376457048524978111172074741931321348504703276154342703001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3143679545485904194604786416727619875738236838711249806376457048524978111172074741931321348504703276154342703001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3143679545485904194604786416727619875738236838711249806376457048524978111172074741931321348504703276154342703001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (523408718815251571802913295760306118532946057727425261169512635033902833262303460035708780642201 : Int) * 3143679545485904194604786416727619875738236838711249806376457048524978111172074741931321348504703276154342703001 = (523408718815251571802913295760306118532946057727425261169512635033902833262303460035708780642201 : Int) * 3143679545485904194604786416727619875738236838711249806376457048524978111172074741931321348504703276154342703001 := rfl
  have hBridge19 : (q11EdgeS001G007082F00LogP4 * (q11EdgeS001G007082F00LogY ^ 2)) = q11EdgeS001G007082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F00LogY ^ 2) 4 q11EdgeS001G007082F00LogP4 q11EdgeS001G007082F00LogP5 q11EdgeS001G007082F00LogP4_exact hBridge19
theorem q11EdgeS001G007082F00LogP6_exact : (q11EdgeS001G007082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G007082F00LogP6 := by
  have hBridge1 : q11EdgeS001G007082F00LogP6 = N3.frac (7288013077939883878419107445692837363403914187112703589514588640254158694974633321315328780399306666235840117895441) (62650699341679729921440872698509788924745805601288895953549958159384780683553069855352282936971030097402954054548841290009547492323601) := rfl
  have hBridge2 : q11EdgeS001G007082F00LogP5 = N3.frac (523408718815251571802913295760306118532946057727425261169512635033902833262303460035708780642201) (3143679545485904194604786416727619875738236838711249806376457048524978111172074741931321348504703276154342703001) := rfl
  have hBridge3 : q11EdgeS001G007082F00LogY = N3.frac (3731505579) (141170459051) := rfl
  have hInt4 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3731505579 : Int) * (3731505579 : Int) * (19929098508670067820601 : Int) = (13924133886108125241 : Int) * 141170459051 * 141170459051 := rfl
  have hBridge8 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) = N3.frac (13924133886108125241) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F00LogY ^ 2) = (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) := pow_two q11EdgeS001G007082F00LogY
  have hBridge10 : (q11EdgeS001G007082F00LogY ^ 2) = N3.frac (13924133886108125241) (19929098508670067820601) := hBridge9.trans hBridge8
  have hInt11 : (3143679545485904194604786416727619875738236838711249806376457048524978111172074741931321348504703276154342703001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62650699341679729921440872698509788924745805601288895953549958159384780683553069855352282936971030097402954054548841290009547492323601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (523408718815251571802913295760306118532946057727425261169512635033902833262303460035708780642201 : Int) * (13924133886108125241 : Int) * (62650699341679729921440872698509788924745805601288895953549958159384780683553069855352282936971030097402954054548841290009547492323601 : Int) = (7288013077939883878419107445692837363403914187112703589514588640254158694974633321315328780399306666235840117895441 : Int) * 3143679545485904194604786416727619875738236838711249806376457048524978111172074741931321348504703276154342703001 * 19929098508670067820601 := rfl
  have hBridge15 : (q11EdgeS001G007082F00LogP5 * (q11EdgeS001G007082F00LogY ^ 2)) = N3.frac (7288013077939883878419107445692837363403914187112703589514588640254158694974633321315328780399306666235840117895441) (62650699341679729921440872698509788924745805601288895953549958159384780683553069855352282936971030097402954054548841290009547492323601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62650699341679729921440872698509788924745805601288895953549958159384780683553069855352282936971030097402954054548841290009547492323601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62650699341679729921440872698509788924745805601288895953549958159384780683553069855352282936971030097402954054548841290009547492323601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7288013077939883878419107445692837363403914187112703589514588640254158694974633321315328780399306666235840117895441 : Int) * 62650699341679729921440872698509788924745805601288895953549958159384780683553069855352282936971030097402954054548841290009547492323601 = (7288013077939883878419107445692837363403914187112703589514588640254158694974633321315328780399306666235840117895441 : Int) * 62650699341679729921440872698509788924745805601288895953549958159384780683553069855352282936971030097402954054548841290009547492323601 := rfl
  have hBridge19 : (q11EdgeS001G007082F00LogP5 * (q11EdgeS001G007082F00LogY ^ 2)) = q11EdgeS001G007082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F00LogY ^ 2) 5 q11EdgeS001G007082F00LogP5 q11EdgeS001G007082F00LogP6 q11EdgeS001G007082F00LogP5_exact hBridge19
def q11EdgeS001G007082F00LogPositive : QI := ⟨((293063706351 : Rat) / 137438953472), ((1172254825405 : Rat) / 549755813888)⟩
theorem q11EdgeS001G007082F00LogPositive_exact : logPos q11EdgeS001G007082F00LogArgument q11EdgeS001G007082F00LogK = q11EdgeS001G007082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G007082F00LogArgument q11EdgeS001G007082F00LogK q11EdgeS001G007082F00LogDown q11EdgeS001G007082F00LogUp q11EdgeS001G007082F00LogY q11EdgeS001G007082F00LogH0 q11EdgeS001G007082F00LogP6 q11EdgeS001G007082F00LogPositive
    q11EdgeS001G007082F00LogDown_exact q11EdgeS001G007082F00LogUp_exact q11EdgeS001G007082F00LogY_exact q11EdgeS001G007082F00LogH0_exact q11EdgeS001G007082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F00LogDown = N3.frac (72450982315) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G007082F00LogUp = N3.frac (1159215717041) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G007082F00LogY = N3.frac (3731505579) (141170459051) := rfl
  have hBridge7 : q11EdgeS001G007082F00LogH0 = N3.frac (1210598619353781018311690953204879442102878556791461060925529806175848302427116097577280876887725140530531582256172) (1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385) := rfl
  have hBridge8 : q11EdgeS001G007082F00LogP6 = N3.frac (7288013077939883878419107445692837363403914187112703589514588640254158694974633321315328780399306666235840117895441) (62650699341679729921440872698509788924745805601288895953549958159384780683553069855352282936971030097402954054548841290009547492323601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (72450982315 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72450982314 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G007082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (141170459051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141170459050 rfl
  have hInt15 : (0 : Int) * 141170459051 ≤ (3731505579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3731505579 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G007082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (170860953550011390050833192348930280989110411733177080225578233756813460821647150643652892337111045861992089804281980245139635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3731505579 : Int) * (1210598619353781018311690953204879442102878556791461060925529806175848302427116097577280876887725140530531582256172 : Int) * (170860953550011390050833192348930280989110411733177080225578233756813460821647150643652892337111045861992089804281980245139635 : Int) = (4517355502048331244574375952807835568229298826626805288404873375275966595564462958990331975756558518508237619024603225183588 : Int) * 141170459051 * 1210316625012073114922842770440133652159221182903831175454935963682116572801248775643558719174310761319421940655385 := rfl
  have hBridge21 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogH0) = N3.frac (4517355502048331244574375952807835568229298826626805288404873375275966595564462958990331975756558518508237619024603225183588) (170860953550011390050833192348930280989110411733177080225578233756813460821647150643652892337111045861992089804281980245139635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (170860953550011390050833192348930280989110411733177080225578233756813460821647150643652892337111045861992089804281980245139635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (170860953550011390050833192348930280989110411733177080225578233756813460821647150643652892337111045861992089804281980245139635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4517355502048331244574375952807835568229298826626805288404873375275966595564462958990331975756558518508237619024603225183588 : Int) * (170860953550011390050833192348930280989110411733177080225578233756813460821647150643652892337111045861992089804281980245139635 : Int) = (9034711004096662489148751905615671136458597653253610576809746750551933191128925917980663951513117037016475238049206450367176 : Int) * 1 * 170860953550011390050833192348930280989110411733177080225578233756813460821647150643652892337111045861992089804281980245139635 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogH0)) = N3.frac (9034711004096662489148751905615671136458597653253610576809746750551933191128925917980663951513117037016475238049206450367176) (170860953550011390050833192348930280989110411733177080225578233756813460821647150643652892337111045861992089804281980245139635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (62650699341679729921440872698509788924745805601288895953549958159384780683553069855352282936971030097402954054548841290009547492323601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8844427985931110970431508166202680026123481070220760519031623966422192512840144437200351951533034818338712266804121619610790839664108651811362651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3731505579 : Int) * (7288013077939883878419107445692837363403914187112703589514588640254158694974633321315328780399306666235840117895441 : Int) * (8844427985931110970431508166202680026123481070220760519031623966422192512840144437200351951533034818338712266804121619610790839664108651811362651 : Int) = (27195261460157638518933057133803262141881356219648303346047013412998417148249203501967448962279278672790928329678855830165339 : Int) * 141170459051 * 62650699341679729921440872698509788924745805601288895953549958159384780683553069855352282936971030097402954054548841290009547492323601 := rfl
  have hBridge31 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogP6) = N3.frac (27195261460157638518933057133803262141881356219648303346047013412998417148249203501967448962279278672790928329678855830165339) (8844427985931110970431508166202680026123481070220760519031623966422192512840144437200351951533034818338712266804121619610790839664108651811362651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (141170459051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3731505579 : Int) * (3731505579 : Int) * (19929098508670067820601 : Int) = (13924133886108125241 : Int) * 141170459051 * 141170459051 := rfl
  have hBridge36 : (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) = N3.frac (13924133886108125241) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G007082F00LogY ^ 2) = (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogY) := pow_two q11EdgeS001G007082F00LogY
  have hBridge38 : (q11EdgeS001G007082F00LogY ^ 2) = N3.frac (13924133886108125241) (19929098508670067820601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 19929098508670067820601 - (13924133886108125241 : Int) * 1) * (19929098508670067820601 : Int) = (19915174374783959695360 : Int) * 1 * 19929098508670067820601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G007082F00LogY ^ 2)) = N3.frac (19915174374783959695360) (19929098508670067820601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8844427985931110970431508166202680026123481070220760519031623966422192512840144437200351951533034818338712266804121619610790839664108651811362651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (19929098508670067820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8838248529325556528941448803856650708194791456392881328759281697829744870310022514386180474636428621135761198434809027983568208468131678896783360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19915174374783959695360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (27195261460157638518933057133803262141881356219648303346047013412998417148249203501967448962279278672790928329678855830165339 : Int) * 19929098508670067820601 * (8838248529325556528941448803856650708194791456392881328759281697829744870310022514386180474636428621135761198434809027983568208468131678896783360 : Int) = (27195261460157638518933057133803262141881356219648303346047013412998417148249203501967448962279278672790928329678855830165339 : Int) * 8844427985931110970431508166202680026123481070220760519031623966422192512840144437200351951533034818338712266804121619610790839664108651811362651 * (19915174374783959695360 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogP6) / ((1 : Rat) - (q11EdgeS001G007082F00LogY ^ 2))) = N3.frac (27195261460157638518933057133803262141881356219648303346047013412998417148249203501967448962279278672790928329678855830165339) (8838248529325556528941448803856650708194791456392881328759281697829744870310022514386180474636428621135761198434809027983568208468131678896783360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8838248529325556528941448803856650708194791456392881328759281697829744870310022514386180474636428621135761198434809027983568208468131678896783360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4419124264662778264470724401928325354097395728196440664379640848914872435155011257193090237318214310567880599217404513991784104234065839448391680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (27195261460157638518933057133803262141881356219648303346047013412998417148249203501967448962279278672790928329678855830165339 : Int) * (4419124264662778264470724401928325354097395728196440664379640848914872435155011257193090237318214310567880599217404513991784104234065839448391680 : Int) = (27195261460157638518933057133803262141881356219648303346047013412998417148249203501967448962279278672790928329678855830165339 : Int) * 1 * 8838248529325556528941448803856650708194791456392881328759281697829744870310022514386180474636428621135761198434809027983568208468131678896783360 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogP6) / ((1 : Rat) - (q11EdgeS001G007082F00LogY ^ 2)))) = N3.frac (27195261460157638518933057133803262141881356219648303346047013412998417148249203501967448962279278672790928329678855830165339) (4419124264662778264470724401928325354097395728196440664379640848914872435155011257193090237318214310567880599217404513991784104234065839448391680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G007082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G007082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G007082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G007082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1159215717041 : Int) * 68719476736 - (72450982315 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS001G007082F00LogUp - q11EdgeS001G007082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159215717040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (72450982315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1159215717040 : Int) = (1 : Int) * 1099511627776 * (72450982315 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G007082F00LogUp - q11EdgeS001G007082F00LogDown) / q11EdgeS001G007082F00LogDown) = N3.frac (1) (1159215717040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (170860953550011390050833192348930280989110411733177080225578233756813460821647150643652892337111045861992089804281980245139635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4419124264662778264470724401928325354097395728196440664379640848914872435155011257193090237318214310567880599217404513991784104234065839448391680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((9034711004096662489148751905615671136458597653253610576809746750551933191128925917980663951513117037016475238049206450367176 : Int) * 4419124264662778264470724401928325354097395728196440664379640848914872435155011257193090237318214310567880599217404513991784104234065839448391680 - (27195261460157638518933057133803262141881356219648303346047013412998417148249203501967448962279278672790928329678855830165339 : Int) * 170860953550011390050833192348930280989110411733177080225578233756813460821647150643652892337111045861992089804281980245139635) * (340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360 : Int) = (17992784507236451108831918493746529369968394812040435843850569433150827961091607270028066876767184990173713841903152324426091092161470326787619233 : Int) * 170860953550011390050833192348930280989110411733177080225578233756813460821647150643652892337111045861992089804281980245139635 * 4419124264662778264470724401928325354097395728196440664379640848914872435155011257193090237318214310567880599217404513991784104234065839448391680 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogP6) / ((1 : Rat) - (q11EdgeS001G007082F00LogY ^ 2))))) = N3.frac (17992784507236451108831918493746529369968394812040435843850569433150827961091607270028066876767184990173713841903152324426091092161470326787619233) (340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G007082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (32450920904067413937019899268005471445608088595497696986888155495304601431554400139223856761312723342297249425863280065285432436563784564736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((17992784507236451108831918493746529369968394812040435843850569433150827961091607270028066876767184990173713841903152324426091092161470326787619233 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360) * (32450920904067413937019899268005471445608088595497696986888155495304601431554400139223856761312723342297249425863280065285432436563784564736000000000000000000000 : Int) = (69195718640202727167252739726026491067046101278712133612851536715411145373574441940628451251455343266368165862047389346418961855605375030030334907468603554897361 : Int) * 340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogP6) / ((1 : Rat) - (q11EdgeS001G007082F00LogY ^ 2))))) + ((q11EdgeS001G007082F00LogK : Rat) * L2.lo)) = N3.frac (69195718640202727167252739726026491067046101278712133612851536715411145373574441940628451251455343266368165862047389346418961855605375030030334907468603554897361) (32450920904067413937019899268005471445608088595497696986888155495304601431554400139223856761312723342297249425863280065285432436563784564736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (170860953550011390050833192348930280989110411733177080225578233756813460821647150643652892337111045861992089804281980245139635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4419124264662778264470724401928325354097395728196440664379640848914872435155011257193090237318214310567880599217404513991784104234065839448391680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((9034711004096662489148751905615671136458597653253610576809746750551933191128925917980663951513117037016475238049206450367176 : Int) * 4419124264662778264470724401928325354097395728196440664379640848914872435155011257193090237318214310567880599217404513991784104234065839448391680 + (27195261460157638518933057133803262141881356219648303346047013412998417148249203501967448962279278672790928329678855830165339 : Int) * 170860953550011390050833192348930280989110411733177080225578233756813460821647150643652892337111045861992089804281980245139635) * (340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360 : Int) = (17992784507236451113019988758610805701884085610646138213700298290976666676382847335629823117597562329476700982094161240035894054932014124633081439 : Int) * 170860953550011390050833192348930280989110411733177080225578233756813460821647150643652892337111045861992089804281980245139635 * 4419124264662778264470724401928325354097395728196440664379640848914872435155011257193090237318214310567880599217404513991784104234065839448391680 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogP6) / ((1 : Rat) - (q11EdgeS001G007082F00LogY ^ 2))))) = N3.frac (17992784507236451113019988758610805701884085610646138213700298290976666676382847335629823117597562329476700982094161240035894054932014124633081439) (340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159215717040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((17992784507236451113019988758610805701884085610646138213700298290976666676382847335629823117597562329476700982094161240035894054932014124633081439 : Int) * 1159215717040 + (1 : Int) * 340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360) * (340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360 : Int) = (17992784507529987996084258366889137037360058801619066113911134386074917403052830148190443837943992138502181361733206102083928513298011242744432223 : Int) * 340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360 * 1159215717040 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogP6) / ((1 : Rat) - (q11EdgeS001G007082F00LogY ^ 2))))) + ((q11EdgeS001G007082F00LogUp - q11EdgeS001G007082F00LogDown) / q11EdgeS001G007082F00LogDown)) = N3.frac (17992784507529987996084258366889137037360058801619066113911134386074917403052830148190443837943992138502181361733206102083928513298011242744432223) (340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G007082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (32450920904067413937019899268005471445608088595497696986888155495304601431554400139223856761312723342297249425863280065285432436563784564736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((17992784507529987996084258366889137037360058801619066113911134386074917403052830148190443837943992138502181361733206102083928513298011242744432223 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360) * (32450920904067413937019899268005471445608088595497696986888155495304601431554400139223856761312723342297249425863280065285432436563784564736000000000000000000000 : Int) = (69195718640230721026379131859575199929969189478940259511866683291924194235596166633379545353713798042058251403262385806704054957064473975522975890866856920310319 : Int) * 340272568379033926364245778948481052265499471071125931157232345366445177506935866803867948273502501913726806139740147577367376026023069637526159360 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogP6) / ((1 : Rat) - (q11EdgeS001G007082F00LogY ^ 2))))) + ((q11EdgeS001G007082F00LogUp - q11EdgeS001G007082F00LogDown) / q11EdgeS001G007082F00LogDown)) + ((q11EdgeS001G007082F00LogK : Rat) * L2.hi)) = N3.frac (69195718640230721026379131859575199929969189478940259511866683291924194235596166633379545353713798042058251403262385806704054957064473975522975890866856920310319) (32450920904067413937019899268005471445608088595497696986888155495304601431554400139223856761312723342297249425863280065285432436563784564736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (32450920904067413937019899268005471445608088595497696986888155495304601431554400139223856761312723342297249425863280065285432436563784564736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2344509650808 : Int) * 32450920904067413937019899268005471445608088595497696986888155495304601431554400139223856761312723342297249425863280065285432436563784564736000000000000000000000 ≤ (69195718640202727167252739726026491067046101278712133612851536715411145373574441940628451251455343266368165862047389346418961855605375030030334907468603554897361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26285505926360721180204800049347210740700361891053732136939528902182690583561784297225956840467894717682090520496861631284207875458786062550634258817569716699136 rfl
  have hInt114 : (69195718640202727167252739726026491067046101278712133612851536715411145373574441940628451251455343266368165862047389346418961855605375030030334907468603554897361 : Int) * 1099511627776 < ((2344509650808 : Int)+1) * 32450920904067413937019899268005471445608088595497696986888155495304601431554400139223856761312723342297249425863280065285432436563784564736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6165414977706692756815099218658260704907726704443964849948626593121910847992615841997899920844828624615158905366418434001224561104998502185365741182430283300863 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogP6) / ((1 : Rat) - (q11EdgeS001G007082F00LogY ^ 2))))) + ((q11EdgeS001G007082F00LogK : Rat) * L2.lo))) = N3.frac (2344509650808) 1099511627776 := root129_rdn_cert (2344509650808 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (32450920904067413937019899268005471445608088595497696986888155495304601431554400139223856761312723342297249425863280065285432436563784564736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2344509650810 : Int)-1) * 32450920904067413937019899268005471445608088595497696986888155495304601431554400139223856761312723342297249425863280065285432436563784564736000000000000000000000 < (69195718640230721026379131859575199929969189478940259511866683291924194235596166633379545353713798042058251403262385806704054957064473975522975890866856920310319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24614158638084755323407362037024499820737195059563242771147457793009032353696328137149108356642078501367535924774434579000977683753787383197584139289158739820543 rfl
  have hInt118 : (69195718640230721026379131859575199929969189478940259511866683291924194235596166633379545353713798042058251403262385806704054957064473975522975890866856920310319 : Int) * 1099511627776 ≤ (2344509650810 : Int) * 32450920904067413937019899268005471445608088595497696986888155495304601431554400139223856761312723342297249425863280065285432436563784564736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7836762265982658613612537230980971624870893535934454215740697702295569077858072002074748404670644840929713501088845486284454752809997181538415860710841260179456 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogP6) / ((1 : Rat) - (q11EdgeS001G007082F00LogY ^ 2))))) + ((q11EdgeS001G007082F00LogUp - q11EdgeS001G007082F00LogDown) / q11EdgeS001G007082F00LogDown)) + ((q11EdgeS001G007082F00LogK : Rat) * L2.hi))) = N3.frac (2344509650810) 1099511627776 := root129_rup_cert (2344509650810 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G007082F00LogPositive.lo = N3.frac (293063706351) (137438953472) := rfl
  have hBridge121 : q11EdgeS001G007082F00LogPositive.hi = N3.frac (1172254825405) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2344509650808 : Int) * 137438953472 = (293063706351 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogP6) / ((1 : Rat) - (q11EdgeS001G007082F00LogY ^ 2))))) + ((q11EdgeS001G007082F00LogK : Rat) * L2.lo))) = q11EdgeS001G007082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2344509650810 : Int) * 549755813888 = (1172254825405 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082F00LogY * q11EdgeS001G007082F00LogP6) / ((1 : Rat) - (q11EdgeS001G007082F00LogY ^ 2))))) + ((q11EdgeS001G007082F00LogUp - q11EdgeS001G007082F00LogDown) / q11EdgeS001G007082F00LogDown)) + ((q11EdgeS001G007082F00LogK : Rat) * L2.hi))) = q11EdgeS001G007082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G007082F00LogValue : QI := ⟨((293063706351 : Rat) / 137438953472), ((1172254825405 : Rat) / 549755813888)⟩
theorem q11EdgeS001G007082F00LogValue_exact : logI q11EdgeS001G007082F00LogArgument = q11EdgeS001G007082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G007082F00LogArgument q11EdgeS001G007082F00LogK q11EdgeS001G007082F00LogPositive q11EdgeS001G007082F00LogValue q11EdgeS001G007082F00LogK_exact q11EdgeS001G007082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F00LogArgument = N3.frac (211420725016136946132489344954145921580927081) (25066467579220602928519400240028702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25066467579220602928519400240028702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25066467579220602928519400240028702024999999 rfl
  have hInt7 : (0 : Int) * 25066467579220602928519400240028702025000000 < (211420725016136946132489344954145921580927081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211420725016136946132489344954145921580927080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G007082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082F00LogPositive.lo = N3.frac (293063706351) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G007082F00LogPositive.hi = N3.frac (1172254825405) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G007082F00LogValue.lo = N3.frac (293063706351) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G007082F00LogValue.hi = N3.frac (1172254825405) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (293063706351 : Int) * 137438953472 = (293063706351 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G007082F00LogPositive.lo = q11EdgeS001G007082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1172254825405 : Int) * 549755813888 = (1172254825405 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G007082F00LogPositive.hi = q11EdgeS001G007082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G007082F00AtanMagnitude : Rat := ((14534323492577009926509 : Rat) / 417331557950000000000)
def q11EdgeS001G007082F00AtanReduced : Rat := ((417331557950000000000 : Rat) / 14534323492577009926509)
def q11EdgeS001G007082F00AtanRatio : Rat := ((417331557950000000000 : Rat) / 14534323492577009926509)
def q11EdgeS001G007082F00AtanDown : Rat := ((31570846819 : Rat) / 1099511627776)
def q11EdgeS001G007082F00AtanUp : Rat := ((7892711705 : Rat) / 274877906944)
def q11EdgeS001G007082F00AtanIndex : Nat := 0
theorem q11EdgeS001G007082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G007082F00AtanArgument = q11EdgeS001G007082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G007082F00AtanArgument = N3.frac (14534323492577009926509) (417331557950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (0 : Int) * 417331557950000000000 ≤ (14534323492577009926509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14534323492577009926509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G007082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G007082F00AtanMagnitude = N3.frac (14534323492577009926509) (417331557950000000000) := rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14534323492577009926509 : Int) * 417331557950000000000 = (14534323492577009926509 : Int) * 417331557950000000000 := rfl
  have hBridge11 : q11EdgeS001G007082F00AtanArgument = q11EdgeS001G007082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G007082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G007082F00AtanMagnitude = q11EdgeS001G007082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G007082F00AtanMagnitude = N3.frac (14534323492577009926509) (417331557950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (1 : Int) * 417331557950000000000 < (14534323492577009926509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14116991934627009926508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G007082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14534323492577009926509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14534323492577009926509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 417331557950000000000 * (14534323492577009926509 : Int) = (417331557950000000000 : Int) * 1 * (14534323492577009926509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G007082F00AtanMagnitude) = N3.frac (417331557950000000000) (14534323492577009926509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G007082F00AtanReduced = N3.frac (417331557950000000000) (14534323492577009926509) := rfl
  have hInt14 : (14534323492577009926509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14534323492577009926509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (417331557950000000000 : Int) * 14534323492577009926509 = (417331557950000000000 : Int) * 14534323492577009926509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G007082F00AtanMagnitude) = q11EdgeS001G007082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G007082F00AtanIndex_exact : atIdx q11EdgeS001G007082F00AtanReduced = q11EdgeS001G007082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G007082F00AtanReduced = N3.frac (417331557950000000000) (14534323492577009926509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14534323492577009926509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14534323492577009926508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (417331557950000000000 : Int) * 8 < (1 : Int) * 14534323492577009926509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11195671028977009926508 rfl
  have hBridge13 : q11EdgeS001G007082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G007082F00AtanIndex]
theorem q11EdgeS001G007082F00AtanRatio_exact : (q11EdgeS001G007082F00AtanReduced - (q11EdgeS001G007082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G007082F00AtanReduced * ((q11EdgeS001G007082F00AtanIndex : Rat) / 4)) = q11EdgeS001G007082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G007082F00AtanReduced = N3.frac (417331557950000000000) (14534323492577009926509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G007082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G007082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G007082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G007082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14534323492577009926509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14534323492577009926509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((417331557950000000000 : Int) * 1 - (0 : Int) * 14534323492577009926509) * (14534323492577009926509 : Int) = (417331557950000000000 : Int) * 14534323492577009926509 * 1 := rfl
  have hBridge16 : (q11EdgeS001G007082F00AtanReduced - ((q11EdgeS001G007082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (417331557950000000000) (14534323492577009926509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14534323492577009926509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (417331557950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14534323492577009926509 * 1 := rfl
  have hBridge22 : (q11EdgeS001G007082F00AtanReduced * ((q11EdgeS001G007082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G007082F00AtanReduced * ((q11EdgeS001G007082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14534323492577009926509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14534323492577009926509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (417331557950000000000 : Int) * 1 * (14534323492577009926509 : Int) = (417331557950000000000 : Int) * 14534323492577009926509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082F00AtanReduced - ((q11EdgeS001G007082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082F00AtanReduced * ((q11EdgeS001G007082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (417331557950000000000) (14534323492577009926509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G007082F00AtanRatio = N3.frac (417331557950000000000) (14534323492577009926509) := rfl
  have hInt35 : (14534323492577009926509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14534323492577009926509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (417331557950000000000 : Int) * 14534323492577009926509 = (417331557950000000000 : Int) * 14534323492577009926509 := rfl
  have hBridge38 : ((q11EdgeS001G007082F00AtanReduced - ((q11EdgeS001G007082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082F00AtanReduced * ((q11EdgeS001G007082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G007082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G007082F00AtanDown_exact : rdn q11EdgeS001G007082F00AtanRatio = q11EdgeS001G007082F00AtanDown := by
  have hBridge1 : q11EdgeS001G007082F00AtanRatio = N3.frac (417331557950000000000) (14534323492577009926509) := rfl
  have hInt2 : 0 < (14534323492577009926509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31570846819 : Int) * 14534323492577009926509 ≤ (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1956709668341913575129 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 < ((31570846819 : Int)+1) * 14534323492577009926509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12577613824235096351379 rfl
  have hBridge5 : (rdn q11EdgeS001G007082F00AtanRatio) = N3.frac (31570846819) 1099511627776 := root129_rdn_cert (31570846819 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082F00AtanDown = N3.frac (31570846819) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31570846819 : Int) * 1099511627776 = (31570846819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G007082F00AtanRatio) = q11EdgeS001G007082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G007082F00AtanUp_exact : rup q11EdgeS001G007082F00AtanRatio = q11EdgeS001G007082F00AtanUp := by
  have hBridge1 : q11EdgeS001G007082F00AtanRatio = N3.frac (417331557950000000000) (14534323492577009926509) := rfl
  have hInt2 : 0 < (14534323492577009926509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31570846820 : Int)-1) * 14534323492577009926509 < (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1956709668341913575128 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 ≤ (31570846820 : Int) * 14534323492577009926509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12577613824235096351380 rfl
  have hBridge5 : (rup q11EdgeS001G007082F00AtanRatio) = N3.frac (31570846820) 1099511627776 := root129_rup_cert (31570846820 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082F00AtanUp = N3.frac (7892711705) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31570846820 : Int) * 274877906944 = (7892711705 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G007082F00AtanRatio) = q11EdgeS001G007082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G007082F00AtanH0 : Rat := ((8945038074228137286864937524244349179644822546244496853678995360385787983205535586311716576087581566665362890928834200500813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G007082F00AtanH1 : Rat := ((2465845337826404472202728013219693498515593726585306502804472688294103315137866379735234904245703707 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G007082F00AtanH2 : Rat := ((1223704408729793330692851030596063269517582719050243769301524350813816008893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G007082F00AtanH3 : Rat := ((144595942872984578730534663664250301967964320056175 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G007082F00AtanH4 : Rat := ((13289213550441102059999087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G007082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082F00AtanP1 : Rat := ((996718368868762418761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G007082F00AtanP2 : Rat := ((993447506840406345169141144347463124775121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G007082F00AtanP3 : Rat := ((990187378574708507768587554592890778886344477416417264156445081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G007082F00AtanP4 : Rat := ((986937948847419211975999661028500084318568052736698130050778040435339304876820564641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G007082F00AtanP5 : Rat := ((983699182549881757580268444037689849325901383829151321852378918524569071641628270144335062788900911629801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G007082F00AtanP6 : Rat := ((980471044688653105173630551793129417160143729966241027923716406943766557229208786365518037175159696883873835217031831369096561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G007082F00AtanH6_exact : hsum (-q11EdgeS001G007082F00AtanDown ^ 2) 6 0 = q11EdgeS001G007082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G007082F00AtanDown = N3.frac (31570846819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31570846819 : Int) * (31570846819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (996718368868762418761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F00AtanDown ^ 2) = (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) := pow_two q11EdgeS001G007082F00AtanDown
  have hBridge8 : (q11EdgeS001G007082F00AtanDown ^ 2) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F00AtanDown ^ 2)) = N3.frac (-996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G007082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G007082F00AtanH5_exact : hsum (-q11EdgeS001G007082F00AtanDown ^ 2) 5 1 = q11EdgeS001G007082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G007082F00AtanDown = N3.frac (31570846819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31570846819 : Int) * (31570846819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (996718368868762418761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F00AtanDown ^ 2) = (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) := pow_two q11EdgeS001G007082F00AtanDown
  have hBridge8 : (q11EdgeS001G007082F00AtanDown ^ 2) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F00AtanDown ^ 2)) = N3.frac (-996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-996718368868762418761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH6)) = q11EdgeS001G007082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F00AtanDown ^ 2) 5 0 q11EdgeS001G007082F00AtanH6 q11EdgeS001G007082F00AtanH5 q11EdgeS001G007082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_46bfa5a0c8c8ca93 : q11EdgeS001G007082F00AtanH4 = N3.frac (13289213550441102059999087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F00AtanH4_exact : hsum (-q11EdgeS001G007082F00AtanDown ^ 2) 4 2 = q11EdgeS001G007082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G007082F00AtanDown = N3.frac (31570846819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31570846819 : Int) * (31570846819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (996718368868762418761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F00AtanDown ^ 2) = (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) := pow_two q11EdgeS001G007082F00AtanDown
  have hBridge8 : (q11EdgeS001G007082F00AtanDown ^ 2) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F00AtanDown ^ 2)) = N3.frac (-996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F00AtanH4 = N3.frac (13289213550441102059999087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46bfa5a0c8c8ca93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-996718368868762418761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-996718368868762418761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH5) = N3.frac (-996718368868762418761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-996718368868762418761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289213550441102059999087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH5)) = N3.frac (13289213550441102059999087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289213550441102059999087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289213550441102059999087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH5)) = q11EdgeS001G007082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F00AtanDown ^ 2) 4 1 q11EdgeS001G007082F00AtanH5 q11EdgeS001G007082F00AtanH4 q11EdgeS001G007082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_444392395e803162 : q11EdgeS001G007082F00AtanH3 = N3.frac (144595942872984578730534663664250301967964320056175) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F00AtanH3_exact : hsum (-q11EdgeS001G007082F00AtanDown ^ 2) 3 3 = q11EdgeS001G007082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G007082F00AtanDown = N3.frac (31570846819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31570846819 : Int) * (31570846819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (996718368868762418761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F00AtanDown ^ 2) = (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) := pow_two q11EdgeS001G007082F00AtanDown
  have hBridge8 : (q11EdgeS001G007082F00AtanDown ^ 2) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F00AtanDown ^ 2)) = N3.frac (-996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F00AtanH3 = N3.frac (144595942872984578730534663664250301967964320056175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_444392395e803162
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F00AtanH4 = N3.frac (13289213550441102059999087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46bfa5a0c8c8ca93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-996718368868762418761 : Int) * (13289213550441102059999087 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-13245603253544310232876396380245282567571671207 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH4) = N3.frac (-13245603253544310232876396380245282567571671207) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-13245603253544310232876396380245282567571671207 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144595942872984578730534663664250301967964320056175 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH4)) = N3.frac (144595942872984578730534663664250301967964320056175) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144595942872984578730534663664250301967964320056175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144595942872984578730534663664250301967964320056175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH4)) = q11EdgeS001G007082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F00AtanDown ^ 2) 3 2 q11EdgeS001G007082F00AtanH4 q11EdgeS001G007082F00AtanH3 q11EdgeS001G007082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f08b8951fe1fc1b5 : q11EdgeS001G007082F00AtanH2 = N3.frac (1223704408729793330692851030596063269517582719050243769301524350813816008893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F00AtanH2_exact : hsum (-q11EdgeS001G007082F00AtanDown ^ 2) 2 4 = q11EdgeS001G007082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G007082F00AtanDown = N3.frac (31570846819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31570846819 : Int) * (31570846819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (996718368868762418761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F00AtanDown ^ 2) = (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) := pow_two q11EdgeS001G007082F00AtanDown
  have hBridge8 : (q11EdgeS001G007082F00AtanDown ^ 2) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F00AtanDown ^ 2)) = N3.frac (-996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F00AtanH2 = N3.frac (1223704408729793330692851030596063269517582719050243769301524350813816008893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f08b8951fe1fc1b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F00AtanH3 = N3.frac (144595942872984578730534663664250301967964320056175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_444392395e803162
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-996718368868762418761 : Int) * (144595942872984578730534663664250301967964320056175 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-144121432325401941674827483755852390172724296912033735349749336393899175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH3) = N3.frac (-144121432325401941674827483755852390172724296912033735349749336393899175) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-144121432325401941674827483755852390172724296912033735349749336393899175 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223704408729793330692851030596063269517582719050243769301524350813816008893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH3)) = N3.frac (1223704408729793330692851030596063269517582719050243769301524350813816008893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223704408729793330692851030596063269517582719050243769301524350813816008893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223704408729793330692851030596063269517582719050243769301524350813816008893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH3)) = q11EdgeS001G007082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F00AtanDown ^ 2) 2 3 q11EdgeS001G007082F00AtanH3 q11EdgeS001G007082F00AtanH2 q11EdgeS001G007082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1767c175d5de46e2 : q11EdgeS001G007082F00AtanH1 = N3.frac (2465845337826404472202728013219693498515593726585306502804472688294103315137866379735234904245703707) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F00AtanH1_exact : hsum (-q11EdgeS001G007082F00AtanDown ^ 2) 1 5 = q11EdgeS001G007082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G007082F00AtanDown = N3.frac (31570846819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31570846819 : Int) * (31570846819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (996718368868762418761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F00AtanDown ^ 2) = (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) := pow_two q11EdgeS001G007082F00AtanDown
  have hBridge8 : (q11EdgeS001G007082F00AtanDown ^ 2) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F00AtanDown ^ 2)) = N3.frac (-996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F00AtanH1 = N3.frac (2465845337826404472202728013219693498515593726585306502804472688294103315137866379735234904245703707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1767c175d5de46e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F00AtanH2 = N3.frac (1223704408729793330692851030596063269517582719050243769301524350813816008893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f08b8951fe1fc1b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-996718368868762418761 : Int) * (1223704408729793330692851030596063269517582719050243769301524350813816008893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1219688662246672963522057406139193850529996736627446484360368740560468138773455541286306166041573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH2) = N3.frac (-1219688662246672963522057406139193850529996736627446484360368740560468138773455541286306166041573) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1219688662246672963522057406139193850529996736627446484360368740560468138773455541286306166041573 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465845337826404472202728013219693498515593726585306502804472688294103315137866379735234904245703707 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH2)) = N3.frac (2465845337826404472202728013219693498515593726585306502804472688294103315137866379735234904245703707) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465845337826404472202728013219693498515593726585306502804472688294103315137866379735234904245703707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465845337826404472202728013219693498515593726585306502804472688294103315137866379735234904245703707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH2)) = q11EdgeS001G007082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F00AtanDown ^ 2) 1 4 q11EdgeS001G007082F00AtanH2 q11EdgeS001G007082F00AtanH1 q11EdgeS001G007082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8242b56fb86ff74a : q11EdgeS001G007082F00AtanH0 = N3.frac (8945038074228137286864937524244349179644822546244496853678995360385787983205535586311716576087581566665362890928834200500813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F00AtanH0_exact : hsum (-q11EdgeS001G007082F00AtanDown ^ 2) 0 6 = q11EdgeS001G007082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G007082F00AtanDown = N3.frac (31570846819) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31570846819 : Int) * (31570846819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (996718368868762418761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F00AtanDown ^ 2) = (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) := pow_two q11EdgeS001G007082F00AtanDown
  have hBridge8 : (q11EdgeS001G007082F00AtanDown ^ 2) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F00AtanDown ^ 2)) = N3.frac (-996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F00AtanH0 = N3.frac (8945038074228137286864937524244349179644822546244496853678995360385787983205535586311716576087581566665362890928834200500813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8242b56fb86ff74a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F00AtanH1 = N3.frac (2465845337826404472202728013219693498515593726585306502804472688294103315137866379735234904245703707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1767c175d5de46e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-996718368868762418761 : Int) * (2465845337826404472202728013219693498515593726585306502804472688294103315137866379735234904245703707 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2457753343000976292822406746086964907608025908762618279239310027556027082819153080004573028096019260041599956735864047027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH1) = N3.frac (-2457753343000976292822406746086964907608025908762618279239310027556027082819153080004573028096019260041599956735864047027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2457753343000976292822406746086964907608025908762618279239310027556027082819153080004573028096019260041599956735864047027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945038074228137286864937524244349179644822546244496853678995360385787983205535586311716576087581566665362890928834200500813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH1)) = N3.frac (8945038074228137286864937524244349179644822546244496853678995360385787983205535586311716576087581566665362890928834200500813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945038074228137286864937524244349179644822546244496853678995360385787983205535586311716576087581566665362890928834200500813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945038074228137286864937524244349179644822546244496853678995360385787983205535586311716576087581566665362890928834200500813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082F00AtanDown ^ 2)) * q11EdgeS001G007082F00AtanH1)) = q11EdgeS001G007082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F00AtanDown ^ 2) 0 5 q11EdgeS001G007082F00AtanH1 q11EdgeS001G007082F00AtanH0 q11EdgeS001G007082F00AtanH1_exact hBridge33
theorem q11EdgeS001G007082F00AtanP0_exact : (q11EdgeS001G007082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G007082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G007082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c4f9e1c758202087 : q11EdgeS001G007082F00AtanP1 = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F00AtanP1_exact : (q11EdgeS001G007082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G007082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G007082F00AtanP1 = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4f9e1c758202087
  have hBridge2 : q11EdgeS001G007082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082F00AtanDown = N3.frac (31570846819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31570846819 : Int) * (31570846819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (996718368868762418761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F00AtanDown ^ 2) = (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) := pow_two q11EdgeS001G007082F00AtanDown
  have hBridge10 : (q11EdgeS001G007082F00AtanDown ^ 2) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (996718368868762418761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (996718368868762418761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F00AtanP0 * (q11EdgeS001G007082F00AtanDown ^ 2)) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (996718368868762418761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (996718368868762418761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F00AtanP0 * (q11EdgeS001G007082F00AtanDown ^ 2)) = q11EdgeS001G007082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F00AtanDown ^ 2) 0 q11EdgeS001G007082F00AtanP0 q11EdgeS001G007082F00AtanP1 q11EdgeS001G007082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a3e401613b75f440 : q11EdgeS001G007082F00AtanP2 = N3.frac (993447506840406345169141144347463124775121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F00AtanP2_exact : (q11EdgeS001G007082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G007082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G007082F00AtanP2 = N3.frac (993447506840406345169141144347463124775121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a3e401613b75f440
  have hBridge2 : q11EdgeS001G007082F00AtanP1 = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4f9e1c758202087
  have hBridge3 : q11EdgeS001G007082F00AtanDown = N3.frac (31570846819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31570846819 : Int) * (31570846819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (996718368868762418761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F00AtanDown ^ 2) = (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) := pow_two q11EdgeS001G007082F00AtanDown
  have hBridge10 : (q11EdgeS001G007082F00AtanDown ^ 2) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (996718368868762418761 : Int) * (996718368868762418761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (993447506840406345169141144347463124775121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F00AtanP1 * (q11EdgeS001G007082F00AtanDown ^ 2)) = N3.frac (993447506840406345169141144347463124775121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (993447506840406345169141144347463124775121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (993447506840406345169141144347463124775121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F00AtanP1 * (q11EdgeS001G007082F00AtanDown ^ 2)) = q11EdgeS001G007082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F00AtanDown ^ 2) 1 q11EdgeS001G007082F00AtanP1 q11EdgeS001G007082F00AtanP2 q11EdgeS001G007082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1d27c171ceb4bc55 : q11EdgeS001G007082F00AtanP3 = N3.frac (990187378574708507768587554592890778886344477416417264156445081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F00AtanP3_exact : (q11EdgeS001G007082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G007082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G007082F00AtanP3 = N3.frac (990187378574708507768587554592890778886344477416417264156445081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d27c171ceb4bc55
  have hBridge2 : q11EdgeS001G007082F00AtanP2 = N3.frac (993447506840406345169141144347463124775121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a3e401613b75f440
  have hBridge3 : q11EdgeS001G007082F00AtanDown = N3.frac (31570846819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31570846819 : Int) * (31570846819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (996718368868762418761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F00AtanDown ^ 2) = (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) := pow_two q11EdgeS001G007082F00AtanDown
  have hBridge10 : (q11EdgeS001G007082F00AtanDown ^ 2) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (993447506840406345169141144347463124775121 : Int) * (996718368868762418761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (990187378574708507768587554592890778886344477416417264156445081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F00AtanP2 * (q11EdgeS001G007082F00AtanDown ^ 2)) = N3.frac (990187378574708507768587554592890778886344477416417264156445081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (990187378574708507768587554592890778886344477416417264156445081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (990187378574708507768587554592890778886344477416417264156445081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F00AtanP2 * (q11EdgeS001G007082F00AtanDown ^ 2)) = q11EdgeS001G007082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F00AtanDown ^ 2) 2 q11EdgeS001G007082F00AtanP2 q11EdgeS001G007082F00AtanP3 q11EdgeS001G007082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6c6039f95e83c95d : q11EdgeS001G007082F00AtanP4 = N3.frac (986937948847419211975999661028500084318568052736698130050778040435339304876820564641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F00AtanP4_exact : (q11EdgeS001G007082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G007082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G007082F00AtanP4 = N3.frac (986937948847419211975999661028500084318568052736698130050778040435339304876820564641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c6039f95e83c95d
  have hBridge2 : q11EdgeS001G007082F00AtanP3 = N3.frac (990187378574708507768587554592890778886344477416417264156445081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d27c171ceb4bc55
  have hBridge3 : q11EdgeS001G007082F00AtanDown = N3.frac (31570846819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31570846819 : Int) * (31570846819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (996718368868762418761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F00AtanDown ^ 2) = (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) := pow_two q11EdgeS001G007082F00AtanDown
  have hBridge10 : (q11EdgeS001G007082F00AtanDown ^ 2) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (990187378574708507768587554592890778886344477416417264156445081 : Int) * (996718368868762418761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (986937948847419211975999661028500084318568052736698130050778040435339304876820564641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F00AtanP3 * (q11EdgeS001G007082F00AtanDown ^ 2)) = N3.frac (986937948847419211975999661028500084318568052736698130050778040435339304876820564641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (986937948847419211975999661028500084318568052736698130050778040435339304876820564641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (986937948847419211975999661028500084318568052736698130050778040435339304876820564641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F00AtanP3 * (q11EdgeS001G007082F00AtanDown ^ 2)) = q11EdgeS001G007082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F00AtanDown ^ 2) 3 q11EdgeS001G007082F00AtanP3 q11EdgeS001G007082F00AtanP4 q11EdgeS001G007082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ee34a68b03e522c : q11EdgeS001G007082F00AtanP5 = N3.frac (983699182549881757580268444037689849325901383829151321852378918524569071641628270144335062788900911629801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F00AtanP5_exact : (q11EdgeS001G007082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G007082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G007082F00AtanP5 = N3.frac (983699182549881757580268444037689849325901383829151321852378918524569071641628270144335062788900911629801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ee34a68b03e522c
  have hBridge2 : q11EdgeS001G007082F00AtanP4 = N3.frac (986937948847419211975999661028500084318568052736698130050778040435339304876820564641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c6039f95e83c95d
  have hBridge3 : q11EdgeS001G007082F00AtanDown = N3.frac (31570846819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31570846819 : Int) * (31570846819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (996718368868762418761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F00AtanDown ^ 2) = (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) := pow_two q11EdgeS001G007082F00AtanDown
  have hBridge10 : (q11EdgeS001G007082F00AtanDown ^ 2) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (986937948847419211975999661028500084318568052736698130050778040435339304876820564641 : Int) * (996718368868762418761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (983699182549881757580268444037689849325901383829151321852378918524569071641628270144335062788900911629801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F00AtanP4 * (q11EdgeS001G007082F00AtanDown ^ 2)) = N3.frac (983699182549881757580268444037689849325901383829151321852378918524569071641628270144335062788900911629801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (983699182549881757580268444037689849325901383829151321852378918524569071641628270144335062788900911629801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (983699182549881757580268444037689849325901383829151321852378918524569071641628270144335062788900911629801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F00AtanP4 * (q11EdgeS001G007082F00AtanDown ^ 2)) = q11EdgeS001G007082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F00AtanDown ^ 2) 4 q11EdgeS001G007082F00AtanP4 q11EdgeS001G007082F00AtanP5 q11EdgeS001G007082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_612171a0ee370e06 : q11EdgeS001G007082F00AtanP6 = N3.frac (980471044688653105173630551793129417160143729966241027923716406943766557229208786365518037175159696883873835217031831369096561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F00AtanP6_exact : (q11EdgeS001G007082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G007082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G007082F00AtanP6 = N3.frac (980471044688653105173630551793129417160143729966241027923716406943766557229208786365518037175159696883873835217031831369096561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_612171a0ee370e06
  have hBridge2 : q11EdgeS001G007082F00AtanP5 = N3.frac (983699182549881757580268444037689849325901383829151321852378918524569071641628270144335062788900911629801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ee34a68b03e522c
  have hBridge3 : q11EdgeS001G007082F00AtanDown = N3.frac (31570846819) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31570846819 : Int) * (31570846819 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (996718368868762418761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F00AtanDown ^ 2) = (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanDown) := pow_two q11EdgeS001G007082F00AtanDown
  have hBridge10 : (q11EdgeS001G007082F00AtanDown ^ 2) = N3.frac (996718368868762418761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (983699182549881757580268444037689849325901383829151321852378918524569071641628270144335062788900911629801 : Int) * (996718368868762418761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (980471044688653105173630551793129417160143729966241027923716406943766557229208786365518037175159696883873835217031831369096561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F00AtanP5 * (q11EdgeS001G007082F00AtanDown ^ 2)) = N3.frac (980471044688653105173630551793129417160143729966241027923716406943766557229208786365518037175159696883873835217031831369096561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (980471044688653105173630551793129417160143729966241027923716406943766557229208786365518037175159696883873835217031831369096561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (980471044688653105173630551793129417160143729966241027923716406943766557229208786365518037175159696883873835217031831369096561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F00AtanP5 * (q11EdgeS001G007082F00AtanDown ^ 2)) = q11EdgeS001G007082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F00AtanDown ^ 2) 5 q11EdgeS001G007082F00AtanP5 q11EdgeS001G007082F00AtanP6 q11EdgeS001G007082F00AtanP5_exact hBridge19
def q11EdgeS001G007082F00AtanSeries : QI := ⟨((4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501 : Rat) / (45045 * 2 ^ 520)), ((4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G007082F00AtanShifted : QI := ⟨((4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501 : Rat) / (45045 * 2 ^ 520)), ((4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G007082F00AtanPositive : QI := ⟨((4547621759669122046914613767841704040106233456586290616930581929977660043068898538219506918639149928944565523646990973329861796555884321695485352124225916551603268278704593057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4547621759671804144624966841030848018280620999478019994406975268118624475779757479483036544856804608813528104836010850935713436911982576509565102026360854018799417966680155999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G007082F00AtanValue : QI := ⟨((1695546651433 : Rat) / 1099511627776), ((1695546651435 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_89f70e8e471a4da6 : q11EdgeS001G007082F00AtanSeries.lo = N3.frac (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e6b6a1f4558a0f3 : q11EdgeS001G007082F00AtanSeries.hi = N3.frac (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F00AtanSeries_exact : atser q11EdgeS001G007082F00AtanRatio = q11EdgeS001G007082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G007082F00AtanRatio q11EdgeS001G007082F00AtanDown q11EdgeS001G007082F00AtanUp q11EdgeS001G007082F00AtanH0 q11EdgeS001G007082F00AtanP6 q11EdgeS001G007082F00AtanSeries
    q11EdgeS001G007082F00AtanDown_exact q11EdgeS001G007082F00AtanUp_exact q11EdgeS001G007082F00AtanH0_exact q11EdgeS001G007082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F00AtanDown = N3.frac (31570846819) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082F00AtanUp = N3.frac (7892711705) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G007082F00AtanH0 = N3.frac (8945038074228137286864937524244349179644822546244496853678995360385787983205535586311716576087581566665362890928834200500813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8242b56fb86ff74a
  have hBridge7 : q11EdgeS001G007082F00AtanP6 = N3.frac (980471044688653105173630551793129417160143729966241027923716406943766557229208786365518037175159696883873835217031831369096561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_612171a0ee370e06
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (31570846819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31570846819 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G007082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (31570846819 : Int) * (8945038074228137286864937524244349179644822546244496853678995360385787983205535586311716576087581566665362890928834200500813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (282402426831579273943315203319923446676915005433922553889227019120551413162392908588300557208604195969360208462561229174259500307963847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanH0) = N3.frac (282402426831579273943315203319923446676915005433922553889227019120551413162392908588300557208604195969360208462561229174259500307963847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31570846819 : Int) * (980471044688653105173630551793129417160143729966241027923716406943766557229208786365518037175159696883873835217031831369096561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (30954301162330370730865386548759334605805647690787495533812752300818721925178347666914665695238514262183252482958959568000786577750689459 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanP6) = N3.frac (30954301162330370730865386548759334605805647690787495533812752300818721925178347666914665695238514262183252482958959568000786577750689459) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30954301162330370730865386548759334605805647690787495533812752300818721925178347666914665695238514262183252482958959568000786577750689459 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (30954301162330370730865386548759334605805647690787495533812752300818721925178347666914665695238514262183252482958959568000786577750689459 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanP6) / (13 : Rat)) = N3.frac (30954301162330370730865386548759334605805647690787495533812752300818721925178347666914665695238514262183252482958959568000786577750689459) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((282402426831579273943315203319923446676915005433922553889227019120551413162392908588300557208604195969360208462561229174259500307963847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (30954301162330370730865386548759334605805647690787495533812752300818721925178347666914665695238514262183252482958959568000786577750689459 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanH0) - ((q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanP6) / (13 : Rat))) = N3.frac (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((282402426831579273943315203319923446676915005433922553889227019120551413162392908588300557208604195969360208462561229174259500307963847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (30954301162330370730865386548759334605805647690787495533812752300818721925178347666914665695238514262183252482958959568000786577750689459 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4438246609140855151707469337844163698594643598101079123370954893827468459366784650279195223846987811663604472950993316613983177701567037363256477800243862023371 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanH0) + ((q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanP6) / (13 : Rat))) = N3.frac (4438246609140855151707469337844163698594643598101079123370954893827468459366784650279195223846987811663604472950993316613983177701567037363256477800243862023371) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7892711705 : Int) * 1099511627776 - (31570846819 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G007082F00AtanUp - q11EdgeS001G007082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4438246609140855151707469337844163698594643598101079123370954893827468459366784650279195223846987811663604472950993316613983177701567037363256477800243862023371 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanH0) + ((q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G007082F00AtanUp - q11EdgeS001G007082F00AtanDown)) = N3.frac (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G007082F00AtanSeries.lo = N3.frac (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89f70e8e471a4da6
  have hBridge52 : q11EdgeS001G007082F00AtanSeries.hi = N3.frac (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e6b6a1f4558a0f3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanH0) - ((q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanP6) / (13 : Rat))) = q11EdgeS001G007082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanH0) + ((q11EdgeS001G007082F00AtanDown * q11EdgeS001G007082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G007082F00AtanUp - q11EdgeS001G007082F00AtanDown)) = q11EdgeS001G007082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6dde7d7294160caf : q11EdgeS001G007082F00AtanShifted.lo = N3.frac (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_001c6855b6d2be8f : q11EdgeS001G007082F00AtanShifted.hi = N3.frac (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F00AtanShifted_exact : atanS q11EdgeS001G007082F00AtanReduced = q11EdgeS001G007082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G007082F00AtanReduced q11EdgeS001G007082F00AtanRatio q11EdgeS001G007082F00AtanIndex q11EdgeS001G007082F00AtanSeries q11EdgeS001G007082F00AtanShifted
    q11EdgeS001G007082F00AtanIndex_exact q11EdgeS001G007082F00AtanRatio_exact q11EdgeS001G007082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F00AtanSeries.lo = N3.frac (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89f70e8e471a4da6
  have hBridge5 : q11EdgeS001G007082F00AtanSeries.hi = N3.frac (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e6b6a1f4558a0f3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G007082F00AtanSeries.lo) = N3.frac (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G007082F00AtanSeries.hi) = N3.frac (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G007082F00AtanShifted.lo = N3.frac (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6dde7d7294160caf
  have hBridge17 : q11EdgeS001G007082F00AtanShifted.hi = N3.frac (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_001c6855b6d2be8f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G007082F00AtanSeries.lo) = q11EdgeS001G007082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G007082F00AtanSeries.hi) = q11EdgeS001G007082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G007082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d2b33fbae4712c19 : q11EdgeS001G007082F00AtanPositive.lo = N3.frac (4547621759669122046914613767841704040106233456586290616930581929977660043068898538219506918639149928944565523646990973329861796555884321695485352124225916551603268278704593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f683c9284b8fb5f2 : q11EdgeS001G007082F00AtanPositive.hi = N3.frac (4547621759671804144624966841030848018280620999478019994406975268118624475779757479483036544856804608813528104836010850935713436911982576509565102026360854018799417966680155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F00AtanPositive_exact : atanP q11EdgeS001G007082F00AtanMagnitude = q11EdgeS001G007082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G007082F00AtanMagnitude q11EdgeS001G007082F00AtanReduced q11EdgeS001G007082F00AtanShifted q11EdgeS001G007082F00AtanPositive
    q11EdgeS001G007082F00AtanReduced_exact q11EdgeS001G007082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F00AtanMagnitude = N3.frac (14534323492577009926509) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (1 : Int) * 417331557950000000000 < (14534323492577009926509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14116991934627009926508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G007082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G007082F00AtanShifted.lo = N3.frac (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6dde7d7294160caf
  have hBridge24 : q11EdgeS001G007082F00AtanShifted.hi = N3.frac (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_001c6855b6d2be8f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4438246609281474315156453207906747745810676774343524726707298519317919184613109520254331566205307000076099468791887720726346939029892491427730018611865703001291 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4547621759669122046914613767841704040106233456586290616930581929977660043068898538219506918639149928944565523646990973329861796555884321695485352124225916551603268278704593057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082F00AtanShifted.hi) = N3.frac (4547621759669122046914613767841704040106233456586290616930581929977660043068898538219506918639149928944565523646990973329861796555884321695485352124225916551603268278704593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4438246609140855151492956030789214229429746469318176934552721755330311115317462276834521480905501862331885839682990412777053237994661447557011026816431584072501 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4547621759671804144624966841030848018280620999478019994406975268118624475779757479483036544856804608813528104836010850935713436911982576509565102026360854018799417966680155999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082F00AtanShifted.lo) = N3.frac (4547621759671804144624966841030848018280620999478019994406975268118624475779757479483036544856804608813528104836010850935713436911982576509565102026360854018799417966680155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G007082F00AtanPositive.lo = N3.frac (4547621759669122046914613767841704040106233456586290616930581929977660043068898538219506918639149928944565523646990973329861796555884321695485352124225916551603268278704593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2b33fbae4712c19
  have hBridge46 : q11EdgeS001G007082F00AtanPositive.hi = N3.frac (4547621759671804144624966841030848018280620999478019994406975268118624475779757479483036544856804608813528104836010850935713436911982576509565102026360854018799417966680155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f683c9284b8fb5f2
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4547621759669122046914613767841704040106233456586290616930581929977660043068898538219506918639149928944565523646990973329861796555884321695485352124225916551603268278704593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4547621759669122046914613767841704040106233456586290616930581929977660043068898538219506918639149928944565523646990973329861796555884321695485352124225916551603268278704593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082F00AtanShifted.hi) = q11EdgeS001G007082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4547621759671804144624966841030848018280620999478019994406975268118624475779757479483036544856804608813528104836010850935713436911982576509565102026360854018799417966680155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4547621759671804144624966841030848018280620999478019994406975268118624475779757479483036544856804608813528104836010850935713436911982576509565102026360854018799417966680155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082F00AtanShifted.lo) = q11EdgeS001G007082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G007082F00AtanValue_exact : atanI q11EdgeS001G007082F00AtanArgument = q11EdgeS001G007082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G007082F00AtanArgument q11EdgeS001G007082F00AtanMagnitude q11EdgeS001G007082F00AtanPositive q11EdgeS001G007082F00AtanValue
    q11EdgeS001G007082F00AtanMagnitude_exact q11EdgeS001G007082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F00AtanArgument = N3.frac (14534323492577009926509) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (0 : Int) * 417331557950000000000 ≤ (14534323492577009926509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14534323492577009926509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G007082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082F00AtanPositive.lo = N3.frac (4547621759669122046914613767841704040106233456586290616930581929977660043068898538219506918639149928944565523646990973329861796555884321695485352124225916551603268278704593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2b33fbae4712c19
  have hBridge10 : q11EdgeS001G007082F00AtanPositive.hi = N3.frac (4547621759671804144624966841030848018280620999478019994406975268118624475779757479483036544856804608813528104836010850935713436911982576509565102026360854018799417966680155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f683c9284b8fb5f2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1695546651433 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4547621759669122046914613767841704040106233456586290616930581929977660043068898538219506918639149928944565523646990973329861796555884321695485352124225916551603268278704593057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2226293828135837471066079375821017953452822977814868915551899275265214824187034451620050181838717367711540662398918108785433413083147208261110739057244780480112748749737951232 rfl
  have hInt13 : (4547621759669122046914613767841704040106233456586290616930581929977660043068898538219506918639149928944565523646990973329861796555884321695485352124225916551603268278704593057 : Int) * 1099511627776 < ((1695546651433 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 722703770517796739628803222050966122779149841465328153293597918252592112993936854874287844337689687465693151331600759186770413339040942340632931448024057919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G007082F00AtanPositive.lo) = N3.frac (1695546651433) 1099511627776 := root129_rdn_cert (1695546651433 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1695546651435 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4547621759671804144624966841030848018280620999478019994406975268118624475779757479483036544856804608813528104836010850935713436911982576509565102026360854018799417966680155999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2226293848846793330250955752498097953963236115283062079720591238184342746793496650900055287449536336108110013098626071506554025482613116034728860708785088185878453218101428223 rfl
  have hInt17 : (4547621759671804144624966841030848018280620999478019994406975268118624475779757479483036544856804608813528104836010850935713436911982576509565102026360854018799417966680155999 : Int) * 1099511627776 ≤ (1695546651435 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 722703749806840880443926845373886122268736703997134989124905955333464190387474655594282738726870719069123800631892796465649800939575034567014809796483750214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G007082F00AtanPositive.hi) = N3.frac (1695546651435) 1099511627776 := root129_rup_cert (1695546651435 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G007082F00AtanValue.lo = N3.frac (1695546651433) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G007082F00AtanValue.hi = N3.frac (1695546651435) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695546651433 : Int) * 1099511627776 = (1695546651433 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G007082F00AtanPositive.lo) = q11EdgeS001G007082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695546651435 : Int) * 1099511627776 = (1695546651435 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G007082F00AtanPositive.hi) = q11EdgeS001G007082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G007082F00 : EV := ⟨⟨((352507363201 : Rat) / 1099511627776), ((352507363205 : Rat) / 1099511627776)⟩, ⟨((293063706351 : Rat) / 274877906944), ((1172254825405 : Rat) / 1099511627776)⟩, ⟨((1695546651433 : Rat) / 1099511627776), ((1695546651435 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G007082F00AtU_exact : edge q11EdgeS001G007082F00U q11EdgeS001G007082Y = q11EdgeS001G007082F00 := by
  refine q11Edge082_exact q11EdgeS001G007082F00U q11EdgeS001G007082Y q11EdgeS001G007082F00LogArgument q11EdgeS001G007082F00AtanArgument q11EdgeS001G007082F00LogValue q11EdgeS001G007082F00AtanValue q11EdgeS001G007082F00
    q11EdgeS001G007082F00LogArgument_exact q11EdgeS001G007082F00AtanArgument_exact q11EdgeS001G007082F00LogValue_exact q11EdgeS001G007082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F00U = N3.frac (14534323492577009926509) (5006642345846226205000) := rfl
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
  have hInt18 : (0 : Int) * 5006642345846226205000 ≤ (14534323492577009926509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14534323492577009926509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G007082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001328469169245241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001328469169245240 rfl
  have hInt22 : (0 : Int) * 1001328469169245241 ≤ (83466311590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83466311590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G007082F00LogValue.lo = N3.frac (293063706351) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G007082F00LogValue.hi = N3.frac (1172254825405) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (293063706351 : Int) * (274877906944 : Int) = (293063706351 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F00LogValue.lo) = N3.frac (293063706351) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1172254825405 : Int) * (1099511627776 : Int) = (1172254825405 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F00LogValue.hi) = N3.frac (1172254825405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G007082F00AtanValue.lo = N3.frac (1695546651433) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G007082F00AtanValue.hi = N3.frac (1695546651435) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((293063706351 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (18185799407 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F00LogValue.lo) - (1 : Rat)) = N3.frac (18185799407) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1376215368843408831711564267520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14534323492577009926509 : Int) * (18185799407 : Int) * (1376215368843408831711564267520000 : Int) = (264318291552453156023340485780163 : Int) * 5006642345846226205000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F00LogValue.lo) - (1 : Rat))) = N3.frac (264318291552453156023340485780163) (1376215368843408831711564267520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83466311590000000 : Int) * (1695546651433 : Int) * (8601346055271305198197276672 : Int) = (1105633008780374203191171875 : Int) * 1001328469169245241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G007082Y * q11EdgeS001G007082F00AtanValue.lo) = N3.frac (1105633008780374203191171875) (8601346055271305198197276672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1376215368843408831711564267520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1376215368843408831711564267520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((264318291552453156023340485780163 : Int) * 8601346055271305198197276672 + (1105633008780374203191171875 : Int) * 1376215368843408831711564267520000) * (1376215368843408831711564267520000 : Int) = (441219572957313028533927985780163 : Int) * 1376215368843408831711564267520000 * 8601346055271305198197276672 := rfl
  have hBridge57 : ((q11EdgeS001G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F00AtanValue.lo)) = N3.frac (441219572957313028533927985780163) (1376215368843408831711564267520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1172254825405 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (72743197629 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F00LogValue.hi) - (1 : Rat)) = N3.frac (72743197629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5504861475373635326846257070080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14534323492577009926509 : Int) * (72743197629 : Int) * (5504861475373635326846257070080000 : Int) = (1057273166224346947585938953047161 : Int) * 5006642345846226205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F00LogValue.hi) - (1 : Rat))) = N3.frac (1057273166224346947585938953047161) (5504861475373635326846257070080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (83466311590000000 : Int) * (1695546651435 : Int) * (8601346055271305198197276672 : Int) = (1105633008781678364309765625 : Int) * 1001328469169245241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G007082Y * q11EdgeS001G007082F00AtanValue.hi) = N3.frac (1105633008781678364309765625) (8601346055271305198197276672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5504861475373635326846257070080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5504861475373635326846257070080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1057273166224346947585938953047161 : Int) * 8601346055271305198197276672 + (1105633008781678364309765625 : Int) * 5504861475373635326846257070080000) * (5504861475373635326846257070080000 : Int) = (1764878291844621100744188953047161 : Int) * 5504861475373635326846257070080000 * 8601346055271305198197276672 := rfl
  have hBridge77 : ((q11EdgeS001G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F00AtanValue.hi)) = N3.frac (1764878291844621100744188953047161) (5504861475373635326846257070080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1376215368843408831711564267520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (352507363201 : Int) * 1376215368843408831711564267520000 ≤ (441219572957313028533927985780163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1245141831432022765781833889087488 rfl
  have hInt80 : (441219572957313028533927985780163 : Int) * 1099511627776 < ((352507363201 : Int)+1) * 1376215368843408831711564267520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131073537411386065929730378432511 rfl
  have hBridge81 : (rdn ((q11EdgeS001G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F00AtanValue.lo))) = N3.frac (352507363201) 1099511627776 := root129_rdn_cert (352507363201 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5504861475373635326846257070080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((352507363205 : Int)-1) * 5504861475373635326846257070080000 < (1764878291844621100744188953047161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5364362382761287867157785069223935 rfl
  have hInt84 : (1764878291844621100744188953047161 : Int) * 1099511627776 ≤ (352507363205 : Int) * 5504861475373635326846257070080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140499092612347459688472000856064 rfl
  have hBridge85 : (rup ((q11EdgeS001G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F00AtanValue.hi))) = N3.frac (352507363205) 1099511627776 := root129_rup_cert (352507363205 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G007082F00.g.lo = N3.frac (352507363201) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (352507363201 : Int) * 1099511627776 = (352507363201 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F00AtanValue.lo))) = q11EdgeS001G007082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G007082F00.g.hi = N3.frac (352507363205) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (352507363205 : Int) * 1099511627776 = (352507363205 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F00AtanValue.hi))) = q11EdgeS001G007082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G007082F00.l.lo = N3.frac (293063706351) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (293063706351 : Int) * 274877906944 = (293063706351 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F00LogValue.lo) = q11EdgeS001G007082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G007082F00.l.hi = N3.frac (1172254825405) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1172254825405 : Int) * 1099511627776 = (1172254825405 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F00LogValue.hi) = q11EdgeS001G007082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G007082F00.a.lo = N3.frac (1695546651433) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1695546651433 : Int) * 1099511627776 = (1695546651433 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G007082F00AtanValue.lo = q11EdgeS001G007082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G007082F00.a.hi = N3.frac (1695546651435) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1695546651435 : Int) * 1099511627776 = (1695546651435 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G007082F00AtanValue.hi = q11EdgeS001G007082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G007082F00_exact : edge (q11EdgeS001G007082X + frequencyEdge 0) q11EdgeS001G007082Y = q11EdgeS001G007082F00 := by
  rw [q11EdgeS001G007082F00U_exact]
  exact q11EdgeS001G007082F00AtU_exact

end Li2Lean.P0.Q11Data
end
