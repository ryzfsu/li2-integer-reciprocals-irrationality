/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G022.Coordinates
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
def q11EdgeS002G022082F02U : Rat := ((24604915610964351279589 : Rat) / 5031030560458060805000)
def q11EdgeS002G022082F02LogArgument : Rat := ((606215509033167819143798194359024941648008921 : Rat) / 25311268500262949416796221301077248025000000)
def q11EdgeS002G022082F02AtanArgument : Rat := ((24604915610964351279589 : Rat) / 902018187450000000000)
theorem q11EdgeS002G022082F02U_exact : q11EdgeS002G022082X + frequencyEdge 2 = q11EdgeS002G022082F02U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027339209819199267089 : Int) * 2 + (5 : Int) * 5031030560458060805000) * (5031030560458060805000 : Int) = (24604915610964351279589 : Int) * 5031030560458060805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G022082X + frequencyEdge 2) = N3.frac (24604915610964351279589) (5031030560458060805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G022082F02U = N3.frac (24604915610964351279589) (5031030560458060805000) := rfl
  have hInt9 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24604915610964351279589 : Int) * 5031030560458060805000 = (24604915610964351279589 : Int) * 5031030560458060805000 := rfl
  have hBridge12 : (q11EdgeS002G022082X + frequencyEdge 2) = q11EdgeS002G022082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G022082F02LogArgument_exact : q11EdgeS002G022082F02U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082F02LogArgument := by
  have hBridge1 : q11EdgeS002G022082F02U = N3.frac (24604915610964351279589) (5031030560458060805000) := rfl
  have hInt2 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24604915610964351279589 : Int) * (24604915610964351279589 : Int) * (25311268500262949416796221301077248025000000 : Int) = (605401872222677235806295694359024941648008921 : Int) * 5031030560458060805000 * 5031030560458060805000 := rfl
  have hBridge6 : (q11EdgeS002G022082F02U * q11EdgeS002G022082F02U) = N3.frac (605401872222677235806295694359024941648008921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F02U ^ 2) = (q11EdgeS002G022082F02U * q11EdgeS002G022082F02U) := pow_two q11EdgeS002G022082F02U
  have hBridge8 : (q11EdgeS002G022082F02U ^ 2) = N3.frac (605401872222677235806295694359024941648008921) (25311268500262949416796221301077248025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt10 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180403637490000000 : Int) * (180403637490000000 : Int) * (1012450740010517976671848852043089921 : Int) = (32545472419623333500100000000000000 : Int) * 1006206112091612161 * 1006206112091612161 := rfl
  have hBridge14 : (q11EdgeS002G022082Y * q11EdgeS002G022082Y) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G022082Y ^ 2) = (q11EdgeS002G022082Y * q11EdgeS002G022082Y) := pow_two q11EdgeS002G022082Y
  have hBridge16 : (q11EdgeS002G022082Y ^ 2) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := hBridge15.trans hBridge14
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((605401872222677235806295694359024941648008921 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 25311268500262949416796221301077248025000000) * (25311268500262949416796221301077248025000000 : Int) = (606215509033167819143798194359024941648008921 : Int) * 25311268500262949416796221301077248025000000 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082F02U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (606215509033167819143798194359024941648008921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082F02LogArgument = N3.frac (606215509033167819143798194359024941648008921) (25311268500262949416796221301077248025000000) := rfl
  have hInt23 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (606215509033167819143798194359024941648008921 : Int) * 25311268500262949416796221301077248025000000 = (606215509033167819143798194359024941648008921 : Int) * 25311268500262949416796221301077248025000000 := rfl
  have hBridge26 : ((q11EdgeS002G022082F02U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082F02AtanArgument_exact : q11EdgeS002G022082F02U / q11EdgeS002G022082Y = q11EdgeS002G022082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G022082F02U = N3.frac (24604915610964351279589) (5031030560458060805000) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24604915610964351279589 : Int) * 1006206112091612161 * (902018187450000000000 : Int) = (24604915610964351279589 : Int) * 5031030560458060805000 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082F02U / q11EdgeS002G022082Y) = N3.frac (24604915610964351279589) (902018187450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082F02AtanArgument = N3.frac (24604915610964351279589) (902018187450000000000) := rfl
  have hInt10 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24604915610964351279589 : Int) * 902018187450000000000 = (24604915610964351279589 : Int) * 902018187450000000000 := rfl
  have hBridge13 : (q11EdgeS002G022082F02U / q11EdgeS002G022082Y) = q11EdgeS002G022082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082F02LogK : Int := 5
def q11EdgeS002G022082F02LogDown : Rat := ((822930161907 : Rat) / 1099511627776)
def q11EdgeS002G022082F02LogUp : Rat := ((205732540477 : Rat) / 274877906944)
def q11EdgeS002G022082F02LogY : Rat := ((-276581465869 : Rat) / 1922441789683)
theorem q11EdgeS002G022082F02LogK_exact : logRed q11EdgeS002G022082F02LogArgument = q11EdgeS002G022082F02LogK := by
  have hBridge1 : q11EdgeS002G022082F02LogArgument = N3.frac (606215509033167819143798194359024941648008921) (25311268500262949416796221301077248025000000) := rfl
  have hInt2 : (25311268500262949416796221301077248025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5304559576718301718085542284103278555970519 : Int) * 606215509033167819143798194359024941648008921 + (127046429299410407417256647041013470942594925 : Int) * 25311268500262949416796221301077248025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082F02LogArgument.num = (606215509033167819143798194359024941648008921 : Int) ∧ q11EdgeS002G022082F02LogArgument.den = (25311268500262949416796221301077248025000000 : Nat) := N3.canonical hInt2 (-5304559576718301718085542284103278555970519) (127046429299410407417256647041013470942594925) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 606215509033167819143798194359024941648008921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (606215509033167819143798194359024941648008921 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 606215509033167819143798194359024941648008921 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25311268500262949416796221301077248025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25311268500262949416796221301077248025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25311268500262949416796221301077248025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (404980296004207190668739540817235968400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (606215509033167819143798194359024941648008921 : Int) * 1 * (404980296004207190668739540817235968400000000 : Int) = (606215509033167819143798194359024941648008921 : Int) * 25311268500262949416796221301077248025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G022082F02LogArgument / pow2z (4 : Int)) = N3.frac (606215509033167819143798194359024941648008921) (404980296004207190668739540817235968400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (404980296004207190668739540817235968400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404980296004207190668739540817235968399999999 rfl
  have hInt41 : (4 : Int) * 404980296004207190668739540817235968400000000 < (606215509033167819143798194359024941648008921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198725343082674694756436419808130951344026762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G022082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G022082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 606215509033167819143798194359024941648008921 : Int) - (Nat.log2 25311268500262949416796221301077248025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G022082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G022082F02LogDown_exact : rdn (q11EdgeS002G022082F02LogArgument / pow2z q11EdgeS002G022082F02LogK) = q11EdgeS002G022082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G022082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G022082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F02LogArgument = N3.frac (606215509033167819143798194359024941648008921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (809960592008414381337479081634471936800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (606215509033167819143798194359024941648008921 : Int) * 1 * (809960592008414381337479081634471936800000000 : Int) = (606215509033167819143798194359024941648008921 : Int) * 25311268500262949416796221301077248025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F02LogArgument / pow2z q11EdgeS002G022082F02LogK) = N3.frac (606215509033167819143798194359024941648008921) (809960592008414381337479081634471936800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (809960592008414381337479081634471936800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (822930161907 : Int) * 809960592008414381337479081634471936800000000 ≤ (606215509033167819143798194359024941648008921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340763660178627438259473404313833280479389696 rfl
  have hInt18 : (606215509033167819143798194359024941648008921 : Int) * 1099511627776 < ((822930161907 : Int)+1) * 809960592008414381337479081634471936800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469196931829786943078005677320638656320610303 rfl
  have hBridge19 : (rdn (q11EdgeS002G022082F02LogArgument / pow2z q11EdgeS002G022082F02LogK)) = N3.frac (822930161907) 1099511627776 := root129_rdn_cert (822930161907 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082F02LogDown = N3.frac (822930161907) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822930161907 : Int) * 1099511627776 = (822930161907 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G022082F02LogArgument / pow2z q11EdgeS002G022082F02LogK)) = q11EdgeS002G022082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082F02LogUp_exact : rup (q11EdgeS002G022082F02LogArgument / pow2z q11EdgeS002G022082F02LogK) = q11EdgeS002G022082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G022082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G022082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F02LogArgument = N3.frac (606215509033167819143798194359024941648008921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (809960592008414381337479081634471936800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (606215509033167819143798194359024941648008921 : Int) * 1 * (809960592008414381337479081634471936800000000 : Int) = (606215509033167819143798194359024941648008921 : Int) * 25311268500262949416796221301077248025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F02LogArgument / pow2z q11EdgeS002G022082F02LogK) = N3.frac (606215509033167819143798194359024941648008921) (809960592008414381337479081634471936800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (809960592008414381337479081634471936800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((822930161908 : Int)-1) * 809960592008414381337479081634471936800000000 < (606215509033167819143798194359024941648008921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340763660178627438259473404313833280479389695 rfl
  have hInt18 : (606215509033167819143798194359024941648008921 : Int) * 1099511627776 ≤ (822930161908 : Int) * 809960592008414381337479081634471936800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 469196931829786943078005677320638656320610304 rfl
  have hBridge19 : (rup (q11EdgeS002G022082F02LogArgument / pow2z q11EdgeS002G022082F02LogK)) = N3.frac (822930161908) 1099511627776 := root129_rup_cert (822930161908 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082F02LogUp = N3.frac (205732540477) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822930161908 : Int) * 274877906944 = (205732540477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G022082F02LogArgument / pow2z q11EdgeS002G022082F02LogK)) = q11EdgeS002G022082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082F02LogY_exact : logCoordinate q11EdgeS002G022082F02LogDown = q11EdgeS002G022082F02LogY := by
  have hBridge1 : q11EdgeS002G022082F02LogDown = N3.frac (822930161907) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((822930161907 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-276581465869 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082F02LogDown - (1 : Rat)) = N3.frac (-276581465869) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((822930161907 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1922441789683 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082F02LogDown + (1 : Rat)) = N3.frac (1922441789683) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-276581465869 : Int) * 1099511627776 * (1922441789683 : Int) = (-276581465869 : Int) * 1099511627776 * (1922441789683 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082F02LogDown - (1 : Rat)) / (q11EdgeS002G022082F02LogDown + (1 : Rat))) = N3.frac (-276581465869) (1922441789683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082F02LogDown = ((q11EdgeS002G022082F02LogDown - (1 : Rat)) / (q11EdgeS002G022082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082F02LogDown = N3.frac (-276581465869) (1922441789683) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082F02LogY = N3.frac (-276581465869) (1922441789683) := rfl
  have hInt23 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-276581465869 : Int) * 1922441789683 = (-276581465869 : Int) * 1922441789683 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082F02LogDown = q11EdgeS002G022082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082F02LogH0 : Rat := ((2405796379299639707665616390370927822651340820312939033190004819230969407892307926030381978051662599895028343754171832030247372 : Rat) / 2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785)
def q11EdgeS002G022082F02LogH1 : Rat := ((218196589860140088897104696094051567863268513222494035017080613523704321258787205466754462631769292867 : Rat) / 646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065)
def q11EdgeS002G022082F02LogH2 : Rat := ((35508301650753376229336762970328416405745189525358247248862839515465051165792 : Rat) / 174913137505686435347193533816006595596571985442785734002941660196926208835585)
def q11EdgeS002G022082F02LogH3 : Rat := ((1374359878613754129868391157605513861326630236503135 : Rat) / 9465553808713757654159456203524810391183972396670853)
def q11EdgeS002G022082F02LogH4 : Rat := ((41342082547275539364971828 : Rat) / 365882461037238024518808411)
def q11EdgeS002G022082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082F02LogP1 : Rat := ((76497307262244811925161 : Rat) / 3695782434719576005240489)
def q11EdgeS002G022082F02LogP2 : Rat := ((5851838018374292842764945464517065035064875921 : Rat) / 13658807804781757076709172010858312252790724959121)
def q11EdgeS002G022082F02LogP3 : Rat := ((447649850940464081045966028764144512199168215539013910546751602948281 : Rat) / 50479981964123069364269418128717632206802881801669764503013466146299050169)
def q11EdgeS002G022082F02LogP4 : Rat := ((34244008193290770498454503346060326552305634444552881684296026777470186053729253355125598241 : Rat) / 186563030647967041736986074727564646525055743515977113680268457960916704151796752861960907121092641)
def q11EdgeS002G022082F02LogP5 : Rat := ((2619574416652992899300027609520763587999100377386926760542763744436919288132849618053981603140675142254331045241801 : Rat) / 689496371636806510981721025023012402520098633608051653685252855172115658140266278063354065593983288805860204438323653141449)
def q11EdgeS002G022082F02LogP6 : Rat := ((200390389047019710505701759500363311528455988255128702662454271219706441206536102722766549774068269345841267083608254503934716691560854961 : Rat) / 2548228579098190375873297492417303087227965267293663079301905412083695607053852565119108955260269167224051382699118947326720849436563588351578928561)
theorem q11EdgeS002G022082F02LogH6_exact : hsum (q11EdgeS002G022082F02LogY ^ 2) 6 0 = q11EdgeS002G022082F02LogH6 := by
  have hBridge1 : q11EdgeS002G022082F02LogY = N3.frac (-276581465869) (1922441789683) := rfl
  have hInt2 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276581465869 : Int) * (-276581465869 : Int) * (3695782434719576005240489 : Int) = (76497307262244811925161 : Int) * 1922441789683 * 1922441789683 := rfl
  have hBridge6 : (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) = N3.frac (76497307262244811925161) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F02LogY ^ 2) = (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) := pow_two q11EdgeS002G022082F02LogY
  have hBridge8 : (q11EdgeS002G022082F02LogY ^ 2) = N3.frac (76497307262244811925161) (3695782434719576005240489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082F02LogH5_exact : hsum (q11EdgeS002G022082F02LogY ^ 2) 5 1 = q11EdgeS002G022082F02LogH5 := by
  have hBridge1 : q11EdgeS002G022082F02LogY = N3.frac (-276581465869) (1922441789683) := rfl
  have hInt2 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276581465869 : Int) * (-276581465869 : Int) * (3695782434719576005240489 : Int) = (76497307262244811925161 : Int) * 1922441789683 * 1922441789683 := rfl
  have hBridge6 : (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) = N3.frac (76497307262244811925161) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F02LogY ^ 2) = (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) := pow_two q11EdgeS002G022082F02LogY
  have hBridge8 : (q11EdgeS002G022082F02LogY ^ 2) = N3.frac (76497307262244811925161) (3695782434719576005240489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76497307262244811925161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3695782434719576005240489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH6)) = q11EdgeS002G022082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F02LogY ^ 2) 5 0 q11EdgeS002G022082F02LogH6 q11EdgeS002G022082F02LogH5 q11EdgeS002G022082F02LogH6_exact hBridge32
theorem q11EdgeS002G022082F02LogH4_exact : hsum (q11EdgeS002G022082F02LogY ^ 2) 4 2 = q11EdgeS002G022082F02LogH4 := by
  have hBridge1 : q11EdgeS002G022082F02LogY = N3.frac (-276581465869) (1922441789683) := rfl
  have hInt2 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276581465869 : Int) * (-276581465869 : Int) * (3695782434719576005240489 : Int) = (76497307262244811925161 : Int) * 1922441789683 * 1922441789683 := rfl
  have hBridge6 : (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) = N3.frac (76497307262244811925161) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F02LogY ^ 2) = (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) := pow_two q11EdgeS002G022082F02LogY
  have hBridge8 : (q11EdgeS002G022082F02LogY ^ 2) = N3.frac (76497307262244811925161) (3695782434719576005240489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F02LogH4 = N3.frac (41342082547275539364971828) (365882461037238024518808411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40653606781915336057645379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76497307262244811925161 : Int) * (1 : Int) * (40653606781915336057645379 : Int) = (76497307262244811925161 : Int) * 3695782434719576005240489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH5) = N3.frac (76497307262244811925161) (40653606781915336057645379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40653606781915336057645379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (365882461037238024518808411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40653606781915336057645379 + (76497307262244811925161 : Int) * 9) * (365882461037238024518808411 : Int) = (41342082547275539364971828 : Int) * 9 * 40653606781915336057645379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH5)) = N3.frac (41342082547275539364971828) (365882461037238024518808411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (365882461037238024518808411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365882461037238024518808411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41342082547275539364971828 : Int) * 365882461037238024518808411 = (41342082547275539364971828 : Int) * 365882461037238024518808411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH5)) = q11EdgeS002G022082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F02LogY ^ 2) 4 1 q11EdgeS002G022082F02LogH5 q11EdgeS002G022082F02LogH4 q11EdgeS002G022082F02LogH5_exact hBridge32
theorem q11EdgeS002G022082F02LogH3_exact : hsum (q11EdgeS002G022082F02LogY ^ 2) 3 3 = q11EdgeS002G022082F02LogH3 := by
  have hBridge1 : q11EdgeS002G022082F02LogY = N3.frac (-276581465869) (1922441789683) := rfl
  have hInt2 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276581465869 : Int) * (-276581465869 : Int) * (3695782434719576005240489 : Int) = (76497307262244811925161 : Int) * 1922441789683 * 1922441789683 := rfl
  have hBridge6 : (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) = N3.frac (76497307262244811925161) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F02LogY ^ 2) = (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) := pow_two q11EdgeS002G022082F02LogY
  have hBridge8 : (q11EdgeS002G022082F02LogY ^ 2) = N3.frac (76497307262244811925161) (3695782434719576005240489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F02LogH3 = N3.frac (1374359878613754129868391157605513861326630236503135) (9465553808713757654159456203524810391183972396670853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F02LogH4 = N3.frac (41342082547275539364971828) (365882461037238024518808411) := rfl
  have hInt19 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365882461037238024518808411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1352221972673393950594208029074972913026281770952979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76497307262244811925161 : Int) * (41342082547275539364971828 : Int) * (1352221972673393950594208029074972913026281770952979 : Int) = (3162557991480025610597589790077278328621209364308 : Int) * 3695782434719576005240489 * 365882461037238024518808411 := rfl
  have hBridge23 : ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH4) = N3.frac (3162557991480025610597589790077278328621209364308) (1352221972673393950594208029074972913026281770952979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1352221972673393950594208029074972913026281770952979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9465553808713757654159456203524810391183972396670853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1352221972673393950594208029074972913026281770952979 + (3162557991480025610597589790077278328621209364308 : Int) * 7) * (9465553808713757654159456203524810391183972396670853 : Int) = (1374359878613754129868391157605513861326630236503135 : Int) * 7 * 1352221972673393950594208029074972913026281770952979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH4)) = N3.frac (1374359878613754129868391157605513861326630236503135) (9465553808713757654159456203524810391183972396670853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9465553808713757654159456203524810391183972396670853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9465553808713757654159456203524810391183972396670853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1374359878613754129868391157605513861326630236503135 : Int) * 9465553808713757654159456203524810391183972396670853 = (1374359878613754129868391157605513861326630236503135 : Int) * 9465553808713757654159456203524810391183972396670853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH4)) = q11EdgeS002G022082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F02LogY ^ 2) 3 2 q11EdgeS002G022082F02LogH4 q11EdgeS002G022082F02LogH3 q11EdgeS002G022082F02LogH4_exact hBridge32
theorem q11EdgeS002G022082F02LogH2_exact : hsum (q11EdgeS002G022082F02LogY ^ 2) 2 4 = q11EdgeS002G022082F02LogH2 := by
  have hBridge1 : q11EdgeS002G022082F02LogY = N3.frac (-276581465869) (1922441789683) := rfl
  have hInt2 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276581465869 : Int) * (-276581465869 : Int) * (3695782434719576005240489 : Int) = (76497307262244811925161 : Int) * 1922441789683 * 1922441789683 := rfl
  have hBridge6 : (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) = N3.frac (76497307262244811925161) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F02LogY ^ 2) = (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) := pow_two q11EdgeS002G022082F02LogY
  have hBridge8 : (q11EdgeS002G022082F02LogY ^ 2) = N3.frac (76497307262244811925161) (3695782434719576005240489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F02LogH2 = N3.frac (35508301650753376229336762970328416405745189525358247248862839515465051165792) (174913137505686435347193533816006595596571985442785734002941660196926208835585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F02LogH3 = N3.frac (1374359878613754129868391157605513861326630236503135) (9465553808713757654159456203524810391183972396670853) := rfl
  have hInt19 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9465553808713757654159456203524810391183972396670853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34982627501137287069438706763201319119314397088557146800588332039385241767117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76497307262244811925161 : Int) * (1374359878613754129868391157605513861326630236503135 : Int) * (34982627501137287069438706763201319119314397088557146800588332039385241767117 : Int) = (105134829923217831979611241425419457286158487360220089654901495215961879735 : Int) * 3695782434719576005240489 * 9465553808713757654159456203524810391183972396670853 := rfl
  have hBridge23 : ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH3) = N3.frac (105134829923217831979611241425419457286158487360220089654901495215961879735) (34982627501137287069438706763201319119314397088557146800588332039385241767117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34982627501137287069438706763201319119314397088557146800588332039385241767117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (174913137505686435347193533816006595596571985442785734002941660196926208835585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34982627501137287069438706763201319119314397088557146800588332039385241767117 + (105134829923217831979611241425419457286158487360220089654901495215961879735 : Int) * 5) * (174913137505686435347193533816006595596571985442785734002941660196926208835585 : Int) = (35508301650753376229336762970328416405745189525358247248862839515465051165792 : Int) * 5 * 34982627501137287069438706763201319119314397088557146800588332039385241767117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH3)) = N3.frac (35508301650753376229336762970328416405745189525358247248862839515465051165792) (174913137505686435347193533816006595596571985442785734002941660196926208835585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (174913137505686435347193533816006595596571985442785734002941660196926208835585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174913137505686435347193533816006595596571985442785734002941660196926208835585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35508301650753376229336762970328416405745189525358247248862839515465051165792 : Int) * 174913137505686435347193533816006595596571985442785734002941660196926208835585 = (35508301650753376229336762970328416405745189525358247248862839515465051165792 : Int) * 174913137505686435347193533816006595596571985442785734002941660196926208835585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH3)) = q11EdgeS002G022082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F02LogY ^ 2) 2 3 q11EdgeS002G022082F02LogH3 q11EdgeS002G022082F02LogH2 q11EdgeS002G022082F02LogH3_exact hBridge32
theorem q11EdgeS002G022082F02LogH1_exact : hsum (q11EdgeS002G022082F02LogY ^ 2) 1 5 = q11EdgeS002G022082F02LogH1 := by
  have hBridge1 : q11EdgeS002G022082F02LogY = N3.frac (-276581465869) (1922441789683) := rfl
  have hInt2 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276581465869 : Int) * (-276581465869 : Int) * (3695782434719576005240489 : Int) = (76497307262244811925161 : Int) * 1922441789683 * 1922441789683 := rfl
  have hBridge6 : (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) = N3.frac (76497307262244811925161) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F02LogY ^ 2) = (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) := pow_two q11EdgeS002G022082F02LogY
  have hBridge8 : (q11EdgeS002G022082F02LogY ^ 2) = N3.frac (76497307262244811925161) (3695782434719576005240489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F02LogH1 = N3.frac (218196589860140088897104696094051567863268513222494035017080613523704321258787205466754462631769292867) (646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F02LogH2 = N3.frac (35508301650753376229336762970328416405745189525358247248862839515465051165792) (174913137505686435347193533816006595596571985442785734002941660196926208835585) := rfl
  have hInt19 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174913137505686435347193533816006595596571985442785734002941660196926208835585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76497307262244811925161 : Int) * (35508301650753376229336762970328416405745189525358247248862839515465051165792 : Int) * (646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065 : Int) = (2716289461738155690885779783714401126829129461540468716370544578845527963461955911189614906907292512 : Int) * 3695782434719576005240489 * 174913137505686435347193533816006595596571985442785734002941660196926208835585 := rfl
  have hBridge23 : ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH2) = N3.frac (2716289461738155690885779783714401126829129461540468716370544578845527963461955911189614906907292512) (646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065 + (2716289461738155690885779783714401126829129461540468716370544578845527963461955911189614906907292512 : Int) * 3) * (646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065 : Int) = (218196589860140088897104696094051567863268513222494035017080613523704321258787205466754462631769292867 : Int) * 3 * 646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH2)) = N3.frac (218196589860140088897104696094051567863268513222494035017080613523704321258787205466754462631769292867) (646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (218196589860140088897104696094051567863268513222494035017080613523704321258787205466754462631769292867 : Int) * 646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065 = (218196589860140088897104696094051567863268513222494035017080613523704321258787205466754462631769292867 : Int) * 646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH2)) = q11EdgeS002G022082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F02LogY ^ 2) 1 4 q11EdgeS002G022082F02LogH2 q11EdgeS002G022082F02LogH1 q11EdgeS002G022082F02LogH2_exact hBridge32
theorem q11EdgeS002G022082F02LogH0_exact : hsum (q11EdgeS002G022082F02LogY ^ 2) 0 6 = q11EdgeS002G022082F02LogH0 := by
  have hBridge1 : q11EdgeS002G022082F02LogY = N3.frac (-276581465869) (1922441789683) := rfl
  have hInt2 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276581465869 : Int) * (-276581465869 : Int) * (3695782434719576005240489 : Int) = (76497307262244811925161 : Int) * 1922441789683 * 1922441789683 := rfl
  have hBridge6 : (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) = N3.frac (76497307262244811925161) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F02LogY ^ 2) = (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) := pow_two q11EdgeS002G022082F02LogY
  have hBridge8 : (q11EdgeS002G022082F02LogY ^ 2) = N3.frac (76497307262244811925161) (3695782434719576005240489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F02LogH0 = N3.frac (2405796379299639707665616390370927822651340820312939033190004819230969407892307926030381978051662599895028343754171832030247372) (2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F02LogH1 = N3.frac (218196589860140088897104696094051567863268513222494035017080613523704321258787205466754462631769292867) (646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065) := rfl
  have hInt19 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76497307262244811925161 : Int) * (218196589860140088897104696094051567863268513222494035017080613523704321258787205466754462631769292867 : Int) * (2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785 : Int) = (16691451578105147113953038666189847919199054861040053170603676059588652436285272540860140768510504182722735375380373895126587 : Int) * 3695782434719576005240489 * 646440901195205799618656748931011500209318151282860698902130206834576379885975748666694543174586001065 := rfl
  have hBridge23 : ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH1) = N3.frac (16691451578105147113953038666189847919199054861040053170603676059588652436285272540860140768510504182722735375380373895126587) (2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785 + (16691451578105147113953038666189847919199054861040053170603676059588652436285272540860140768510504182722735375380373895126587 : Int) * 1) * (2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785 : Int) = (2405796379299639707665616390370927822651340820312939033190004819230969407892307926030381978051662599895028343754171832030247372 : Int) * 1 * 2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH1)) = N3.frac (2405796379299639707665616390370927822651340820312939033190004819230969407892307926030381978051662599895028343754171832030247372) (2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2405796379299639707665616390370927822651340820312939033190004819230969407892307926030381978051662599895028343754171832030247372 : Int) * 2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785 = (2405796379299639707665616390370927822651340820312939033190004819230969407892307926030381978051662599895028343754171832030247372 : Int) * 2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082F02LogY ^ 2) * q11EdgeS002G022082F02LogH1)) = q11EdgeS002G022082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F02LogY ^ 2) 0 5 q11EdgeS002G022082F02LogH1 q11EdgeS002G022082F02LogH0 q11EdgeS002G022082F02LogH1_exact hBridge32
theorem q11EdgeS002G022082F02LogP0_exact : (q11EdgeS002G022082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082F02LogP0 := by
  have hBridge1 : q11EdgeS002G022082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082F02LogP1_exact : (q11EdgeS002G022082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082F02LogP1 := by
  have hBridge1 : q11EdgeS002G022082F02LogP1 = N3.frac (76497307262244811925161) (3695782434719576005240489) := rfl
  have hBridge2 : q11EdgeS002G022082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082F02LogY = N3.frac (-276581465869) (1922441789683) := rfl
  have hInt4 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276581465869 : Int) * (-276581465869 : Int) * (3695782434719576005240489 : Int) = (76497307262244811925161 : Int) * 1922441789683 * 1922441789683 := rfl
  have hBridge8 : (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) = N3.frac (76497307262244811925161) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F02LogY ^ 2) = (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) := pow_two q11EdgeS002G022082F02LogY
  have hBridge10 : (q11EdgeS002G022082F02LogY ^ 2) = N3.frac (76497307262244811925161) (3695782434719576005240489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76497307262244811925161 : Int) * (3695782434719576005240489 : Int) = (76497307262244811925161 : Int) * 1 * 3695782434719576005240489 := rfl
  have hBridge15 : (q11EdgeS002G022082F02LogP0 * (q11EdgeS002G022082F02LogY ^ 2)) = N3.frac (76497307262244811925161) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76497307262244811925161 : Int) * 3695782434719576005240489 = (76497307262244811925161 : Int) * 3695782434719576005240489 := rfl
  have hBridge19 : (q11EdgeS002G022082F02LogP0 * (q11EdgeS002G022082F02LogY ^ 2)) = q11EdgeS002G022082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F02LogY ^ 2) 0 q11EdgeS002G022082F02LogP0 q11EdgeS002G022082F02LogP1 q11EdgeS002G022082F02LogP0_exact hBridge19
theorem q11EdgeS002G022082F02LogP2_exact : (q11EdgeS002G022082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082F02LogP2 := by
  have hBridge1 : q11EdgeS002G022082F02LogP2 = N3.frac (5851838018374292842764945464517065035064875921) (13658807804781757076709172010858312252790724959121) := rfl
  have hBridge2 : q11EdgeS002G022082F02LogP1 = N3.frac (76497307262244811925161) (3695782434719576005240489) := rfl
  have hBridge3 : q11EdgeS002G022082F02LogY = N3.frac (-276581465869) (1922441789683) := rfl
  have hInt4 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276581465869 : Int) * (-276581465869 : Int) * (3695782434719576005240489 : Int) = (76497307262244811925161 : Int) * 1922441789683 * 1922441789683 := rfl
  have hBridge8 : (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) = N3.frac (76497307262244811925161) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F02LogY ^ 2) = (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) := pow_two q11EdgeS002G022082F02LogY
  have hBridge10 : (q11EdgeS002G022082F02LogY ^ 2) = N3.frac (76497307262244811925161) (3695782434719576005240489) := hBridge9.trans hBridge8
  have hInt11 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13658807804781757076709172010858312252790724959121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76497307262244811925161 : Int) * (76497307262244811925161 : Int) * (13658807804781757076709172010858312252790724959121 : Int) = (5851838018374292842764945464517065035064875921 : Int) * 3695782434719576005240489 * 3695782434719576005240489 := rfl
  have hBridge15 : (q11EdgeS002G022082F02LogP1 * (q11EdgeS002G022082F02LogY ^ 2)) = N3.frac (5851838018374292842764945464517065035064875921) (13658807804781757076709172010858312252790724959121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13658807804781757076709172010858312252790724959121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13658807804781757076709172010858312252790724959121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5851838018374292842764945464517065035064875921 : Int) * 13658807804781757076709172010858312252790724959121 = (5851838018374292842764945464517065035064875921 : Int) * 13658807804781757076709172010858312252790724959121 := rfl
  have hBridge19 : (q11EdgeS002G022082F02LogP1 * (q11EdgeS002G022082F02LogY ^ 2)) = q11EdgeS002G022082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F02LogY ^ 2) 1 q11EdgeS002G022082F02LogP1 q11EdgeS002G022082F02LogP2 q11EdgeS002G022082F02LogP1_exact hBridge19
theorem q11EdgeS002G022082F02LogP3_exact : (q11EdgeS002G022082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082F02LogP3 := by
  have hBridge1 : q11EdgeS002G022082F02LogP3 = N3.frac (447649850940464081045966028764144512199168215539013910546751602948281) (50479981964123069364269418128717632206802881801669764503013466146299050169) := rfl
  have hBridge2 : q11EdgeS002G022082F02LogP2 = N3.frac (5851838018374292842764945464517065035064875921) (13658807804781757076709172010858312252790724959121) := rfl
  have hBridge3 : q11EdgeS002G022082F02LogY = N3.frac (-276581465869) (1922441789683) := rfl
  have hInt4 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276581465869 : Int) * (-276581465869 : Int) * (3695782434719576005240489 : Int) = (76497307262244811925161 : Int) * 1922441789683 * 1922441789683 := rfl
  have hBridge8 : (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) = N3.frac (76497307262244811925161) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F02LogY ^ 2) = (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) := pow_two q11EdgeS002G022082F02LogY
  have hBridge10 : (q11EdgeS002G022082F02LogY ^ 2) = N3.frac (76497307262244811925161) (3695782434719576005240489) := hBridge9.trans hBridge8
  have hInt11 : (13658807804781757076709172010858312252790724959121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50479981964123069364269418128717632206802881801669764503013466146299050169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5851838018374292842764945464517065035064875921 : Int) * (76497307262244811925161 : Int) * (50479981964123069364269418128717632206802881801669764503013466146299050169 : Int) = (447649850940464081045966028764144512199168215539013910546751602948281 : Int) * 13658807804781757076709172010858312252790724959121 * 3695782434719576005240489 := rfl
  have hBridge15 : (q11EdgeS002G022082F02LogP2 * (q11EdgeS002G022082F02LogY ^ 2)) = N3.frac (447649850940464081045966028764144512199168215539013910546751602948281) (50479981964123069364269418128717632206802881801669764503013466146299050169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50479981964123069364269418128717632206802881801669764503013466146299050169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50479981964123069364269418128717632206802881801669764503013466146299050169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (447649850940464081045966028764144512199168215539013910546751602948281 : Int) * 50479981964123069364269418128717632206802881801669764503013466146299050169 = (447649850940464081045966028764144512199168215539013910546751602948281 : Int) * 50479981964123069364269418128717632206802881801669764503013466146299050169 := rfl
  have hBridge19 : (q11EdgeS002G022082F02LogP2 * (q11EdgeS002G022082F02LogY ^ 2)) = q11EdgeS002G022082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F02LogY ^ 2) 2 q11EdgeS002G022082F02LogP2 q11EdgeS002G022082F02LogP3 q11EdgeS002G022082F02LogP2_exact hBridge19
theorem q11EdgeS002G022082F02LogP4_exact : (q11EdgeS002G022082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082F02LogP4 := by
  have hBridge1 : q11EdgeS002G022082F02LogP4 = N3.frac (34244008193290770498454503346060326552305634444552881684296026777470186053729253355125598241) (186563030647967041736986074727564646525055743515977113680268457960916704151796752861960907121092641) := rfl
  have hBridge2 : q11EdgeS002G022082F02LogP3 = N3.frac (447649850940464081045966028764144512199168215539013910546751602948281) (50479981964123069364269418128717632206802881801669764503013466146299050169) := rfl
  have hBridge3 : q11EdgeS002G022082F02LogY = N3.frac (-276581465869) (1922441789683) := rfl
  have hInt4 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276581465869 : Int) * (-276581465869 : Int) * (3695782434719576005240489 : Int) = (76497307262244811925161 : Int) * 1922441789683 * 1922441789683 := rfl
  have hBridge8 : (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) = N3.frac (76497307262244811925161) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F02LogY ^ 2) = (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) := pow_two q11EdgeS002G022082F02LogY
  have hBridge10 : (q11EdgeS002G022082F02LogY ^ 2) = N3.frac (76497307262244811925161) (3695782434719576005240489) := hBridge9.trans hBridge8
  have hInt11 : (50479981964123069364269418128717632206802881801669764503013466146299050169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (186563030647967041736986074727564646525055743515977113680268457960916704151796752861960907121092641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (447649850940464081045966028764144512199168215539013910546751602948281 : Int) * (76497307262244811925161 : Int) * (186563030647967041736986074727564646525055743515977113680268457960916704151796752861960907121092641 : Int) = (34244008193290770498454503346060326552305634444552881684296026777470186053729253355125598241 : Int) * 50479981964123069364269418128717632206802881801669764503013466146299050169 * 3695782434719576005240489 := rfl
  have hBridge15 : (q11EdgeS002G022082F02LogP3 * (q11EdgeS002G022082F02LogY ^ 2)) = N3.frac (34244008193290770498454503346060326552305634444552881684296026777470186053729253355125598241) (186563030647967041736986074727564646525055743515977113680268457960916704151796752861960907121092641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186563030647967041736986074727564646525055743515977113680268457960916704151796752861960907121092641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (186563030647967041736986074727564646525055743515977113680268457960916704151796752861960907121092641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34244008193290770498454503346060326552305634444552881684296026777470186053729253355125598241 : Int) * 186563030647967041736986074727564646525055743515977113680268457960916704151796752861960907121092641 = (34244008193290770498454503346060326552305634444552881684296026777470186053729253355125598241 : Int) * 186563030647967041736986074727564646525055743515977113680268457960916704151796752861960907121092641 := rfl
  have hBridge19 : (q11EdgeS002G022082F02LogP3 * (q11EdgeS002G022082F02LogY ^ 2)) = q11EdgeS002G022082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F02LogY ^ 2) 3 q11EdgeS002G022082F02LogP3 q11EdgeS002G022082F02LogP4 q11EdgeS002G022082F02LogP3_exact hBridge19
theorem q11EdgeS002G022082F02LogP5_exact : (q11EdgeS002G022082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082F02LogP5 := by
  have hBridge1 : q11EdgeS002G022082F02LogP5 = N3.frac (2619574416652992899300027609520763587999100377386926760542763744436919288132849618053981603140675142254331045241801) (689496371636806510981721025023012402520098633608051653685252855172115658140266278063354065593983288805860204438323653141449) := rfl
  have hBridge2 : q11EdgeS002G022082F02LogP4 = N3.frac (34244008193290770498454503346060326552305634444552881684296026777470186053729253355125598241) (186563030647967041736986074727564646525055743515977113680268457960916704151796752861960907121092641) := rfl
  have hBridge3 : q11EdgeS002G022082F02LogY = N3.frac (-276581465869) (1922441789683) := rfl
  have hInt4 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276581465869 : Int) * (-276581465869 : Int) * (3695782434719576005240489 : Int) = (76497307262244811925161 : Int) * 1922441789683 * 1922441789683 := rfl
  have hBridge8 : (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) = N3.frac (76497307262244811925161) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F02LogY ^ 2) = (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) := pow_two q11EdgeS002G022082F02LogY
  have hBridge10 : (q11EdgeS002G022082F02LogY ^ 2) = N3.frac (76497307262244811925161) (3695782434719576005240489) := hBridge9.trans hBridge8
  have hInt11 : (186563030647967041736986074727564646525055743515977113680268457960916704151796752861960907121092641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (689496371636806510981721025023012402520098633608051653685252855172115658140266278063354065593983288805860204438323653141449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34244008193290770498454503346060326552305634444552881684296026777470186053729253355125598241 : Int) * (76497307262244811925161 : Int) * (689496371636806510981721025023012402520098633608051653685252855172115658140266278063354065593983288805860204438323653141449 : Int) = (2619574416652992899300027609520763587999100377386926760542763744436919288132849618053981603140675142254331045241801 : Int) * 186563030647967041736986074727564646525055743515977113680268457960916704151796752861960907121092641 * 3695782434719576005240489 := rfl
  have hBridge15 : (q11EdgeS002G022082F02LogP4 * (q11EdgeS002G022082F02LogY ^ 2)) = N3.frac (2619574416652992899300027609520763587999100377386926760542763744436919288132849618053981603140675142254331045241801) (689496371636806510981721025023012402520098633608051653685252855172115658140266278063354065593983288805860204438323653141449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (689496371636806510981721025023012402520098633608051653685252855172115658140266278063354065593983288805860204438323653141449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (689496371636806510981721025023012402520098633608051653685252855172115658140266278063354065593983288805860204438323653141449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2619574416652992899300027609520763587999100377386926760542763744436919288132849618053981603140675142254331045241801 : Int) * 689496371636806510981721025023012402520098633608051653685252855172115658140266278063354065593983288805860204438323653141449 = (2619574416652992899300027609520763587999100377386926760542763744436919288132849618053981603140675142254331045241801 : Int) * 689496371636806510981721025023012402520098633608051653685252855172115658140266278063354065593983288805860204438323653141449 := rfl
  have hBridge19 : (q11EdgeS002G022082F02LogP4 * (q11EdgeS002G022082F02LogY ^ 2)) = q11EdgeS002G022082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F02LogY ^ 2) 4 q11EdgeS002G022082F02LogP4 q11EdgeS002G022082F02LogP5 q11EdgeS002G022082F02LogP4_exact hBridge19
theorem q11EdgeS002G022082F02LogP6_exact : (q11EdgeS002G022082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082F02LogP6 := by
  have hBridge1 : q11EdgeS002G022082F02LogP6 = N3.frac (200390389047019710505701759500363311528455988255128702662454271219706441206536102722766549774068269345841267083608254503934716691560854961) (2548228579098190375873297492417303087227965267293663079301905412083695607053852565119108955260269167224051382699118947326720849436563588351578928561) := rfl
  have hBridge2 : q11EdgeS002G022082F02LogP5 = N3.frac (2619574416652992899300027609520763587999100377386926760542763744436919288132849618053981603140675142254331045241801) (689496371636806510981721025023012402520098633608051653685252855172115658140266278063354065593983288805860204438323653141449) := rfl
  have hBridge3 : q11EdgeS002G022082F02LogY = N3.frac (-276581465869) (1922441789683) := rfl
  have hInt4 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276581465869 : Int) * (-276581465869 : Int) * (3695782434719576005240489 : Int) = (76497307262244811925161 : Int) * 1922441789683 * 1922441789683 := rfl
  have hBridge8 : (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) = N3.frac (76497307262244811925161) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F02LogY ^ 2) = (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) := pow_two q11EdgeS002G022082F02LogY
  have hBridge10 : (q11EdgeS002G022082F02LogY ^ 2) = N3.frac (76497307262244811925161) (3695782434719576005240489) := hBridge9.trans hBridge8
  have hInt11 : (689496371636806510981721025023012402520098633608051653685252855172115658140266278063354065593983288805860204438323653141449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2548228579098190375873297492417303087227965267293663079301905412083695607053852565119108955260269167224051382699118947326720849436563588351578928561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2619574416652992899300027609520763587999100377386926760542763744436919288132849618053981603140675142254331045241801 : Int) * (76497307262244811925161 : Int) * (2548228579098190375873297492417303087227965267293663079301905412083695607053852565119108955260269167224051382699118947326720849436563588351578928561 : Int) = (200390389047019710505701759500363311528455988255128702662454271219706441206536102722766549774068269345841267083608254503934716691560854961 : Int) * 689496371636806510981721025023012402520098633608051653685252855172115658140266278063354065593983288805860204438323653141449 * 3695782434719576005240489 := rfl
  have hBridge15 : (q11EdgeS002G022082F02LogP5 * (q11EdgeS002G022082F02LogY ^ 2)) = N3.frac (200390389047019710505701759500363311528455988255128702662454271219706441206536102722766549774068269345841267083608254503934716691560854961) (2548228579098190375873297492417303087227965267293663079301905412083695607053852565119108955260269167224051382699118947326720849436563588351578928561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2548228579098190375873297492417303087227965267293663079301905412083695607053852565119108955260269167224051382699118947326720849436563588351578928561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2548228579098190375873297492417303087227965267293663079301905412083695607053852565119108955260269167224051382699118947326720849436563588351578928561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (200390389047019710505701759500363311528455988255128702662454271219706441206536102722766549774068269345841267083608254503934716691560854961 : Int) * 2548228579098190375873297492417303087227965267293663079301905412083695607053852565119108955260269167224051382699118947326720849436563588351578928561 = (200390389047019710505701759500363311528455988255128702662454271219706441206536102722766549774068269345841267083608254503934716691560854961 : Int) * 2548228579098190375873297492417303087227965267293663079301905412083695607053852565119108955260269167224051382699118947326720849436563588351578928561 := rfl
  have hBridge19 : (q11EdgeS002G022082F02LogP5 * (q11EdgeS002G022082F02LogY ^ 2)) = q11EdgeS002G022082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F02LogY ^ 2) 5 q11EdgeS002G022082F02LogP5 q11EdgeS002G022082F02LogP6 q11EdgeS002G022082F02LogP5_exact hBridge19
def q11EdgeS002G022082F02LogPositive : QI := ⟨((1746016689411 : Rat) / 549755813888), ((3492033378875 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082F02LogPositive_exact : logPos q11EdgeS002G022082F02LogArgument q11EdgeS002G022082F02LogK = q11EdgeS002G022082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082F02LogArgument q11EdgeS002G022082F02LogK q11EdgeS002G022082F02LogDown q11EdgeS002G022082F02LogUp q11EdgeS002G022082F02LogY q11EdgeS002G022082F02LogH0 q11EdgeS002G022082F02LogP6 q11EdgeS002G022082F02LogPositive
    q11EdgeS002G022082F02LogDown_exact q11EdgeS002G022082F02LogUp_exact q11EdgeS002G022082F02LogY_exact q11EdgeS002G022082F02LogH0_exact q11EdgeS002G022082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F02LogDown = N3.frac (822930161907) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082F02LogUp = N3.frac (205732540477) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G022082F02LogY = N3.frac (-276581465869) (1922441789683) := rfl
  have hBridge7 : q11EdgeS002G022082F02LogH0 = N3.frac (2405796379299639707665616390370927822651340820312939033190004819230969407892307926030381978051662599895028343754171832030247372) (2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785) := rfl
  have hBridge8 : q11EdgeS002G022082F02LogP6 = N3.frac (200390389047019710505701759500363311528455988255128702662454271219706441206536102722766549774068269345841267083608254503934716691560854961) (2548228579098190375873297492417303087227965267293663079301905412083695607053852565119108955260269167224051382699118947326720849436563588351578928561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (822930161907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822930161906 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1922441789683 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1922441789682 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-276581465869 : Int) * 1 < (0 : Int) * 1922441789683 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276581465868 rfl
  have hBridge16 : q11EdgeS002G022082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G022082F02LogY) = N3.frac (276581465869) (1922441789683) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-276581465869) (1922441789683))
  have hInt18 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4592915152989461260046076625633778741134631448119019894399419791740285333905100756775386925954533229304656904457961970957914771552771861155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-276581465869 : Int) * (2405796379299639707665616390370927822651340820312939033190004819230969407892307926030381978051662599895028343754171832030247372 : Int) * (4592915152989461260046076625633778741134631448119019894399419791740285333905100756775386925954533229304656904457961970957914771552771861155 : Int) = (-665398689169027077929714817338223753830504306180469609107319176102075880116749503871010269719528626491570584840832075887035064494444946268 : Int) * 1922441789683 * 2389104927721534560551663351704737974732141765451898980019401143171380755456022653489521837283152095712305608378791458135120785 := rfl
  have hBridge22 : (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogH0) = N3.frac (-665398689169027077929714817338223753830504306180469609107319176102075880116749503871010269719528626491570584840832075887035064494444946268) (4592915152989461260046076625633778741134631448119019894399419791740285333905100756775386925954533229304656904457961970957914771552771861155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4592915152989461260046076625633778741134631448119019894399419791740285333905100756775386925954533229304656904457961970957914771552771861155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4592915152989461260046076625633778741134631448119019894399419791740285333905100756775386925954533229304656904457961970957914771552771861155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-665398689169027077929714817338223753830504306180469609107319176102075880116749503871010269719528626491570584840832075887035064494444946268 : Int) * (4592915152989461260046076625633778741134631448119019894399419791740285333905100756775386925954533229304656904457961970957914771552771861155 : Int) = (-1330797378338054155859429634676447507661008612360939218214638352204151760233499007742020539439057252983141169681664151774070128988889892536 : Int) * 1 * 4592915152989461260046076625633778741134631448119019894399419791740285333905100756775386925954533229304656904457961970957914771552771861155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogH0)) = N3.frac (-1330797378338054155859429634676447507661008612360939218214638352204151760233499007742020539439057252983141169681664151774070128988889892536) (4592915152989461260046076625633778741134631448119019894399419791740285333905100756775386925954533229304656904457961970957914771552771861155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2548228579098190375873297492417303087227965267293663079301905412083695607053852565119108955260269167224051382699118947326720849436563588351578928561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4898821110122893232380508495373396268886770607862593116097975794678163397009213444247600120012824234902509345198044972206076238318577286968041887241640443836163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276581465869 : Int) * (200390389047019710505701759500363311528455988255128702662454271219706441206536102722766549774068269345841267083608254503934716691560854961 : Int) * (4898821110122893232380508495373396268886770607862593116097975794678163397009213444247600120012824234902509345198044972206076238318577286968041887241640443836163 : Int) = (55424267548683913497403011925142981740607464137854544139637845443126506068765020274933134455591352699352695368976709612446685370831123206732280826109 : Int) * 1922441789683 * 2548228579098190375873297492417303087227965267293663079301905412083695607053852565119108955260269167224051382699118947326720849436563588351578928561 := rfl
  have hBridge32 : ((-q11EdgeS002G022082F02LogY) * q11EdgeS002G022082F02LogP6) = N3.frac (55424267548683913497403011925142981740607464137854544139637845443126506068765020274933134455591352699352695368976709612446685370831123206732280826109) (4898821110122893232380508495373396268886770607862593116097975794678163397009213444247600120012824234902509345198044972206076238318577286968041887241640443836163) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1922441789683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-276581465869 : Int) * (-276581465869 : Int) * (3695782434719576005240489 : Int) = (76497307262244811925161 : Int) * 1922441789683 * 1922441789683 := rfl
  have hBridge37 : (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) = N3.frac (76497307262244811925161) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G022082F02LogY ^ 2) = (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogY) := pow_two q11EdgeS002G022082F02LogY
  have hBridge39 : (q11EdgeS002G022082F02LogY ^ 2) = N3.frac (76497307262244811925161) (3695782434719576005240489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3695782434719576005240489 - (76497307262244811925161 : Int) * 1) * (3695782434719576005240489 : Int) = (3619285127457331193315328 : Int) * 1 * 3695782434719576005240489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G022082F02LogY ^ 2)) = N3.frac (3619285127457331193315328) (3695782434719576005240489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4898821110122893232380508495373396268886770607862593116097975794678163397009213444247600120012824234902509345198044972206076238318577286968041887241640443836163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3695782434719576005240489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4797422656533382422493554704099480128420108042652995147557004527920331062875768104022714618305457587984266620561614463180725106640774787978981099130747172683776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3619285127457331193315328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (55424267548683913497403011925142981740607464137854544139637845443126506068765020274933134455591352699352695368976709612446685370831123206732280826109 : Int) * 3695782434719576005240489 * (4797422656533382422493554704099480128420108042652995147557004527920331062875768104022714618305457587984266620561614463180725106640774787978981099130747172683776 : Int) = (55424267548683913497403011925142981740607464137854544139637845443126506068765020274933134455591352699352695368976709612446685370831123206732280826109 : Int) * 4898821110122893232380508495373396268886770607862593116097975794678163397009213444247600120012824234902509345198044972206076238318577286968041887241640443836163 * (3619285127457331193315328 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G022082F02LogY) * q11EdgeS002G022082F02LogP6) / ((1 : Rat) - (q11EdgeS002G022082F02LogY ^ 2))) = N3.frac (55424267548683913497403011925142981740607464137854544139637845443126506068765020274933134455591352699352695368976709612446685370831123206732280826109) (4797422656533382422493554704099480128420108042652995147557004527920331062875768104022714618305457587984266620561614463180725106640774787978981099130747172683776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4797422656533382422493554704099480128420108042652995147557004527920331062875768104022714618305457587984266620561614463180725106640774787978981099130747172683776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2398711328266691211246777352049740064210054021326497573778502263960165531437884052011357309152728793992133310280807231590362553320387393989490549565373586341888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (55424267548683913497403011925142981740607464137854544139637845443126506068765020274933134455591352699352695368976709612446685370831123206732280826109 : Int) * (2398711328266691211246777352049740064210054021326497573778502263960165531437884052011357309152728793992133310280807231590362553320387393989490549565373586341888 : Int) = (55424267548683913497403011925142981740607464137854544139637845443126506068765020274933134455591352699352695368976709612446685370831123206732280826109 : Int) * 1 * 4797422656533382422493554704099480128420108042652995147557004527920331062875768104022714618305457587984266620561614463180725106640774787978981099130747172683776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G022082F02LogY) * q11EdgeS002G022082F02LogP6) / ((1 : Rat) - (q11EdgeS002G022082F02LogY ^ 2)))) = N3.frac (55424267548683913497403011925142981740607464137854544139637845443126506068765020274933134455591352699352695368976709612446685370831123206732280826109) (2398711328266691211246777352049740064210054021326497573778502263960165531437884052011357309152728793992133310280807231590362553320387393989490549565373586341888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G022082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G022082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G022082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G022082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((205732540477 : Int) * 1099511627776 - (822930161907 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G022082F02LogUp - q11EdgeS002G022082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (822930161907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (822930161907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (822930161907 : Int) = (1 : Int) * 1099511627776 * (822930161907 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G022082F02LogUp - q11EdgeS002G022082F02LogDown) / q11EdgeS002G022082F02LogDown) = N3.frac (1) (822930161907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4592915152989461260046076625633778741134631448119019894399419791740285333905100756775386925954533229304656904457961970957914771552771861155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2398711328266691211246777352049740064210054021326497573778502263960165531437884052011357309152728793992133310280807231590362553320387393989490549565373586341888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (395787369164004049855718263088207110594658913518872099673452873553427312687250868581873956010200251008701996196333193212409821297863920008265940678286641746411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1330797378338054155859429634676447507661008612360939218214638352204151760233499007742020539439057252983141169681664151774070128988889892536 : Int) * 2398711328266691211246777352049740064210054021326497573778502263960165531437884052011357309152728793992133310280807231590362553320387393989490549565373586341888 - (55424267548683913497403011925142981740607464137854544139637845443126506068765020274933134455591352699352695368976709612446685370831123206732280826109 : Int) * 4592915152989461260046076625633778741134631448119019894399419791740285333905100756775386925954533229304656904457961970957914771552771861155) * (395787369164004049855718263088207110594658913518872099673452873553427312687250868581873956010200251008701996196333193212409821297863920008265940678286641746411520 : Int) = (-114679408558624207419790605717592753102379143512452522444776511325931012663407239984070504948844445834429779722358723179013574172101538526733325710180810800155409 : Int) * 4592915152989461260046076625633778741134631448119019894399419791740285333905100756775386925954533229304656904457961970957914771552771861155 * 2398711328266691211246777352049740064210054021326497573778502263960165531437884052011357309152728793992133310280807231590362553320387393989490549565373586341888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082F02LogY) * q11EdgeS002G022082F02LogP6) / ((1 : Rat) - (q11EdgeS002G022082F02LogY ^ 2))))) = N3.frac (-114679408558624207419790605717592753102379143512452522444776511325931012663407239984070504948844445834429779722358723179013574172101538526733325710180810800155409) (395787369164004049855718263088207110594658913518872099673452873553427312687250868581873956010200251008701996196333193212409821297863920008265940678286641746411520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G022082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (395787369164004049855718263088207110594658913518872099673452873553427312687250868581873956010200251008701996196333193212409821297863920008265940678286641746411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7549044974594193455805173169864790164845636625649873727292115660732790235276238795888404007152562160657920764853156913994022775609281921544379056516392550400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-114679408558624207419790605717592753102379143512452522444776511325931012663407239984070504948844445834429779722358723179013574172101538526733325710180810800155409 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 395787369164004049855718263088207110594658913518872099673452873553427312687250868581873956010200251008701996196333193212409821297863920008265940678286641746411520) * (7549044974594193455805173169864790164845636625649873727292115660732790235276238795888404007152562160657920764853156913994022775609281921544379056516392550400000000000000000000 : Int) = (23975660069040565879057984552924304616533666684216059911563812257935385945711741103815453347523201212970105604036907215068401408829543119713834527907802595986377608645041257459 : Int) * 395787369164004049855718263088207110594658913518872099673452873553427312687250868581873956010200251008701996196333193212409821297863920008265940678286641746411520 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082F02LogY) * q11EdgeS002G022082F02LogP6) / ((1 : Rat) - (q11EdgeS002G022082F02LogY ^ 2))))) + ((q11EdgeS002G022082F02LogK : Rat) * L2.lo)) = N3.frac (23975660069040565879057984552924304616533666684216059911563812257935385945711741103815453347523201212970105604036907215068401408829543119713834527907802595986377608645041257459) (7549044974594193455805173169864790164845636625649873727292115660732790235276238795888404007152562160657920764853156913994022775609281921544379056516392550400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4592915152989461260046076625633778741134631448119019894399419791740285333905100756775386925954533229304656904457961970957914771552771861155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2398711328266691211246777352049740064210054021326497573778502263960165531437884052011357309152728793992133310280807231590362553320387393989490549565373586341888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (395787369164004049855718263088207110594658913518872099673452873553427312687250868581873956010200251008701996196333193212409821297863920008265940678286641746411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1330797378338054155859429634676447507661008612360939218214638352204151760233499007742020539439057252983141169681664151774070128988889892536 : Int) * 2398711328266691211246777352049740064210054021326497573778502263960165531437884052011357309152728793992133310280807231590362553320387393989490549565373586341888 + (55424267548683913497403011925142981740607464137854544139637845443126506068765020274933134455591352699352695368976709612446685370831123206732280826109 : Int) * 4592915152989461260046076625633778741134631448119019894399419791740285333905100756775386925954533229304656904457961970957914771552771861155) * (395787369164004049855718263088207110594658913518872099673452873553427312687250868581873956010200251008701996196333193212409821297863920008265940678286641746411520 : Int) = (-114679408540334199128724914263449759167081959538052059279284511759850523667175492981378048258116511464084633331572333707251259999994132354359055051959158127539439 : Int) * 4592915152989461260046076625633778741134631448119019894399419791740285333905100756775386925954533229304656904457961970957914771552771861155 * 2398711328266691211246777352049740064210054021326497573778502263960165531437884052011357309152728793992133310280807231590362553320387393989490549565373586341888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082F02LogY) * q11EdgeS002G022082F02LogP6) / ((1 : Rat) - (q11EdgeS002G022082F02LogY ^ 2))))) = N3.frac (-114679408540334199128724914263449759167081959538052059279284511759850523667175492981378048258116511464084633331572333707251259999994132354359055051959158127539439) (395787369164004049855718263088207110594658913518872099673452873553427312687250868581873956010200251008701996196333193212409821297863920008265940678286641746411520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (395787369164004049855718263088207110594658913518872099673452873553427312687250868581873956010200251008701996196333193212409821297863920008265940678286641746411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (822930161907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (56541052737714864265102609012601015799236987645553157096207553364775330383892981225981993715742893001243142313761884744629974471123417144037991525469520249487360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-114679408540334199128724914263449759167081959538052059279284511759850523667175492981378048258116511464084633331572333707251259999994132354359055051959158127539439 : Int) * 822930161907 + (1 : Int) * 395787369164004049855718263088207110594658913518872099673452873553427312687250868581873956010200251008701996196333193212409821297863920008265940678286641746411520) * (56541052737714864265102609012601015799236987645553157096207553364775330383892981225981993715742893001243142313761884744629974471123417144037991525469520249487360 : Int) = (-16382772648550464316129402736647835612393844268275263397004084215251070269717229445675548431216761567797553093442047057802727332276012892684481832345957241166297 : Int) * 395787369164004049855718263088207110594658913518872099673452873553427312687250868581873956010200251008701996196333193212409821297863920008265940678286641746411520 * 822930161907 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082F02LogY) * q11EdgeS002G022082F02LogP6) / ((1 : Rat) - (q11EdgeS002G022082F02LogY ^ 2))))) + ((q11EdgeS002G022082F02LogUp - q11EdgeS002G022082F02LogDown) / q11EdgeS002G022082F02LogDown)) = N3.frac (-16382772648550464316129402736647835612393844268275263397004084215251070269717229445675548431216761567797553093442047057802727332276012892684481832345957241166297) (56541052737714864265102609012601015799236987645553157096207553364775330383892981225981993715742893001243142313761884744629974471123417144037991525469520249487360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G022082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (56541052737714864265102609012601015799236987645553157096207553364775330383892981225981993715742893001243142313761884744629974471123417144037991525469520249487360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1078434996370599065115024738552112880692233803664267675327445094390398605039462685126914858164651737236845823550450987713431825087040274506339865216627507200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16382772648550464316129402736647835612393844268275263397004084215251070269717229445675548431216761567797553093442047057802727332276012892684481832345957241166297 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 56541052737714864265102609012601015799236987645553157096207553364775330383892981225981993715742893001243142313761884744629974471123417144037991525469520249487360) * (1078434996370599065115024738552112880692233803664267675327445094390398605039462685126914858164651737236845823550450987713431825087040274506339865216627507200000000000000000000 : Int) = (3425094295628370496392438027341667463968062070583326274626917202801324691620651327448786171396494677291116307234752099246477935274378816220029257875227329953011796328736910923 : Int) * 56541052737714864265102609012601015799236987645553157096207553364775330383892981225981993715742893001243142313761884744629974471123417144037991525469520249487360 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082F02LogY) * q11EdgeS002G022082F02LogP6) / ((1 : Rat) - (q11EdgeS002G022082F02LogY ^ 2))))) + ((q11EdgeS002G022082F02LogUp - q11EdgeS002G022082F02LogDown) / q11EdgeS002G022082F02LogDown)) + ((q11EdgeS002G022082F02LogK : Rat) * L2.hi)) = N3.frac (3425094295628370496392438027341667463968062070583326274626917202801324691620651327448786171396494677291116307234752099246477935274378816220029257875227329953011796328736910923) (1078434996370599065115024738552112880692233803664267675327445094390398605039462685126914858164651737236845823550450987713431825087040274506339865216627507200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7549044974594193455805173169864790164845636625649873727292115660732790235276238795888404007152562160657920764853156913994022775609281921544379056516392550400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3492033378822 : Int) * 7549044974594193455805173169864790164845636625649873727292115660732790235276238795888404007152562160657920764853156913994022775609281921544379056516392550400000000000000000000 ≤ (23975660069040565879057984552924304616533666684216059911563812257935385945711741103815453347523201212970105604036907215068401408829543119713834527907802595986377608645041257459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3436610481949350365902441601860508736457296371132174069051660420857128993311868092657286482474609313915487772639139981439136279160723937749757360438601174307602779422991581184 rfl
  have hInt115 : (23975660069040565879057984552924304616533666684216059911563812257935385945711741103815453347523201212970105604036907215068401408829543119713834527907802595986377608645041257459 : Int) * 1099511627776 < ((3492033378822 : Int)+1) * 7549044974594193455805173169864790164845636625649873727292115660732790235276238795888404007152562160657920764853156913994022775609281921544379056516392550400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4112434492644843089902731568004281428388340254517699658240455239875661241964370703231117524677952846742432992214016932554886496448557983794621696077791376092397220577008418815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082F02LogY) * q11EdgeS002G022082F02LogP6) / ((1 : Rat) - (q11EdgeS002G022082F02LogY ^ 2))))) + ((q11EdgeS002G022082F02LogK : Rat) * L2.lo))) = N3.frac (3492033378822) 1099511627776 := root129_rdn_cert (3492033378822 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1078434996370599065115024738552112880692233803664267675327445094390398605039462685126914858164651737236845823550450987713431825087040274506339865216627507200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3492033378875 : Int)-1) * 1078434996370599065115024738552112880692233803664267675327445094390398605039462685126914858164651737236845823550450987713431825087040274506339865216627507200000000000000000000 < (3425094295628370496392438027341667463968062070583326274626917202801324691620651327448786171396494677291116307234752099246477935274378816220029257875227329953011796328736910923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 648825189697291909405994122062909802744305487076443447041714793272484087368834911495521516218387568743840166862062255458012476841838833710970728010478882339301735001644597247 rfl
  have hInt119 : (3425094295628370496392438027341667463968062070583326274626917202801324691620651327448786171396494677291116307234752099246477935274378816220029257875227329953011796328736910923 : Int) * 1099511627776 ≤ (3492033378875 : Int) * 1078434996370599065115024738552112880692233803664267675327445094390398605039462685126914858164651737236845823550450987713431825087040274506339865216627507200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429609806673307155709030616489203077947928316587824228285730301117914517670627773631393341946264168493005656688388732255419348245201440795369137206148624860698264998355402752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082F02LogY) * q11EdgeS002G022082F02LogP6) / ((1 : Rat) - (q11EdgeS002G022082F02LogY ^ 2))))) + ((q11EdgeS002G022082F02LogUp - q11EdgeS002G022082F02LogDown) / q11EdgeS002G022082F02LogDown)) + ((q11EdgeS002G022082F02LogK : Rat) * L2.hi))) = N3.frac (3492033378875) 1099511627776 := root129_rup_cert (3492033378875 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G022082F02LogPositive.lo = N3.frac (1746016689411) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G022082F02LogPositive.hi = N3.frac (3492033378875) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3492033378822 : Int) * 549755813888 = (1746016689411 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082F02LogY) * q11EdgeS002G022082F02LogP6) / ((1 : Rat) - (q11EdgeS002G022082F02LogY ^ 2))))) + ((q11EdgeS002G022082F02LogK : Rat) * L2.lo))) = q11EdgeS002G022082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3492033378875 : Int) * 1099511627776 = (3492033378875 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G022082F02LogY * q11EdgeS002G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082F02LogY) * q11EdgeS002G022082F02LogP6) / ((1 : Rat) - (q11EdgeS002G022082F02LogY ^ 2))))) + ((q11EdgeS002G022082F02LogUp - q11EdgeS002G022082F02LogDown) / q11EdgeS002G022082F02LogDown)) + ((q11EdgeS002G022082F02LogK : Rat) * L2.hi))) = q11EdgeS002G022082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G022082F02LogValue : QI := ⟨((1746016689411 : Rat) / 549755813888), ((3492033378875 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082F02LogValue_exact : logI q11EdgeS002G022082F02LogArgument = q11EdgeS002G022082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082F02LogArgument q11EdgeS002G022082F02LogK q11EdgeS002G022082F02LogPositive q11EdgeS002G022082F02LogValue q11EdgeS002G022082F02LogK_exact q11EdgeS002G022082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F02LogArgument = N3.frac (606215509033167819143798194359024941648008921) (25311268500262949416796221301077248025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt7 : (0 : Int) * 25311268500262949416796221301077248025000000 < (606215509033167819143798194359024941648008921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606215509033167819143798194359024941648008920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082F02LogPositive.lo = N3.frac (1746016689411) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G022082F02LogPositive.hi = N3.frac (3492033378875) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G022082F02LogValue.lo = N3.frac (1746016689411) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G022082F02LogValue.hi = N3.frac (3492033378875) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1746016689411 : Int) * 549755813888 = (1746016689411 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G022082F02LogPositive.lo = q11EdgeS002G022082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3492033378875 : Int) * 1099511627776 = (3492033378875 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G022082F02LogPositive.hi = q11EdgeS002G022082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082F02AtanMagnitude : Rat := ((24604915610964351279589 : Rat) / 902018187450000000000)
def q11EdgeS002G022082F02AtanReduced : Rat := ((902018187450000000000 : Rat) / 24604915610964351279589)
def q11EdgeS002G022082F02AtanRatio : Rat := ((902018187450000000000 : Rat) / 24604915610964351279589)
def q11EdgeS002G022082F02AtanDown : Rat := ((40308184805 : Rat) / 1099511627776)
def q11EdgeS002G022082F02AtanUp : Rat := ((20154092403 : Rat) / 549755813888)
def q11EdgeS002G022082F02AtanIndex : Nat := 0
theorem q11EdgeS002G022082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082F02AtanArgument = q11EdgeS002G022082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082F02AtanArgument = N3.frac (24604915610964351279589) (902018187450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (0 : Int) * 902018187450000000000 ≤ (24604915610964351279589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24604915610964351279589 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082F02AtanMagnitude = N3.frac (24604915610964351279589) (902018187450000000000) := rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24604915610964351279589 : Int) * 902018187450000000000 = (24604915610964351279589 : Int) * 902018187450000000000 := rfl
  have hBridge11 : q11EdgeS002G022082F02AtanArgument = q11EdgeS002G022082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082F02AtanMagnitude = q11EdgeS002G022082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G022082F02AtanMagnitude = N3.frac (24604915610964351279589) (902018187450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (1 : Int) * 902018187450000000000 < (24604915610964351279589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23702897423514351279588 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24604915610964351279589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24604915610964351279589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 902018187450000000000 * (24604915610964351279589 : Int) = (902018187450000000000 : Int) * 1 * (24604915610964351279589 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082F02AtanMagnitude) = N3.frac (902018187450000000000) (24604915610964351279589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082F02AtanReduced = N3.frac (902018187450000000000) (24604915610964351279589) := rfl
  have hInt14 : (24604915610964351279589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24604915610964351279589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (902018187450000000000 : Int) * 24604915610964351279589 = (902018187450000000000 : Int) * 24604915610964351279589 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082F02AtanMagnitude) = q11EdgeS002G022082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082F02AtanIndex_exact : atIdx q11EdgeS002G022082F02AtanReduced = q11EdgeS002G022082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G022082F02AtanReduced = N3.frac (902018187450000000000) (24604915610964351279589) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24604915610964351279589 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24604915610964351279588 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (902018187450000000000 : Int) * 8 < (1 : Int) * 24604915610964351279589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17388770111364351279588 rfl
  have hBridge13 : q11EdgeS002G022082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G022082F02AtanIndex]
theorem q11EdgeS002G022082F02AtanRatio_exact : (q11EdgeS002G022082F02AtanReduced - (q11EdgeS002G022082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082F02AtanReduced * ((q11EdgeS002G022082F02AtanIndex : Rat) / 4)) = q11EdgeS002G022082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G022082F02AtanReduced = N3.frac (902018187450000000000) (24604915610964351279589) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G022082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G022082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G022082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24604915610964351279589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24604915610964351279589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((902018187450000000000 : Int) * 1 - (0 : Int) * 24604915610964351279589) * (24604915610964351279589 : Int) = (902018187450000000000 : Int) * 24604915610964351279589 * 1 := rfl
  have hBridge16 : (q11EdgeS002G022082F02AtanReduced - ((q11EdgeS002G022082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (902018187450000000000) (24604915610964351279589) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24604915610964351279589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (902018187450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24604915610964351279589 * 1 := rfl
  have hBridge22 : (q11EdgeS002G022082F02AtanReduced * ((q11EdgeS002G022082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082F02AtanReduced * ((q11EdgeS002G022082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24604915610964351279589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24604915610964351279589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (902018187450000000000 : Int) * 1 * (24604915610964351279589 : Int) = (902018187450000000000 : Int) * 24604915610964351279589 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082F02AtanReduced - ((q11EdgeS002G022082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082F02AtanReduced * ((q11EdgeS002G022082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (902018187450000000000) (24604915610964351279589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082F02AtanRatio = N3.frac (902018187450000000000) (24604915610964351279589) := rfl
  have hInt35 : (24604915610964351279589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24604915610964351279589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (902018187450000000000 : Int) * 24604915610964351279589 = (902018187450000000000 : Int) * 24604915610964351279589 := rfl
  have hBridge38 : ((q11EdgeS002G022082F02AtanReduced - ((q11EdgeS002G022082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082F02AtanReduced * ((q11EdgeS002G022082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082F02AtanDown_exact : rdn q11EdgeS002G022082F02AtanRatio = q11EdgeS002G022082F02AtanDown := by
  have hBridge1 : q11EdgeS002G022082F02AtanRatio = N3.frac (902018187450000000000) (24604915610964351279589) := rfl
  have hInt2 : 0 < (24604915610964351279589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40308184805 : Int) * 24604915610964351279589 ≤ (902018187450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8526038966588363554855 rfl
  have hInt4 : (902018187450000000000 : Int) * 1099511627776 < ((40308184805 : Int)+1) * 24604915610964351279589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16078876644375987724733 rfl
  have hBridge5 : (rdn q11EdgeS002G022082F02AtanRatio) = N3.frac (40308184805) 1099511627776 := root129_rdn_cert (40308184805 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082F02AtanDown = N3.frac (40308184805) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40308184805 : Int) * 1099511627776 = (40308184805 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082F02AtanRatio) = q11EdgeS002G022082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082F02AtanUp_exact : rup q11EdgeS002G022082F02AtanRatio = q11EdgeS002G022082F02AtanUp := by
  have hBridge1 : q11EdgeS002G022082F02AtanRatio = N3.frac (902018187450000000000) (24604915610964351279589) := rfl
  have hInt2 : 0 < (24604915610964351279589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40308184806 : Int)-1) * 24604915610964351279589 < (902018187450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8526038966588363554854 rfl
  have hInt4 : (902018187450000000000 : Int) * 1099511627776 ≤ (40308184806 : Int) * 24604915610964351279589 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16078876644375987724734 rfl
  have hBridge5 : (rup q11EdgeS002G022082F02AtanRatio) = N3.frac (40308184806) 1099511627776 := root129_rup_cert (40308184806 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082F02AtanUp = N3.frac (20154092403) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40308184806 : Int) * 549755813888 = (20154092403 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082F02AtanRatio) = q11EdgeS002G022082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082F02AtanH0 : Rat := ((255528305525937040157627074270080113019559119258813948585035511181390466051692071416931661535781055508802312661014947222399 : Rat) / (99 * 2 ^ 400))
def q11EdgeS002G022082F02AtanH1 : Rat := ((70430787142721776439521443032703811713860027160788282076565930994504015031491388371528712046811113 : Rat) / (99 * 2 ^ 320))
def q11EdgeS002G022082F02AtanH2 : Rat := ((174750118408322695258977960742160511394560873670547564569271182723910470699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G022082F02AtanH3 : Rat := ((144537584854674172200311853694158420951098727429199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G022082F02AtanH4 : Rat := ((13283561267900454625775711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G022082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082F02AtanP1 : Rat := ((1624749762274032888025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G022082F02AtanP2 : Rat := ((2639811790009526383272676823819322188400625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G022082F02AtanP3 : Rat := ((4289033578266167217613757807674004337708927599486636424465015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G022082F02AtanP4 : Rat := ((6968606286673299817758632880734257022289347658919898694743018600834339247295500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G022082F02AtanP5 : Rat := ((11322241407653774956904237565135462832894780138335949317514922614328022965863552061867866423880484384765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G022082F02AtanP6 : Rat := ((18395809035494682351487325531479190868840404731246865301932042158236515063756031715018540407246203032673563607924489531494140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G022082F02AtanH6_exact : hsum (-q11EdgeS002G022082F02AtanDown ^ 2) 6 0 = q11EdgeS002G022082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G022082F02AtanDown = N3.frac (40308184805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40308184805 : Int) * (40308184805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1624749762274032888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F02AtanDown ^ 2) = (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) := pow_two q11EdgeS002G022082F02AtanDown
  have hBridge8 : (q11EdgeS002G022082F02AtanDown ^ 2) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F02AtanDown ^ 2)) = N3.frac (-1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082F02AtanH5_exact : hsum (-q11EdgeS002G022082F02AtanDown ^ 2) 5 1 = q11EdgeS002G022082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G022082F02AtanDown = N3.frac (40308184805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40308184805 : Int) * (40308184805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1624749762274032888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F02AtanDown ^ 2) = (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) := pow_two q11EdgeS002G022082F02AtanDown
  have hBridge8 : (q11EdgeS002G022082F02AtanDown ^ 2) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F02AtanDown ^ 2)) = N3.frac (-1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1624749762274032888025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH6)) = q11EdgeS002G022082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F02AtanDown ^ 2) 5 0 q11EdgeS002G022082F02AtanH6 q11EdgeS002G022082F02AtanH5 q11EdgeS002G022082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_552b5d423f4fb161 : q11EdgeS002G022082F02AtanH4 = N3.frac (13283561267900454625775711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F02AtanH4_exact : hsum (-q11EdgeS002G022082F02AtanDown ^ 2) 4 2 = q11EdgeS002G022082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G022082F02AtanDown = N3.frac (40308184805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40308184805 : Int) * (40308184805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1624749762274032888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F02AtanDown ^ 2) = (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) := pow_two q11EdgeS002G022082F02AtanDown
  have hBridge8 : (q11EdgeS002G022082F02AtanDown ^ 2) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F02AtanDown ^ 2)) = N3.frac (-1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F02AtanH4 = N3.frac (13283561267900454625775711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_552b5d423f4fb161
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1624749762274032888025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1624749762274032888025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH5) = N3.frac (-1624749762274032888025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1624749762274032888025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283561267900454625775711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH5)) = N3.frac (13283561267900454625775711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283561267900454625775711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283561267900454625775711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH5)) = q11EdgeS002G022082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F02AtanDown ^ 2) 4 1 q11EdgeS002G022082F02AtanH5 q11EdgeS002G022082F02AtanH4 q11EdgeS002G022082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3072a9d8b8aaccdf : q11EdgeS002G022082F02AtanH3 = N3.frac (144537584854674172200311853694158420951098727429199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F02AtanH3_exact : hsum (-q11EdgeS002G022082F02AtanDown ^ 2) 3 3 = q11EdgeS002G022082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G022082F02AtanDown = N3.frac (40308184805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40308184805 : Int) * (40308184805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1624749762274032888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F02AtanDown ^ 2) = (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) := pow_two q11EdgeS002G022082F02AtanDown
  have hBridge8 : (q11EdgeS002G022082F02AtanDown ^ 2) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F02AtanDown ^ 2)) = N3.frac (-1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F02AtanH3 = N3.frac (144537584854674172200311853694158420951098727429199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3072a9d8b8aaccdf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F02AtanH4 = N3.frac (13283561267900454625775711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_552b5d423f4fb161
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1624749762274032888025 : Int) * (13283561267900454625775711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-21582463012173814550420677821942570691227760775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH4) = N3.frac (-21582463012173814550420677821942570691227760775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-21582463012173814550420677821942570691227760775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144537584854674172200311853694158420951098727429199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH4)) = N3.frac (144537584854674172200311853694158420951098727429199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144537584854674172200311853694158420951098727429199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144537584854674172200311853694158420951098727429199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH4)) = q11EdgeS002G022082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F02AtanDown ^ 2) 3 2 q11EdgeS002G022082F02AtanH4 q11EdgeS002G022082F02AtanH3 q11EdgeS002G022082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3527c686a1d3b73f : q11EdgeS002G022082F02AtanH2 = N3.frac (174750118408322695258977960742160511394560873670547564569271182723910470699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F02AtanH2_exact : hsum (-q11EdgeS002G022082F02AtanDown ^ 2) 2 4 = q11EdgeS002G022082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G022082F02AtanDown = N3.frac (40308184805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40308184805 : Int) * (40308184805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1624749762274032888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F02AtanDown ^ 2) = (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) := pow_two q11EdgeS002G022082F02AtanDown
  have hBridge8 : (q11EdgeS002G022082F02AtanDown ^ 2) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F02AtanDown ^ 2)) = N3.frac (-1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F02AtanH2 = N3.frac (174750118408322695258977960742160511394560873670547564569271182723910470699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3527c686a1d3b73f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F02AtanH3 = N3.frac (144537584854674172200311853694158420951098727429199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3072a9d8b8aaccdf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1624749762274032888025 : Int) * (144537584854674172200311853694158420951098727429199 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-33548200947470673953698366277684334472006424027742456953566240811777425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH3) = N3.frac (-33548200947470673953698366277684334472006424027742456953566240811777425) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-33548200947470673953698366277684334472006424027742456953566240811777425 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174750118408322695258977960742160511394560873670547564569271182723910470699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH3)) = N3.frac (174750118408322695258977960742160511394560873670547564569271182723910470699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174750118408322695258977960742160511394560873670547564569271182723910470699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174750118408322695258977960742160511394560873670547564569271182723910470699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH3)) = q11EdgeS002G022082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F02AtanDown ^ 2) 2 3 q11EdgeS002G022082F02AtanH3 q11EdgeS002G022082F02AtanH2 q11EdgeS002G022082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1ea9120104fe6704 : q11EdgeS002G022082F02AtanH1 = N3.frac (70430787142721776439521443032703811713860027160788282076565930994504015031491388371528712046811113) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F02AtanH1_exact : hsum (-q11EdgeS002G022082F02AtanDown ^ 2) 1 5 = q11EdgeS002G022082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G022082F02AtanDown = N3.frac (40308184805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40308184805 : Int) * (40308184805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1624749762274032888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F02AtanDown ^ 2) = (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) := pow_two q11EdgeS002G022082F02AtanDown
  have hBridge8 : (q11EdgeS002G022082F02AtanDown ^ 2) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F02AtanDown ^ 2)) = N3.frac (-1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F02AtanH1 = N3.frac (70430787142721776439521443032703811713860027160788282076565930994504015031491388371528712046811113) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ea9120104fe6704
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F02AtanH2 = N3.frac (174750118408322695258977960742160511394560873670547564569271182723910470699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3527c686a1d3b73f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1624749762274032888025 : Int) * (174750118408322695258977960742160511394560873670547564569271182723910470699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-56785042668256279514273270891408068029222076981259331686442063629235919269749779229036822095895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH2) = N3.frac (-56785042668256279514273270891408068029222076981259331686442063629235919269749779229036822095895) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-56785042668256279514273270891408068029222076981259331686442063629235919269749779229036822095895 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70430787142721776439521443032703811713860027160788282076565930994504015031491388371528712046811113 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH2)) = N3.frac (70430787142721776439521443032703811713860027160788282076565930994504015031491388371528712046811113) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70430787142721776439521443032703811713860027160788282076565930994504015031491388371528712046811113 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70430787142721776439521443032703811713860027160788282076565930994504015031491388371528712046811113 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH2)) = q11EdgeS002G022082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F02AtanDown ^ 2) 1 4 q11EdgeS002G022082F02AtanH2 q11EdgeS002G022082F02AtanH1 q11EdgeS002G022082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_27885f5e4bc01569 : q11EdgeS002G022082F02AtanH0 = N3.frac (255528305525937040157627074270080113019559119258813948585035511181390466051692071416931661535781055508802312661014947222399) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F02AtanH0_exact : hsum (-q11EdgeS002G022082F02AtanDown ^ 2) 0 6 = q11EdgeS002G022082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G022082F02AtanDown = N3.frac (40308184805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40308184805 : Int) * (40308184805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1624749762274032888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F02AtanDown ^ 2) = (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) := pow_two q11EdgeS002G022082F02AtanDown
  have hBridge8 : (q11EdgeS002G022082F02AtanDown ^ 2) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F02AtanDown ^ 2)) = N3.frac (-1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F02AtanH0 = N3.frac (255528305525937040157627074270080113019559119258813948585035511181390466051692071416931661535781055508802312661014947222399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27885f5e4bc01569
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F02AtanH1 = N3.frac (70430787142721776439521443032703811713860027160788282076565930994504015031491388371528712046811113) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ea9120104fe6704
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1624749762274032888025 : Int) * (70430787142721776439521443032703811713860027160788282076565930994504015031491388371528712046811113 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-114432404666910218308923758218062539081754231279179185199765116133648527975206851403228438952589803352101364287054621825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH1) = N3.frac (-114432404666910218308923758218062539081754231279179185199765116133648527975206851403228438952589803352101364287054621825) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-114432404666910218308923758218062539081754231279179185199765116133648527975206851403228438952589803352101364287054621825 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255528305525937040157627074270080113019559119258813948585035511181390466051692071416931661535781055508802312661014947222399 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH1)) = N3.frac (255528305525937040157627074270080113019559119258813948585035511181390466051692071416931661535781055508802312661014947222399) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255528305525937040157627074270080113019559119258813948585035511181390466051692071416931661535781055508802312661014947222399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255528305525937040157627074270080113019559119258813948585035511181390466051692071416931661535781055508802312661014947222399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082F02AtanDown ^ 2)) * q11EdgeS002G022082F02AtanH1)) = q11EdgeS002G022082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F02AtanDown ^ 2) 0 5 q11EdgeS002G022082F02AtanH1 q11EdgeS002G022082F02AtanH0 q11EdgeS002G022082F02AtanH1_exact hBridge33
theorem q11EdgeS002G022082F02AtanP0_exact : (q11EdgeS002G022082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G022082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0159e8b6031acc59 : q11EdgeS002G022082F02AtanP1 = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F02AtanP1_exact : (q11EdgeS002G022082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G022082F02AtanP1 = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0159e8b6031acc59
  have hBridge2 : q11EdgeS002G022082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082F02AtanDown = N3.frac (40308184805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40308184805 : Int) * (40308184805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1624749762274032888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F02AtanDown ^ 2) = (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) := pow_two q11EdgeS002G022082F02AtanDown
  have hBridge10 : (q11EdgeS002G022082F02AtanDown ^ 2) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1624749762274032888025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1624749762274032888025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F02AtanP0 * (q11EdgeS002G022082F02AtanDown ^ 2)) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1624749762274032888025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1624749762274032888025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F02AtanP0 * (q11EdgeS002G022082F02AtanDown ^ 2)) = q11EdgeS002G022082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F02AtanDown ^ 2) 0 q11EdgeS002G022082F02AtanP0 q11EdgeS002G022082F02AtanP1 q11EdgeS002G022082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_166a3d1078cebe7d : q11EdgeS002G022082F02AtanP2 = N3.frac (2639811790009526383272676823819322188400625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F02AtanP2_exact : (q11EdgeS002G022082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G022082F02AtanP2 = N3.frac (2639811790009526383272676823819322188400625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_166a3d1078cebe7d
  have hBridge2 : q11EdgeS002G022082F02AtanP1 = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0159e8b6031acc59
  have hBridge3 : q11EdgeS002G022082F02AtanDown = N3.frac (40308184805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40308184805 : Int) * (40308184805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1624749762274032888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F02AtanDown ^ 2) = (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) := pow_two q11EdgeS002G022082F02AtanDown
  have hBridge10 : (q11EdgeS002G022082F02AtanDown ^ 2) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1624749762274032888025 : Int) * (1624749762274032888025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2639811790009526383272676823819322188400625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F02AtanP1 * (q11EdgeS002G022082F02AtanDown ^ 2)) = N3.frac (2639811790009526383272676823819322188400625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2639811790009526383272676823819322188400625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2639811790009526383272676823819322188400625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F02AtanP1 * (q11EdgeS002G022082F02AtanDown ^ 2)) = q11EdgeS002G022082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F02AtanDown ^ 2) 1 q11EdgeS002G022082F02AtanP1 q11EdgeS002G022082F02AtanP2 q11EdgeS002G022082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_58c3c45a46d9b37d : q11EdgeS002G022082F02AtanP3 = N3.frac (4289033578266167217613757807674004337708927599486636424465015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F02AtanP3_exact : (q11EdgeS002G022082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G022082F02AtanP3 = N3.frac (4289033578266167217613757807674004337708927599486636424465015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58c3c45a46d9b37d
  have hBridge2 : q11EdgeS002G022082F02AtanP2 = N3.frac (2639811790009526383272676823819322188400625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_166a3d1078cebe7d
  have hBridge3 : q11EdgeS002G022082F02AtanDown = N3.frac (40308184805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40308184805 : Int) * (40308184805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1624749762274032888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F02AtanDown ^ 2) = (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) := pow_two q11EdgeS002G022082F02AtanDown
  have hBridge10 : (q11EdgeS002G022082F02AtanDown ^ 2) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2639811790009526383272676823819322188400625 : Int) * (1624749762274032888025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4289033578266167217613757807674004337708927599486636424465015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F02AtanP2 * (q11EdgeS002G022082F02AtanDown ^ 2)) = N3.frac (4289033578266167217613757807674004337708927599486636424465015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4289033578266167217613757807674004337708927599486636424465015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4289033578266167217613757807674004337708927599486636424465015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F02AtanP2 * (q11EdgeS002G022082F02AtanDown ^ 2)) = q11EdgeS002G022082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F02AtanDown ^ 2) 2 q11EdgeS002G022082F02AtanP2 q11EdgeS002G022082F02AtanP3 q11EdgeS002G022082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_009d7b1a3a797bb8 : q11EdgeS002G022082F02AtanP4 = N3.frac (6968606286673299817758632880734257022289347658919898694743018600834339247295500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F02AtanP4_exact : (q11EdgeS002G022082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G022082F02AtanP4 = N3.frac (6968606286673299817758632880734257022289347658919898694743018600834339247295500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_009d7b1a3a797bb8
  have hBridge2 : q11EdgeS002G022082F02AtanP3 = N3.frac (4289033578266167217613757807674004337708927599486636424465015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58c3c45a46d9b37d
  have hBridge3 : q11EdgeS002G022082F02AtanDown = N3.frac (40308184805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40308184805 : Int) * (40308184805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1624749762274032888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F02AtanDown ^ 2) = (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) := pow_two q11EdgeS002G022082F02AtanDown
  have hBridge10 : (q11EdgeS002G022082F02AtanDown ^ 2) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4289033578266167217613757807674004337708927599486636424465015625 : Int) * (1624749762274032888025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6968606286673299817758632880734257022289347658919898694743018600834339247295500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F02AtanP3 * (q11EdgeS002G022082F02AtanDown ^ 2)) = N3.frac (6968606286673299817758632880734257022289347658919898694743018600834339247295500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6968606286673299817758632880734257022289347658919898694743018600834339247295500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6968606286673299817758632880734257022289347658919898694743018600834339247295500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F02AtanP3 * (q11EdgeS002G022082F02AtanDown ^ 2)) = q11EdgeS002G022082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F02AtanDown ^ 2) 3 q11EdgeS002G022082F02AtanP3 q11EdgeS002G022082F02AtanP4 q11EdgeS002G022082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c608f261b598d8fb : q11EdgeS002G022082F02AtanP5 = N3.frac (11322241407653774956904237565135462832894780138335949317514922614328022965863552061867866423880484384765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F02AtanP5_exact : (q11EdgeS002G022082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G022082F02AtanP5 = N3.frac (11322241407653774956904237565135462832894780138335949317514922614328022965863552061867866423880484384765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c608f261b598d8fb
  have hBridge2 : q11EdgeS002G022082F02AtanP4 = N3.frac (6968606286673299817758632880734257022289347658919898694743018600834339247295500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_009d7b1a3a797bb8
  have hBridge3 : q11EdgeS002G022082F02AtanDown = N3.frac (40308184805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40308184805 : Int) * (40308184805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1624749762274032888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F02AtanDown ^ 2) = (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) := pow_two q11EdgeS002G022082F02AtanDown
  have hBridge10 : (q11EdgeS002G022082F02AtanDown ^ 2) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6968606286673299817758632880734257022289347658919898694743018600834339247295500390625 : Int) * (1624749762274032888025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11322241407653774956904237565135462832894780138335949317514922614328022965863552061867866423880484384765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F02AtanP4 * (q11EdgeS002G022082F02AtanDown ^ 2)) = N3.frac (11322241407653774956904237565135462832894780138335949317514922614328022965863552061867866423880484384765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11322241407653774956904237565135462832894780138335949317514922614328022965863552061867866423880484384765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11322241407653774956904237565135462832894780138335949317514922614328022965863552061867866423880484384765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F02AtanP4 * (q11EdgeS002G022082F02AtanDown ^ 2)) = q11EdgeS002G022082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F02AtanDown ^ 2) 4 q11EdgeS002G022082F02AtanP4 q11EdgeS002G022082F02AtanP5 q11EdgeS002G022082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0d3f5936d816daf5 : q11EdgeS002G022082F02AtanP6 = N3.frac (18395809035494682351487325531479190868840404731246865301932042158236515063756031715018540407246203032673563607924489531494140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F02AtanP6_exact : (q11EdgeS002G022082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G022082F02AtanP6 = N3.frac (18395809035494682351487325531479190868840404731246865301932042158236515063756031715018540407246203032673563607924489531494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0d3f5936d816daf5
  have hBridge2 : q11EdgeS002G022082F02AtanP5 = N3.frac (11322241407653774956904237565135462832894780138335949317514922614328022965863552061867866423880484384765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c608f261b598d8fb
  have hBridge3 : q11EdgeS002G022082F02AtanDown = N3.frac (40308184805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40308184805 : Int) * (40308184805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1624749762274032888025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F02AtanDown ^ 2) = (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanDown) := pow_two q11EdgeS002G022082F02AtanDown
  have hBridge10 : (q11EdgeS002G022082F02AtanDown ^ 2) = N3.frac (1624749762274032888025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11322241407653774956904237565135462832894780138335949317514922614328022965863552061867866423880484384765625 : Int) * (1624749762274032888025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18395809035494682351487325531479190868840404731246865301932042158236515063756031715018540407246203032673563607924489531494140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F02AtanP5 * (q11EdgeS002G022082F02AtanDown ^ 2)) = N3.frac (18395809035494682351487325531479190868840404731246865301932042158236515063756031715018540407246203032673563607924489531494140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18395809035494682351487325531479190868840404731246865301932042158236515063756031715018540407246203032673563607924489531494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18395809035494682351487325531479190868840404731246865301932042158236515063756031715018540407246203032673563607924489531494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F02AtanP5 * (q11EdgeS002G022082F02AtanDown ^ 2)) = q11EdgeS002G022082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F02AtanDown ^ 2) 5 q11EdgeS002G022082F02AtanP5 q11EdgeS002G022082F02AtanP6 q11EdgeS002G022082F02AtanP5_exact hBridge19
def q11EdgeS002G022082F02AtanSeries : QI := ⟨((161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785 : Rat) / (1287 * 2 ^ 520)), ((161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS002G022082F02AtanShifted : QI := ⟨((161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785 : Rat) / (1287 * 2 ^ 520)), ((161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS002G022082F02AtanPositive : QI := ⟨((646316071338512710538728781557886304623625439902101124432091441112162169505154470597035736731193519528674299287716949429169468861389180529454603588313835282108697705760812401 : Rat) / (122737884521484375 * 2 ^ 520)), ((646316071338895867367910595673488762398242219374059125230859061279042741927742235110348050474718795721837590943883563013702500069857123981959993208220795576520257472151294607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G022082F02AtanValue : QI := ⟨((1686818684375 : Rat) / 1099511627776), ((1686818684377 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f3492fa29f639b70 : q11EdgeS002G022082F02AtanSeries.lo = N3.frac (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6dbd1cb51c3fed3 : q11EdgeS002G022082F02AtanSeries.hi = N3.frac (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F02AtanSeries_exact : atser q11EdgeS002G022082F02AtanRatio = q11EdgeS002G022082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082F02AtanRatio q11EdgeS002G022082F02AtanDown q11EdgeS002G022082F02AtanUp q11EdgeS002G022082F02AtanH0 q11EdgeS002G022082F02AtanP6 q11EdgeS002G022082F02AtanSeries
    q11EdgeS002G022082F02AtanDown_exact q11EdgeS002G022082F02AtanUp_exact q11EdgeS002G022082F02AtanH0_exact q11EdgeS002G022082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F02AtanDown = N3.frac (40308184805) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082F02AtanUp = N3.frac (20154092403) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G022082F02AtanH0 = N3.frac (255528305525937040157627074270080113019559119258813948585035511181390466051692071416931661535781055508802312661014947222399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27885f5e4bc01569
  have hBridge7 : q11EdgeS002G022082F02AtanP6 = N3.frac (18395809035494682351487325531479190868840404731246865301932042158236515063756031715018540407246203032673563607924489531494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0d3f5936d816daf5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (40308184805 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40308184805 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G022082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (40308184805 : Int) * (255528305525937040157627074270080113019559119258813948585035511181390466051692071416931661535781055508802312661014947222399 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (10299882162047972935468338439949849677747675558707307264677379642187130782476682697626939619239972905466766922951581811507780327447195 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanH0) = N3.frac (10299882162047972935468338439949849677747675558707307264677379642187130782476682697626939619239972905466766922951581811507780327447195) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40308184805 : Int) * (18395809035494682351487325531479190868840404731246865301932042158236515063756031715018540407246203032673563607924489531494140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (741501670240208460818523084138058070553087549958095004667218878865248502089044483802408420736639912975557455146142886520753688087158203125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanP6) = N3.frac (741501670240208460818523084138058070553087549958095004667218878865248502089044483802408420736639912975557455146142886520753688087158203125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (741501670240208460818523084138058070553087549958095004667218878865248502089044483802408420736639912975557455146142886520753688087158203125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (741501670240208460818523084138058070553087549958095004667218878865248502089044483802408420736639912975557455146142886520753688087158203125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanP6) / (13 : Rat)) = N3.frac (741501670240208460818523084138058070553087549958095004667218878865248502089044483802408420736639912975557455146142886520753688087158203125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((10299882162047972935468338439949849677747675558707307264677379642187130782476682697626939619239972905466766922951581811507780327447195 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (741501670240208460818523084138058070553087549958095004667218878865248502089044483802408420736639912975557455146142886520753688087158203125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanH0) - ((q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanP6) / (13 : Rat))) = N3.frac (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((10299882162047972935468338439949849677747675558707307264677379642187130782476682697626939619239972905466766922951581811507780327447195 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (741501670240208460818523084138058070553087549958095004667218878865248502089044483802408420736639912975557455146142886520753688087158203125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (161873315300943278198115624327672287473097200057069616912125672850597590215844382131914540636241715133077933761810653471610274105448785304938064656398307001535 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanH0) + ((q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanP6) / (13 : Rat))) = N3.frac (161873315300943278198115624327672287473097200057069616912125672850597590215844382131914540636241715133077933761810653471610274105448785304938064656398307001535) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20154092403 : Int) * 1099511627776 - (40308184805 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G022082F02AtanUp - q11EdgeS002G022082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((161873315300943278198115624327672287473097200057069616912125672850597590215844382131914540636241715133077933761810653471610274105448785304938064656398307001535 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanH0) + ((q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G022082F02AtanUp - q11EdgeS002G022082F02AtanDown)) = N3.frac (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G022082F02AtanSeries.lo = N3.frac (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3492fa29f639b70
  have hBridge52 : q11EdgeS002G022082F02AtanSeries.hi = N3.frac (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6dbd1cb51c3fed3
  have hInt53 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanH0) - ((q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanP6) / (13 : Rat))) = q11EdgeS002G022082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanH0) + ((q11EdgeS002G022082F02AtanDown * q11EdgeS002G022082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G022082F02AtanUp - q11EdgeS002G022082F02AtanDown)) = q11EdgeS002G022082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dcbefff56a78bf60 : q11EdgeS002G022082F02AtanShifted.lo = N3.frac (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ddff774025be9288 : q11EdgeS002G022082F02AtanShifted.hi = N3.frac (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F02AtanShifted_exact : atanS q11EdgeS002G022082F02AtanReduced = q11EdgeS002G022082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082F02AtanReduced q11EdgeS002G022082F02AtanRatio q11EdgeS002G022082F02AtanIndex q11EdgeS002G022082F02AtanSeries q11EdgeS002G022082F02AtanShifted
    q11EdgeS002G022082F02AtanIndex_exact q11EdgeS002G022082F02AtanRatio_exact q11EdgeS002G022082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F02AtanSeries.lo = N3.frac (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3492fa29f639b70
  have hBridge5 : q11EdgeS002G022082F02AtanSeries.hi = N3.frac (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6dbd1cb51c3fed3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G022082F02AtanSeries.lo) = N3.frac (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G022082F02AtanSeries.hi) = N3.frac (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G022082F02AtanShifted.lo = N3.frac (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcbefff56a78bf60
  have hBridge17 : q11EdgeS002G022082F02AtanShifted.hi = N3.frac (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddff774025be9288
  have hInt18 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G022082F02AtanSeries.lo) = q11EdgeS002G022082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G022082F02AtanSeries.hi) = q11EdgeS002G022082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G022082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a9979ef449fc174e : q11EdgeS002G022082F02AtanPositive.lo = N3.frac (646316071338512710538728781557886304623625439902101124432091441112162169505154470597035736731193519528674299287716949429169468861389180529454603588313835282108697705760812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e27a33b999ab7110 : q11EdgeS002G022082F02AtanPositive.hi = N3.frac (646316071338895867367910595673488762398242219374059125230859061279042741927742235110348050474718795721837590943883563013702500069857123981959993208220795576520257472151294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F02AtanPositive_exact : atanP q11EdgeS002G022082F02AtanMagnitude = q11EdgeS002G022082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082F02AtanMagnitude q11EdgeS002G022082F02AtanReduced q11EdgeS002G022082F02AtanShifted q11EdgeS002G022082F02AtanPositive
    q11EdgeS002G022082F02AtanReduced_exact q11EdgeS002G022082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F02AtanMagnitude = N3.frac (24604915610964351279589) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (1 : Int) * 902018187450000000000 < (24604915610964351279589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23702897423514351279588 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082F02AtanShifted.lo = N3.frac (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcbefff56a78bf60
  have hBridge24 : q11EdgeS002G022082F02AtanShifted.hi = N3.frac (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddff774025be9288
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (161873315304960968582372306329460403107841005092568062721735490721753325222882235559775578989336549087720647928693350731963524429115226849637308679587502458047 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (646316071338512710538728781557886304623625439902101124432091441112162169505154470597035736731193519528674299287716949429169468861389180529454603588313835282108697705760812401 : Int) * 100000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082F02AtanShifted.hi) = N3.frac (646316071338512710538728781557886304623625439902101124432091441112162169505154470597035736731193519528674299287716949429169468861389180529454603588313835282108697705760812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (161873315300943278051298293620111012231029629397734118942614337958894779291735044116595337222610907340201066455955950702449897986512493773828834415140982782785 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (646316071338895867367910595673488762398242219374059125230859061279042741927742235110348050474718795721837590943883563013702500069857123981959993208220795576520257472151294607 : Int) * 200000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082F02AtanShifted.lo) = N3.frac (646316071338895867367910595673488762398242219374059125230859061279042741927742235110348050474718795721837590943883563013702500069857123981959993208220795576520257472151294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082F02AtanPositive.lo = N3.frac (646316071338512710538728781557886304623625439902101124432091441112162169505154470597035736731193519528674299287716949429169468861389180529454603588313835282108697705760812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9979ef449fc174e
  have hBridge46 : q11EdgeS002G022082F02AtanPositive.hi = N3.frac (646316071338895867367910595673488762398242219374059125230859061279042741927742235110348050474718795721837590943883563013702500069857123981959993208220795576520257472151294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e27a33b999ab7110
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (646316071338512710538728781557886304623625439902101124432091441112162169505154470597035736731193519528674299287716949429169468861389180529454603588313835282108697705760812401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (646316071338512710538728781557886304623625439902101124432091441112162169505154470597035736731193519528674299287716949429169468861389180529454603588313835282108697705760812401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082F02AtanShifted.hi) = q11EdgeS002G022082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (646316071338895867367910595673488762398242219374059125230859061279042741927742235110348050474718795721837590943883563013702500069857123981959993208220795576520257472151294607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (646316071338895867367910595673488762398242219374059125230859061279042741927742235110348050474718795721837590943883563013702500069857123981959993208220795576520257472151294607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082F02AtanShifted.lo) = q11EdgeS002G022082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082F02AtanValue_exact : atanI q11EdgeS002G022082F02AtanArgument = q11EdgeS002G022082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082F02AtanArgument q11EdgeS002G022082F02AtanMagnitude q11EdgeS002G022082F02AtanPositive q11EdgeS002G022082F02AtanValue
    q11EdgeS002G022082F02AtanMagnitude_exact q11EdgeS002G022082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F02AtanArgument = N3.frac (24604915610964351279589) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (0 : Int) * 902018187450000000000 ≤ (24604915610964351279589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24604915610964351279589 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082F02AtanPositive.lo = N3.frac (646316071338512710538728781557886304623625439902101124432091441112162169505154470597035736731193519528674299287716949429169468861389180529454603588313835282108697705760812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9979ef449fc174e
  have hBridge10 : q11EdgeS002G022082F02AtanPositive.hi = N3.frac (646316071338895867367910595673488762398242219374059125230859061279042741927742235110348050474718795721837590943883563013702500069857123981959993208220795576520257472151294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e27a33b999ab7110
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1686818684375 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (646316071338512710538728781557886304623625439902101124432091441112162169505154470597035736731193519528674299287716949429169468861389180529454603588313835282108697705760812401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 60659398041675602278077946578931263428747383932658830387949653377978887698270210697799943873755384505625049755884930002180413897124867357887959948234384228587535535676850176 rfl
  have hInt13 : (646316071338512710538728781557886304623625439902101124432091441112162169505154470597035736731193519528674299287716949429169468861389180529454603588313835282108697705760812401 : Int) * 1099511627776 < ((1686818684375 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 360625973194557856392619567402780747461534447393083608018549945695993531899011404515676917008588480519694066491332051136705847020330582728075421552518306971412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G022082F02AtanPositive.lo) = N3.frac (1686818684375) 1099511627776 := root129_rdn_cert (1686818684375 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1686818684377 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (646316071338895867367910595673488762398242219374059125230859061279042741927742235110348050474718795721837590943883563013702500069857123981959993208220795576520257472151294607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 60659415752629360110092619272420984353828756766610656429993002854135178353979101092615690736362930922298144104175269725291053558991703668920425428135967843696921888300204031 rfl
  have hInt17 : (646316071338895867367910595673488762398242219374059125230859061279042741927742235110348050474718795721837590943883563013702500069857123981959993208220795576520257472151294607 : Int) * 1099511627776 ≤ (1686818684377 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 360625955483604098560604894709291026536453074559131781976506596219837241243302514120861170145980934103020972143041711413595207358463746417042956072616723356303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G022082F02AtanPositive.hi) = N3.frac (1686818684377) 1099511627776 := root129_rup_cert (1686818684377 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082F02AtanValue.lo = N3.frac (1686818684375) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G022082F02AtanValue.hi = N3.frac (1686818684377) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686818684375 : Int) * 1099511627776 = (1686818684375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082F02AtanPositive.lo) = q11EdgeS002G022082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686818684377 : Int) * 1099511627776 = (1686818684377 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082F02AtanPositive.hi) = q11EdgeS002G022082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082F02 : EV := ⟨⟨((1732124602145 : Rat) / 549755813888), ((3464249204421 : Rat) / 1099511627776)⟩, ⟨((1746016689411 : Rat) / 1099511627776), ((3492033378875 : Rat) / 2199023255552)⟩, ⟨((1686818684375 : Rat) / 1099511627776), ((1686818684377 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G022082F02AtU_exact : edge q11EdgeS002G022082F02U q11EdgeS002G022082Y = q11EdgeS002G022082F02 := by
  refine q11Edge082_exact q11EdgeS002G022082F02U q11EdgeS002G022082Y q11EdgeS002G022082F02LogArgument q11EdgeS002G022082F02AtanArgument q11EdgeS002G022082F02LogValue q11EdgeS002G022082F02AtanValue q11EdgeS002G022082F02
    q11EdgeS002G022082F02LogArgument_exact q11EdgeS002G022082F02AtanArgument_exact q11EdgeS002G022082F02LogValue_exact q11EdgeS002G022082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F02U = N3.frac (24604915610964351279589) (5031030560458060805000) := rfl
  have hBridge5 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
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
  have hInt17 : 0 < (5031030560458060805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5031030560458060804999 rfl
  have hInt18 : (0 : Int) * 5031030560458060805000 ≤ (24604915610964351279589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24604915610964351279589 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082F02LogValue.lo = N3.frac (1746016689411) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G022082F02LogValue.hi = N3.frac (3492033378875) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1746016689411 : Int) * (1099511627776 : Int) = (1746016689411 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F02LogValue.lo) = N3.frac (1746016689411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3492033378875 : Int) * (2199023255552 : Int) = (3492033378875 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F02LogValue.hi) = N3.frac (3492033378875) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082F02AtanValue.lo = N3.frac (1686818684375) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G022082F02AtanValue.hi = N3.frac (1686818684377) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1746016689411 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (646505061635 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F02LogValue.lo) - (1 : Rat)) = N3.frac (646505061635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1106335320184008803177186983936000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24604915610964351279589 : Int) * (646505061635 : Int) * (1106335320184008803177186983936000 : Int) = (3181440496718096321159695512493603 : Int) * 5031030560458060805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F02LogValue.lo) - (1 : Rat))) = N3.frac (3181440496718096321159695512493603) (1106335320184008803177186983936000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (1686818684375 : Int) * (8643244688937568774821773312 : Int) = (2377408019119892400146484375 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082F02AtanValue.lo) = N3.frac (2377408019119892400146484375) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1106335320184008803177186983936000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1106335320184008803177186983936000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3181440496718096321159695512493603 : Int) * 8643244688937568774821773312 + (2377408019119892400146484375 : Int) * 1106335320184008803177186983936000) * (1106335320184008803177186983936000 : Int) = (3485748723165442548378445512493603 : Int) * 1106335320184008803177186983936000 * 8643244688937568774821773312 := rfl
  have hBridge57 : ((q11EdgeS002G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F02AtanValue.lo)) = N3.frac (3485748723165442548378445512493603) (1106335320184008803177186983936000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3492033378875 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1293010123323 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F02LogValue.hi) - (1 : Rat)) = N3.frac (1293010123323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24604915610964351279589 : Int) * (1293010123323 : Int) * (11063353201840088031771869839360000 : Int) = (31814404968485023738978065742754247 : Int) * 5031030560458060805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F02LogValue.hi) - (1 : Rat))) = N3.frac (31814404968485023738978065742754247) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (1686818684377 : Int) * (8643244688937568774821773312 : Int) = (2377408019122711206982265625 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082F02AtanValue.hi) = N3.frac (2377408019122711206982265625) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31814404968485023738978065742754247 : Int) * 8643244688937568774821773312 + (2377408019122711206982265625 : Int) * 11063353201840088031771869839360000) * (11063353201840088031771869839360000 : Int) = (34857487232962094083915365742754247 : Int) * 11063353201840088031771869839360000 * 8643244688937568774821773312 := rfl
  have hBridge77 : ((q11EdgeS002G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F02AtanValue.hi)) = N3.frac (34857487232962094083915365742754247) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1106335320184008803177186983936000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3464249204290 : Int) * 1106335320184008803177186983936000 ≤ (3485748723165442548378445512493603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 374462930069021733530967031676928 rfl
  have hInt80 : (3485748723165442548378445512493603 : Int) * 1099511627776 < ((3464249204290 : Int)+1) * 1106335320184008803177186983936000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731872390114987069646219952259071 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F02AtanValue.lo))) = N3.frac (3464249204290) 1099511627776 := root129_rdn_cert (3464249204290 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11063353201840088031771869839360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3464249204421 : Int)-1) * 11063353201840088031771869839360000 < (34857487232962094083915365742754247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3305544182979553295436194535964671 rfl
  have hInt84 : (34857487232962094083915365742754247 : Int) * 1099511627776 ≤ (3464249204421 : Int) * 11063353201840088031771869839360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7757809018860534736335675303395328 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F02AtanValue.hi))) = N3.frac (3464249204421) 1099511627776 := root129_rup_cert (3464249204421 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082F02.g.lo = N3.frac (1732124602145) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3464249204290 : Int) * 549755813888 = (1732124602145 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F02AtanValue.lo))) = q11EdgeS002G022082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082F02.g.hi = N3.frac (3464249204421) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3464249204421 : Int) * 1099511627776 = (3464249204421 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F02AtanValue.hi))) = q11EdgeS002G022082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082F02.l.lo = N3.frac (1746016689411) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1746016689411 : Int) * 1099511627776 = (1746016689411 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F02LogValue.lo) = q11EdgeS002G022082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082F02.l.hi = N3.frac (3492033378875) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3492033378875 : Int) * 2199023255552 = (3492033378875 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F02LogValue.hi) = q11EdgeS002G022082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082F02.a.lo = N3.frac (1686818684375) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1686818684375 : Int) * 1099511627776 = (1686818684375 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G022082F02AtanValue.lo = q11EdgeS002G022082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082F02.a.hi = N3.frac (1686818684377) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1686818684377 : Int) * 1099511627776 = (1686818684377 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G022082F02AtanValue.hi = q11EdgeS002G022082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082F02_exact : edge (q11EdgeS002G022082X + frequencyEdge 2) q11EdgeS002G022082Y = q11EdgeS002G022082F02 := by
  rw [q11EdgeS002G022082F02U_exact]
  exact q11EdgeS002G022082F02AtU_exact

end Li2Lean.P0.Q11Data
end
