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
def q11EdgeS002G022082E2U : Rat := ((1965278088903077657089 : Rat) / 5031030560458060805000)
def q11EdgeS002G022082E2LogArgument : Rat := ((4675954777213116544796828386397357471953921 : Rat) / 25311268500262949416796221301077248025000000)
def q11EdgeS002G022082E2AtanArgument : Rat := ((1965278088903077657089 : Rat) / 902018187450000000000)
theorem q11EdgeS002G022082E2U_exact : q11EdgeS002G022082X - 2 = q11EdgeS002G022082E2U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027339209819199267089 : Int) * 1 - (2 : Int) * 5031030560458060805000) * (5031030560458060805000 : Int) = (1965278088903077657089 : Int) * 5031030560458060805000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082X - (2 : Rat)) = N3.frac (1965278088903077657089) (5031030560458060805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G022082E2U = N3.frac (1965278088903077657089) (5031030560458060805000) := rfl
  have hInt9 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1965278088903077657089 : Int) * 5031030560458060805000 = (1965278088903077657089 : Int) * 5031030560458060805000 := rfl
  have hBridge12 : (q11EdgeS002G022082X - (2 : Rat)) = q11EdgeS002G022082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G022082E2LogArgument_exact : q11EdgeS002G022082E2U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082E2LogArgument := by
  have hBridge1 : q11EdgeS002G022082E2U = N3.frac (1965278088903077657089) (5031030560458060805000) := rfl
  have hInt2 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965278088903077657089 : Int) * (1965278088903077657089 : Int) * (25311268500262949416796221301077248025000000 : Int) = (3862317966722533207294328386397357471953921 : Int) * 5031030560458060805000 * 5031030560458060805000 := rfl
  have hBridge6 : (q11EdgeS002G022082E2U * q11EdgeS002G022082E2U) = N3.frac (3862317966722533207294328386397357471953921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E2U ^ 2) = (q11EdgeS002G022082E2U * q11EdgeS002G022082E2U) := pow_two q11EdgeS002G022082E2U
  have hBridge8 : (q11EdgeS002G022082E2U ^ 2) = N3.frac (3862317966722533207294328386397357471953921) (25311268500262949416796221301077248025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3862317966722533207294328386397357471953921 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 25311268500262949416796221301077248025000000) * (25311268500262949416796221301077248025000000 : Int) = (4675954777213116544796828386397357471953921 : Int) * 25311268500262949416796221301077248025000000 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082E2U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (4675954777213116544796828386397357471953921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082E2LogArgument = N3.frac (4675954777213116544796828386397357471953921) (25311268500262949416796221301077248025000000) := rfl
  have hInt23 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4675954777213116544796828386397357471953921 : Int) * 25311268500262949416796221301077248025000000 = (4675954777213116544796828386397357471953921 : Int) * 25311268500262949416796221301077248025000000 := rfl
  have hBridge26 : ((q11EdgeS002G022082E2U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082E2AtanArgument_exact : q11EdgeS002G022082E2U / q11EdgeS002G022082Y = q11EdgeS002G022082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G022082E2U = N3.frac (1965278088903077657089) (5031030560458060805000) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1965278088903077657089 : Int) * 1006206112091612161 * (902018187450000000000 : Int) = (1965278088903077657089 : Int) * 5031030560458060805000 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082E2U / q11EdgeS002G022082Y) = N3.frac (1965278088903077657089) (902018187450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082E2AtanArgument = N3.frac (1965278088903077657089) (902018187450000000000) := rfl
  have hInt10 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1965278088903077657089 : Int) * 902018187450000000000 = (1965278088903077657089 : Int) * 902018187450000000000 := rfl
  have hBridge13 : (q11EdgeS002G022082E2U / q11EdgeS002G022082Y) = q11EdgeS002G022082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082E2LogK : Int := -2
def q11EdgeS002G022082E2LogDown : Rat := ((1586887899 : Rat) / 2147483648)
def q11EdgeS002G022082E2LogUp : Rat := ((812486604289 : Rat) / 1099511627776)
def q11EdgeS002G022082E2LogY : Rat := ((-560595749 : Rat) / 3734371547)
theorem q11EdgeS002G022082E2LogK_exact : logRed q11EdgeS002G022082E2LogArgument = q11EdgeS002G022082E2LogK := by
  have hBridge1 : q11EdgeS002G022082E2LogArgument = N3.frac (4675954777213116544796828386397357471953921) (25311268500262949416796221301077248025000000) := rfl
  have hInt2 : (25311268500262949416796221301077248025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4042651441729614654695508585050529819884481 : Int) * 4675954777213116544796828386397357471953921 + (-746831606695915131975559633621080115123103 : Int) * 25311268500262949416796221301077248025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082E2LogArgument.num = (4675954777213116544796828386397357471953921 : Int) ∧ q11EdgeS002G022082E2LogArgument.den = (25311268500262949416796221301077248025000000 : Nat) := N3.canonical hInt2 (4042651441729614654695508585050529819884481) (-746831606695915131975559633621080115123103) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4675954777213116544796828386397357471953921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4675954777213116544796828386397357471953921 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4675954777213116544796828386397357471953921 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25311268500262949416796221301077248025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25311268500262949416796221301077248025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25311268500262949416796221301077248025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3163908562532868677099527662634656003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4675954777213116544796828386397357471953921 : Int) * 8 * (3163908562532868677099527662634656003125000 : Int) = (4675954777213116544796828386397357471953921 : Int) * 25311268500262949416796221301077248025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G022082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4675954777213116544796828386397357471953921) (3163908562532868677099527662634656003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3163908562532868677099527662634656003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3163908562532868677099527662634656003124999 rfl
  have hInt42 : (4 : Int) * 3163908562532868677099527662634656003125000 < (4675954777213116544796828386397357471953921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1372230081507874925992374508653448403361762 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G022082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G022082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4675954777213116544796828386397357471953921 : Int) - (Nat.log2 25311268500262949416796221301077248025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G022082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G022082E2LogDown_exact : rdn (q11EdgeS002G022082E2LogArgument / pow2z q11EdgeS002G022082E2LogK) = q11EdgeS002G022082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G022082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G022082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G022082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G022082E2LogArgument = N3.frac (4675954777213116544796828386397357471953921) (25311268500262949416796221301077248025000000) := rfl
  have hInt11 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4675954777213116544796828386397357471953921 : Int) * 4 * (6327817125065737354199055325269312006250000 : Int) = (4675954777213116544796828386397357471953921 : Int) * 25311268500262949416796221301077248025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082E2LogArgument / pow2z q11EdgeS002G022082E2LogK) = N3.frac (4675954777213116544796828386397357471953921) (6327817125065737354199055325269312006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6327817125065737354199055325269312006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (812486604288 : Int) * 6327817125065737354199055325269312006250000 ≤ (4675954777213116544796828386397357471953921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 441653339489643084375379280960813175709696 rfl
  have hInt19 : (4675954777213116544796828386397357471953921 : Int) * 1099511627776 < ((812486604288 : Int)+1) * 6327817125065737354199055325269312006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5886163785576094269823676044308498830540303 rfl
  have hBridge20 : (rdn (q11EdgeS002G022082E2LogArgument / pow2z q11EdgeS002G022082E2LogK)) = N3.frac (812486604288) 1099511627776 := root129_rdn_cert (812486604288 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G022082E2LogDown = N3.frac (1586887899) (2147483648) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (812486604288 : Int) * 2147483648 = (1586887899 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G022082E2LogArgument / pow2z q11EdgeS002G022082E2LogK)) = q11EdgeS002G022082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G022082E2LogUp_exact : rup (q11EdgeS002G022082E2LogArgument / pow2z q11EdgeS002G022082E2LogK) = q11EdgeS002G022082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G022082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G022082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G022082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G022082E2LogArgument = N3.frac (4675954777213116544796828386397357471953921) (25311268500262949416796221301077248025000000) := rfl
  have hInt18 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4675954777213116544796828386397357471953921 : Int) * 4 * (6327817125065737354199055325269312006250000 : Int) = (4675954777213116544796828386397357471953921 : Int) * 25311268500262949416796221301077248025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G022082E2LogArgument / pow2z q11EdgeS002G022082E2LogK) = N3.frac (4675954777213116544796828386397357471953921) (6327817125065737354199055325269312006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6327817125065737354199055325269312006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((812486604289 : Int)-1) * 6327817125065737354199055325269312006250000 < (4675954777213116544796828386397357471953921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 441653339489643084375379280960813175709695 rfl
  have hInt26 : (4675954777213116544796828386397357471953921 : Int) * 1099511627776 ≤ (812486604289 : Int) * 6327817125065737354199055325269312006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5886163785576094269823676044308498830540304 rfl
  have hBridge27 : (rup (q11EdgeS002G022082E2LogArgument / pow2z q11EdgeS002G022082E2LogK)) = N3.frac (812486604289) 1099511627776 := root129_rup_cert (812486604289 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G022082E2LogUp = N3.frac (812486604289) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (812486604289 : Int) * 1099511627776 = (812486604289 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G022082E2LogArgument / pow2z q11EdgeS002G022082E2LogK)) = q11EdgeS002G022082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G022082E2LogY_exact : logCoordinate q11EdgeS002G022082E2LogDown = q11EdgeS002G022082E2LogY := by
  have hBridge1 : q11EdgeS002G022082E2LogDown = N3.frac (1586887899) (2147483648) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1586887899 : Int) * 1 - (1 : Int) * 2147483648) * (2147483648 : Int) = (-560595749 : Int) * 2147483648 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082E2LogDown - (1 : Rat)) = N3.frac (-560595749) (2147483648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1586887899 : Int) * 1 + (1 : Int) * 2147483648) * (2147483648 : Int) = (3734371547 : Int) * 2147483648 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082E2LogDown + (1 : Rat)) = N3.frac (3734371547) (2147483648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-560595749 : Int) * 2147483648 * (3734371547 : Int) = (-560595749 : Int) * 2147483648 * (3734371547 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082E2LogDown - (1 : Rat)) / (q11EdgeS002G022082E2LogDown + (1 : Rat))) = N3.frac (-560595749) (3734371547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082E2LogDown = ((q11EdgeS002G022082E2LogDown - (1 : Rat)) / (q11EdgeS002G022082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082E2LogDown = N3.frac (-560595749) (3734371547) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082E2LogY = N3.frac (-560595749) (3734371547) := rfl
  have hInt23 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-560595749 : Int) * 3734371547 = (-560595749 : Int) * 3734371547 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082E2LogDown = q11EdgeS002G022082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082E2LogH0 : Rat := ((263072278079981112532107450538385587499080657059984721112507739026853041769701693536319832386842516 : Rat) / 261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255)
def q11EdgeS002G022082E2LogH1 : Rat := ((6326330963838081258998989707772236601241724238903774277190945505338379041412261 : Rat) / 18721705187069526129035469378390790298060514773486768393770274562634083420391695)
def q11EdgeS002G022082E2LogH2 : Rat := ((272896632809275384086165907155977968964266556788594664065696 : Rat) / 1342487811116138243749255452328030617528965313898310726322855)
def q11EdgeS002G022082E2LogH3 : Rat := ((19596989769322338675798787354685309496575 : Rat) / 134773136687156073070106284511274922872933)
def q11EdgeS002G022082E2LogH4 : Rat := ((156229247705646744308 : Rat) / 1380607554253274147691)
def q11EdgeS002G022082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082E2LogP1 : Rat := ((314267593796871001 : Rat) / 13945530851043173209)
def q11EdgeS002G022082E2LogP2 : Rat := ((98764120510875112466544578234742001 : Rat) / 194477830717396930837094205643975357681)
def q11EdgeS002G022082E2LogP3 : Rat := ((31038362506416915492850939886235514699315264313613001 : Rat) / 2712096588113410593432839297632385085917101644239011568329)
def q11EdgeS002G022082E2LogP4 : Rat := ((9754351500286662086311989957955465846605247584191523645944963033484001 : Rat) / 37821626640544497230374685612910687470829322774720744229838938510371885697761)
def q11EdgeS002G022082E2LogP5 : Rat := ((3065476575043987948008911534795019288904258362058571081481238966466327681679985394355001 : Rat) / 527442661152349654556146427956998723482344969518816857322380630364753496009818121213564546485049)
def q11EdgeS002G022082E2LogP6 : Rat := ((963379947079747348439124065751763751965066233457714212932749802978787973999067178653441274647642396226001 : Rat) / 7355467903256402710997379295225004911659450875150951595987258843130399580947313257199334486486214995547088235852241)
theorem q11EdgeS002G022082E2LogH6_exact : hsum (q11EdgeS002G022082E2LogY ^ 2) 6 0 = q11EdgeS002G022082E2LogH6 := by
  have hBridge1 : q11EdgeS002G022082E2LogY = N3.frac (-560595749) (3734371547) := rfl
  have hInt2 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-560595749 : Int) * (-560595749 : Int) * (13945530851043173209 : Int) = (314267593796871001 : Int) * 3734371547 * 3734371547 := rfl
  have hBridge6 : (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) = N3.frac (314267593796871001) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E2LogY ^ 2) = (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) := pow_two q11EdgeS002G022082E2LogY
  have hBridge8 : (q11EdgeS002G022082E2LogY ^ 2) = N3.frac (314267593796871001) (13945530851043173209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082E2LogH5_exact : hsum (q11EdgeS002G022082E2LogY ^ 2) 5 1 = q11EdgeS002G022082E2LogH5 := by
  have hBridge1 : q11EdgeS002G022082E2LogY = N3.frac (-560595749) (3734371547) := rfl
  have hInt2 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-560595749 : Int) * (-560595749 : Int) * (13945530851043173209 : Int) = (314267593796871001 : Int) * 3734371547 * 3734371547 := rfl
  have hBridge6 : (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) = N3.frac (314267593796871001) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E2LogY ^ 2) = (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) := pow_two q11EdgeS002G022082E2LogY
  have hBridge8 : (q11EdgeS002G022082E2LogY ^ 2) = N3.frac (314267593796871001) (13945530851043173209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (314267593796871001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13945530851043173209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH6)) = q11EdgeS002G022082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082E2LogY ^ 2) 5 0 q11EdgeS002G022082E2LogH6 q11EdgeS002G022082E2LogH5 q11EdgeS002G022082E2LogH6_exact hBridge32
theorem q11EdgeS002G022082E2LogH4_exact : hsum (q11EdgeS002G022082E2LogY ^ 2) 4 2 = q11EdgeS002G022082E2LogH4 := by
  have hBridge1 : q11EdgeS002G022082E2LogY = N3.frac (-560595749) (3734371547) := rfl
  have hInt2 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-560595749 : Int) * (-560595749 : Int) * (13945530851043173209 : Int) = (314267593796871001 : Int) * 3734371547 * 3734371547 := rfl
  have hBridge6 : (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) = N3.frac (314267593796871001) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E2LogY ^ 2) = (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) := pow_two q11EdgeS002G022082E2LogY
  have hBridge8 : (q11EdgeS002G022082E2LogY ^ 2) = N3.frac (314267593796871001) (13945530851043173209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E2LogH4 = N3.frac (156229247705646744308) (1380607554253274147691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153400839361474905299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (314267593796871001 : Int) * (1 : Int) * (153400839361474905299 : Int) = (314267593796871001 : Int) * 13945530851043173209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH5) = N3.frac (314267593796871001) (153400839361474905299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153400839361474905299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1380607554253274147691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 153400839361474905299 + (314267593796871001 : Int) * 9) * (1380607554253274147691 : Int) = (156229247705646744308 : Int) * 9 * 153400839361474905299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH5)) = N3.frac (156229247705646744308) (1380607554253274147691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1380607554253274147691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1380607554253274147691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156229247705646744308 : Int) * 1380607554253274147691 = (156229247705646744308 : Int) * 1380607554253274147691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH5)) = q11EdgeS002G022082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082E2LogY ^ 2) 4 1 q11EdgeS002G022082E2LogH5 q11EdgeS002G022082E2LogH4 q11EdgeS002G022082E2LogH5_exact hBridge32
theorem q11EdgeS002G022082E2LogH3_exact : hsum (q11EdgeS002G022082E2LogY ^ 2) 3 3 = q11EdgeS002G022082E2LogH3 := by
  have hBridge1 : q11EdgeS002G022082E2LogY = N3.frac (-560595749) (3734371547) := rfl
  have hInt2 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-560595749 : Int) * (-560595749 : Int) * (13945530851043173209 : Int) = (314267593796871001 : Int) * 3734371547 * 3734371547 := rfl
  have hBridge6 : (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) = N3.frac (314267593796871001) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E2LogY ^ 2) = (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) := pow_two q11EdgeS002G022082E2LogY
  have hBridge8 : (q11EdgeS002G022082E2LogY ^ 2) = N3.frac (314267593796871001) (13945530851043173209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E2LogH3 = N3.frac (19596989769322338675798787354685309496575) (134773136687156073070106284511274922872933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082E2LogH4 = N3.frac (156229247705646744308) (1380607554253274147691) := rfl
  have hInt19 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1380607554253274147691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19253305241022296152872326358753560410419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (314267593796871001 : Int) * (156229247705646744308 : Int) * (19253305241022296152872326358753560410419 : Int) = (49097789757148931846637285133107012308 : Int) * 13945530851043173209 * 1380607554253274147691 := rfl
  have hBridge23 : ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH4) = N3.frac (49097789757148931846637285133107012308) (19253305241022296152872326358753560410419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19253305241022296152872326358753560410419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134773136687156073070106284511274922872933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19253305241022296152872326358753560410419 + (49097789757148931846637285133107012308 : Int) * 7) * (134773136687156073070106284511274922872933 : Int) = (19596989769322338675798787354685309496575 : Int) * 7 * 19253305241022296152872326358753560410419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH4)) = N3.frac (19596989769322338675798787354685309496575) (134773136687156073070106284511274922872933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134773136687156073070106284511274922872933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134773136687156073070106284511274922872933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19596989769322338675798787354685309496575 : Int) * 134773136687156073070106284511274922872933 = (19596989769322338675798787354685309496575 : Int) * 134773136687156073070106284511274922872933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH4)) = q11EdgeS002G022082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082E2LogY ^ 2) 3 2 q11EdgeS002G022082E2LogH4 q11EdgeS002G022082E2LogH3 q11EdgeS002G022082E2LogH4_exact hBridge32
theorem q11EdgeS002G022082E2LogH2_exact : hsum (q11EdgeS002G022082E2LogY ^ 2) 2 4 = q11EdgeS002G022082E2LogH2 := by
  have hBridge1 : q11EdgeS002G022082E2LogY = N3.frac (-560595749) (3734371547) := rfl
  have hInt2 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-560595749 : Int) * (-560595749 : Int) * (13945530851043173209 : Int) = (314267593796871001 : Int) * 3734371547 * 3734371547 := rfl
  have hBridge6 : (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) = N3.frac (314267593796871001) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E2LogY ^ 2) = (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) := pow_two q11EdgeS002G022082E2LogY
  have hBridge8 : (q11EdgeS002G022082E2LogY ^ 2) = N3.frac (314267593796871001) (13945530851043173209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E2LogH2 = N3.frac (272896632809275384086165907155977968964266556788594664065696) (1342487811116138243749255452328030617528965313898310726322855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082E2LogH3 = N3.frac (19596989769322338675798787354685309496575) (134773136687156073070106284511274922872933) := rfl
  have hInt19 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134773136687156073070106284511274922872933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268497562223227648749851090465606123505793062779662145264571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (314267593796871001 : Int) * (19596989769322338675798787354685309496575 : Int) * (268497562223227648749851090465606123505793062779662145264571 : Int) = (879814117209547067262963338074369091694698801786503760225 : Int) * 13945530851043173209 * 134773136687156073070106284511274922872933 := rfl
  have hBridge23 : ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH3) = N3.frac (879814117209547067262963338074369091694698801786503760225) (268497562223227648749851090465606123505793062779662145264571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268497562223227648749851090465606123505793062779662145264571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1342487811116138243749255452328030617528965313898310726322855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 268497562223227648749851090465606123505793062779662145264571 + (879814117209547067262963338074369091694698801786503760225 : Int) * 5) * (1342487811116138243749255452328030617528965313898310726322855 : Int) = (272896632809275384086165907155977968964266556788594664065696 : Int) * 5 * 268497562223227648749851090465606123505793062779662145264571 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH3)) = N3.frac (272896632809275384086165907155977968964266556788594664065696) (1342487811116138243749255452328030617528965313898310726322855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1342487811116138243749255452328030617528965313898310726322855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1342487811116138243749255452328030617528965313898310726322855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272896632809275384086165907155977968964266556788594664065696 : Int) * 1342487811116138243749255452328030617528965313898310726322855 = (272896632809275384086165907155977968964266556788594664065696 : Int) * 1342487811116138243749255452328030617528965313898310726322855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH3)) = q11EdgeS002G022082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082E2LogY ^ 2) 2 3 q11EdgeS002G022082E2LogH3 q11EdgeS002G022082E2LogH2 q11EdgeS002G022082E2LogH3_exact hBridge32
theorem q11EdgeS002G022082E2LogH1_exact : hsum (q11EdgeS002G022082E2LogY ^ 2) 1 5 = q11EdgeS002G022082E2LogH1 := by
  have hBridge1 : q11EdgeS002G022082E2LogY = N3.frac (-560595749) (3734371547) := rfl
  have hInt2 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-560595749 : Int) * (-560595749 : Int) * (13945530851043173209 : Int) = (314267593796871001 : Int) * 3734371547 * 3734371547 := rfl
  have hBridge6 : (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) = N3.frac (314267593796871001) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E2LogY ^ 2) = (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) := pow_two q11EdgeS002G022082E2LogY
  have hBridge8 : (q11EdgeS002G022082E2LogY ^ 2) = N3.frac (314267593796871001) (13945530851043173209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E2LogH1 = N3.frac (6326330963838081258998989707772236601241724238903774277190945505338379041412261) (18721705187069526129035469378390790298060514773486768393770274562634083420391695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082E2LogH2 = N3.frac (272896632809275384086165907155977968964266556788594664065696) (1342487811116138243749255452328030617528965313898310726322855) := rfl
  have hInt19 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1342487811116138243749255452328030617528965313898310726322855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18721705187069526129035469378390790298060514773486768393770274562634083420391695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (314267593796871001 : Int) * (272896632809275384086165907155977968964266556788594664065696 : Int) * (18721705187069526129035469378390790298060514773486768393770274562634083420391695 : Int) = (85762568148239215987166581641973168554885981074851479267520651127017901281696 : Int) * 13945530851043173209 * 1342487811116138243749255452328030617528965313898310726322855 := rfl
  have hBridge23 : ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH2) = N3.frac (85762568148239215987166581641973168554885981074851479267520651127017901281696) (18721705187069526129035469378390790298060514773486768393770274562634083420391695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18721705187069526129035469378390790298060514773486768393770274562634083420391695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18721705187069526129035469378390790298060514773486768393770274562634083420391695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18721705187069526129035469378390790298060514773486768393770274562634083420391695 + (85762568148239215987166581641973168554885981074851479267520651127017901281696 : Int) * 3) * (18721705187069526129035469378390790298060514773486768393770274562634083420391695 : Int) = (6326330963838081258998989707772236601241724238903774277190945505338379041412261 : Int) * 3 * 18721705187069526129035469378390790298060514773486768393770274562634083420391695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH2)) = N3.frac (6326330963838081258998989707772236601241724238903774277190945505338379041412261) (18721705187069526129035469378390790298060514773486768393770274562634083420391695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18721705187069526129035469378390790298060514773486768393770274562634083420391695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18721705187069526129035469378390790298060514773486768393770274562634083420391695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6326330963838081258998989707772236601241724238903774277190945505338379041412261 : Int) * 18721705187069526129035469378390790298060514773486768393770274562634083420391695 = (6326330963838081258998989707772236601241724238903774277190945505338379041412261 : Int) * 18721705187069526129035469378390790298060514773486768393770274562634083420391695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH2)) = q11EdgeS002G022082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082E2LogY ^ 2) 1 4 q11EdgeS002G022082E2LogH2 q11EdgeS002G022082E2LogH1 q11EdgeS002G022082E2LogH2_exact hBridge32
theorem q11EdgeS002G022082E2LogH0_exact : hsum (q11EdgeS002G022082E2LogY ^ 2) 0 6 = q11EdgeS002G022082E2LogH0 := by
  have hBridge1 : q11EdgeS002G022082E2LogY = N3.frac (-560595749) (3734371547) := rfl
  have hInt2 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-560595749 : Int) * (-560595749 : Int) * (13945530851043173209 : Int) = (314267593796871001 : Int) * 3734371547 * 3734371547 := rfl
  have hBridge6 : (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) = N3.frac (314267593796871001) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E2LogY ^ 2) = (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) := pow_two q11EdgeS002G022082E2LogY
  have hBridge8 : (q11EdgeS002G022082E2LogY ^ 2) = N3.frac (314267593796871001) (13945530851043173209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E2LogH0 = N3.frac (263072278079981112532107450538385587499080657059984721112507739026853041769701693536319832386842516) (261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082E2LogH1 = N3.frac (6326330963838081258998989707772236601241724238903774277190945505338379041412261) (18721705187069526129035469378390790298060514773486768393770274562634083420391695) := rfl
  have hInt19 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18721705187069526129035469378390790298060514773486768393770274562634083420391695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (314267593796871001 : Int) * (6326330963838081258998989707772236601241724238903774277190945505338379041412261 : Int) * (261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255 : Int) = (1988160809568033526814968699671219375319897148170376737929326996300061244841723535605381876743261 : Int) * 13945530851043173209 * 18721705187069526129035469378390790298060514773486768393770274562634083420391695 := rfl
  have hBridge23 : ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH1) = N3.frac (1988160809568033526814968699671219375319897148170376737929326996300061244841723535605381876743261) (261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255 + (1988160809568033526814968699671219375319897148170376737929326996300061244841723535605381876743261 : Int) * 1) * (261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255 : Int) = (263072278079981112532107450538385587499080657059984721112507739026853041769701693536319832386842516 : Int) * 1 * 261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH1)) = N3.frac (263072278079981112532107450538385587499080657059984721112507739026853041769701693536319832386842516) (261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (263072278079981112532107450538385587499080657059984721112507739026853041769701693536319832386842516 : Int) * 261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255 = (263072278079981112532107450538385587499080657059984721112507739026853041769701693536319832386842516 : Int) * 261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082E2LogY ^ 2) * q11EdgeS002G022082E2LogH1)) = q11EdgeS002G022082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082E2LogY ^ 2) 0 5 q11EdgeS002G022082E2LogH1 q11EdgeS002G022082E2LogH0 q11EdgeS002G022082E2LogH1_exact hBridge32
theorem q11EdgeS002G022082E2LogP0_exact : (q11EdgeS002G022082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082E2LogP0 := by
  have hBridge1 : q11EdgeS002G022082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082E2LogP1_exact : (q11EdgeS002G022082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082E2LogP1 := by
  have hBridge1 : q11EdgeS002G022082E2LogP1 = N3.frac (314267593796871001) (13945530851043173209) := rfl
  have hBridge2 : q11EdgeS002G022082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082E2LogY = N3.frac (-560595749) (3734371547) := rfl
  have hInt4 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-560595749 : Int) * (-560595749 : Int) * (13945530851043173209 : Int) = (314267593796871001 : Int) * 3734371547 * 3734371547 := rfl
  have hBridge8 : (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) = N3.frac (314267593796871001) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E2LogY ^ 2) = (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) := pow_two q11EdgeS002G022082E2LogY
  have hBridge10 : (q11EdgeS002G022082E2LogY ^ 2) = N3.frac (314267593796871001) (13945530851043173209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (314267593796871001 : Int) * (13945530851043173209 : Int) = (314267593796871001 : Int) * 1 * 13945530851043173209 := rfl
  have hBridge15 : (q11EdgeS002G022082E2LogP0 * (q11EdgeS002G022082E2LogY ^ 2)) = N3.frac (314267593796871001) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314267593796871001 : Int) * 13945530851043173209 = (314267593796871001 : Int) * 13945530851043173209 := rfl
  have hBridge19 : (q11EdgeS002G022082E2LogP0 * (q11EdgeS002G022082E2LogY ^ 2)) = q11EdgeS002G022082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E2LogY ^ 2) 0 q11EdgeS002G022082E2LogP0 q11EdgeS002G022082E2LogP1 q11EdgeS002G022082E2LogP0_exact hBridge19
theorem q11EdgeS002G022082E2LogP2_exact : (q11EdgeS002G022082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082E2LogP2 := by
  have hBridge1 : q11EdgeS002G022082E2LogP2 = N3.frac (98764120510875112466544578234742001) (194477830717396930837094205643975357681) := rfl
  have hBridge2 : q11EdgeS002G022082E2LogP1 = N3.frac (314267593796871001) (13945530851043173209) := rfl
  have hBridge3 : q11EdgeS002G022082E2LogY = N3.frac (-560595749) (3734371547) := rfl
  have hInt4 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-560595749 : Int) * (-560595749 : Int) * (13945530851043173209 : Int) = (314267593796871001 : Int) * 3734371547 * 3734371547 := rfl
  have hBridge8 : (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) = N3.frac (314267593796871001) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E2LogY ^ 2) = (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) := pow_two q11EdgeS002G022082E2LogY
  have hBridge10 : (q11EdgeS002G022082E2LogY ^ 2) = N3.frac (314267593796871001) (13945530851043173209) := hBridge9.trans hBridge8
  have hInt11 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (194477830717396930837094205643975357681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (314267593796871001 : Int) * (314267593796871001 : Int) * (194477830717396930837094205643975357681 : Int) = (98764120510875112466544578234742001 : Int) * 13945530851043173209 * 13945530851043173209 := rfl
  have hBridge15 : (q11EdgeS002G022082E2LogP1 * (q11EdgeS002G022082E2LogY ^ 2)) = N3.frac (98764120510875112466544578234742001) (194477830717396930837094205643975357681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (194477830717396930837094205643975357681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (194477830717396930837094205643975357681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98764120510875112466544578234742001 : Int) * 194477830717396930837094205643975357681 = (98764120510875112466544578234742001 : Int) * 194477830717396930837094205643975357681 := rfl
  have hBridge19 : (q11EdgeS002G022082E2LogP1 * (q11EdgeS002G022082E2LogY ^ 2)) = q11EdgeS002G022082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E2LogY ^ 2) 1 q11EdgeS002G022082E2LogP1 q11EdgeS002G022082E2LogP2 q11EdgeS002G022082E2LogP1_exact hBridge19
theorem q11EdgeS002G022082E2LogP3_exact : (q11EdgeS002G022082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082E2LogP3 := by
  have hBridge1 : q11EdgeS002G022082E2LogP3 = N3.frac (31038362506416915492850939886235514699315264313613001) (2712096588113410593432839297632385085917101644239011568329) := rfl
  have hBridge2 : q11EdgeS002G022082E2LogP2 = N3.frac (98764120510875112466544578234742001) (194477830717396930837094205643975357681) := rfl
  have hBridge3 : q11EdgeS002G022082E2LogY = N3.frac (-560595749) (3734371547) := rfl
  have hInt4 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-560595749 : Int) * (-560595749 : Int) * (13945530851043173209 : Int) = (314267593796871001 : Int) * 3734371547 * 3734371547 := rfl
  have hBridge8 : (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) = N3.frac (314267593796871001) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E2LogY ^ 2) = (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) := pow_two q11EdgeS002G022082E2LogY
  have hBridge10 : (q11EdgeS002G022082E2LogY ^ 2) = N3.frac (314267593796871001) (13945530851043173209) := hBridge9.trans hBridge8
  have hInt11 : (194477830717396930837094205643975357681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2712096588113410593432839297632385085917101644239011568329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98764120510875112466544578234742001 : Int) * (314267593796871001 : Int) * (2712096588113410593432839297632385085917101644239011568329 : Int) = (31038362506416915492850939886235514699315264313613001 : Int) * 194477830717396930837094205643975357681 * 13945530851043173209 := rfl
  have hBridge15 : (q11EdgeS002G022082E2LogP2 * (q11EdgeS002G022082E2LogY ^ 2)) = N3.frac (31038362506416915492850939886235514699315264313613001) (2712096588113410593432839297632385085917101644239011568329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2712096588113410593432839297632385085917101644239011568329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2712096588113410593432839297632385085917101644239011568329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31038362506416915492850939886235514699315264313613001 : Int) * 2712096588113410593432839297632385085917101644239011568329 = (31038362506416915492850939886235514699315264313613001 : Int) * 2712096588113410593432839297632385085917101644239011568329 := rfl
  have hBridge19 : (q11EdgeS002G022082E2LogP2 * (q11EdgeS002G022082E2LogY ^ 2)) = q11EdgeS002G022082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E2LogY ^ 2) 2 q11EdgeS002G022082E2LogP2 q11EdgeS002G022082E2LogP3 q11EdgeS002G022082E2LogP2_exact hBridge19
theorem q11EdgeS002G022082E2LogP4_exact : (q11EdgeS002G022082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082E2LogP4 := by
  have hBridge1 : q11EdgeS002G022082E2LogP4 = N3.frac (9754351500286662086311989957955465846605247584191523645944963033484001) (37821626640544497230374685612910687470829322774720744229838938510371885697761) := rfl
  have hBridge2 : q11EdgeS002G022082E2LogP3 = N3.frac (31038362506416915492850939886235514699315264313613001) (2712096588113410593432839297632385085917101644239011568329) := rfl
  have hBridge3 : q11EdgeS002G022082E2LogY = N3.frac (-560595749) (3734371547) := rfl
  have hInt4 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-560595749 : Int) * (-560595749 : Int) * (13945530851043173209 : Int) = (314267593796871001 : Int) * 3734371547 * 3734371547 := rfl
  have hBridge8 : (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) = N3.frac (314267593796871001) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E2LogY ^ 2) = (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) := pow_two q11EdgeS002G022082E2LogY
  have hBridge10 : (q11EdgeS002G022082E2LogY ^ 2) = N3.frac (314267593796871001) (13945530851043173209) := hBridge9.trans hBridge8
  have hInt11 : (2712096588113410593432839297632385085917101644239011568329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37821626640544497230374685612910687470829322774720744229838938510371885697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31038362506416915492850939886235514699315264313613001 : Int) * (314267593796871001 : Int) * (37821626640544497230374685612910687470829322774720744229838938510371885697761 : Int) = (9754351500286662086311989957955465846605247584191523645944963033484001 : Int) * 2712096588113410593432839297632385085917101644239011568329 * 13945530851043173209 := rfl
  have hBridge15 : (q11EdgeS002G022082E2LogP3 * (q11EdgeS002G022082E2LogY ^ 2)) = N3.frac (9754351500286662086311989957955465846605247584191523645944963033484001) (37821626640544497230374685612910687470829322774720744229838938510371885697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37821626640544497230374685612910687470829322774720744229838938510371885697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37821626640544497230374685612910687470829322774720744229838938510371885697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9754351500286662086311989957955465846605247584191523645944963033484001 : Int) * 37821626640544497230374685612910687470829322774720744229838938510371885697761 = (9754351500286662086311989957955465846605247584191523645944963033484001 : Int) * 37821626640544497230374685612910687470829322774720744229838938510371885697761 := rfl
  have hBridge19 : (q11EdgeS002G022082E2LogP3 * (q11EdgeS002G022082E2LogY ^ 2)) = q11EdgeS002G022082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E2LogY ^ 2) 3 q11EdgeS002G022082E2LogP3 q11EdgeS002G022082E2LogP4 q11EdgeS002G022082E2LogP3_exact hBridge19
theorem q11EdgeS002G022082E2LogP5_exact : (q11EdgeS002G022082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082E2LogP5 := by
  have hBridge1 : q11EdgeS002G022082E2LogP5 = N3.frac (3065476575043987948008911534795019288904258362058571081481238966466327681679985394355001) (527442661152349654556146427956998723482344969518816857322380630364753496009818121213564546485049) := rfl
  have hBridge2 : q11EdgeS002G022082E2LogP4 = N3.frac (9754351500286662086311989957955465846605247584191523645944963033484001) (37821626640544497230374685612910687470829322774720744229838938510371885697761) := rfl
  have hBridge3 : q11EdgeS002G022082E2LogY = N3.frac (-560595749) (3734371547) := rfl
  have hInt4 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-560595749 : Int) * (-560595749 : Int) * (13945530851043173209 : Int) = (314267593796871001 : Int) * 3734371547 * 3734371547 := rfl
  have hBridge8 : (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) = N3.frac (314267593796871001) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E2LogY ^ 2) = (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) := pow_two q11EdgeS002G022082E2LogY
  have hBridge10 : (q11EdgeS002G022082E2LogY ^ 2) = N3.frac (314267593796871001) (13945530851043173209) := hBridge9.trans hBridge8
  have hInt11 : (37821626640544497230374685612910687470829322774720744229838938510371885697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (527442661152349654556146427956998723482344969518816857322380630364753496009818121213564546485049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9754351500286662086311989957955465846605247584191523645944963033484001 : Int) * (314267593796871001 : Int) * (527442661152349654556146427956998723482344969518816857322380630364753496009818121213564546485049 : Int) = (3065476575043987948008911534795019288904258362058571081481238966466327681679985394355001 : Int) * 37821626640544497230374685612910687470829322774720744229838938510371885697761 * 13945530851043173209 := rfl
  have hBridge15 : (q11EdgeS002G022082E2LogP4 * (q11EdgeS002G022082E2LogY ^ 2)) = N3.frac (3065476575043987948008911534795019288904258362058571081481238966466327681679985394355001) (527442661152349654556146427956998723482344969518816857322380630364753496009818121213564546485049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (527442661152349654556146427956998723482344969518816857322380630364753496009818121213564546485049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (527442661152349654556146427956998723482344969518816857322380630364753496009818121213564546485049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3065476575043987948008911534795019288904258362058571081481238966466327681679985394355001 : Int) * 527442661152349654556146427956998723482344969518816857322380630364753496009818121213564546485049 = (3065476575043987948008911534795019288904258362058571081481238966466327681679985394355001 : Int) * 527442661152349654556146427956998723482344969518816857322380630364753496009818121213564546485049 := rfl
  have hBridge19 : (q11EdgeS002G022082E2LogP4 * (q11EdgeS002G022082E2LogY ^ 2)) = q11EdgeS002G022082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E2LogY ^ 2) 4 q11EdgeS002G022082E2LogP4 q11EdgeS002G022082E2LogP5 q11EdgeS002G022082E2LogP4_exact hBridge19
theorem q11EdgeS002G022082E2LogP6_exact : (q11EdgeS002G022082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082E2LogP6 := by
  have hBridge1 : q11EdgeS002G022082E2LogP6 = N3.frac (963379947079747348439124065751763751965066233457714212932749802978787973999067178653441274647642396226001) (7355467903256402710997379295225004911659450875150951595987258843130399580947313257199334486486214995547088235852241) := rfl
  have hBridge2 : q11EdgeS002G022082E2LogP5 = N3.frac (3065476575043987948008911534795019288904258362058571081481238966466327681679985394355001) (527442661152349654556146427956998723482344969518816857322380630364753496009818121213564546485049) := rfl
  have hBridge3 : q11EdgeS002G022082E2LogY = N3.frac (-560595749) (3734371547) := rfl
  have hInt4 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-560595749 : Int) * (-560595749 : Int) * (13945530851043173209 : Int) = (314267593796871001 : Int) * 3734371547 * 3734371547 := rfl
  have hBridge8 : (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) = N3.frac (314267593796871001) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E2LogY ^ 2) = (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) := pow_two q11EdgeS002G022082E2LogY
  have hBridge10 : (q11EdgeS002G022082E2LogY ^ 2) = N3.frac (314267593796871001) (13945530851043173209) := hBridge9.trans hBridge8
  have hInt11 : (527442661152349654556146427956998723482344969518816857322380630364753496009818121213564546485049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7355467903256402710997379295225004911659450875150951595987258843130399580947313257199334486486214995547088235852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3065476575043987948008911534795019288904258362058571081481238966466327681679985394355001 : Int) * (314267593796871001 : Int) * (7355467903256402710997379295225004911659450875150951595987258843130399580947313257199334486486214995547088235852241 : Int) = (963379947079747348439124065751763751965066233457714212932749802978787973999067178653441274647642396226001 : Int) * 527442661152349654556146427956998723482344969518816857322380630364753496009818121213564546485049 * 13945530851043173209 := rfl
  have hBridge15 : (q11EdgeS002G022082E2LogP5 * (q11EdgeS002G022082E2LogY ^ 2)) = N3.frac (963379947079747348439124065751763751965066233457714212932749802978787973999067178653441274647642396226001) (7355467903256402710997379295225004911659450875150951595987258843130399580947313257199334486486214995547088235852241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7355467903256402710997379295225004911659450875150951595987258843130399580947313257199334486486214995547088235852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7355467903256402710997379295225004911659450875150951595987258843130399580947313257199334486486214995547088235852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (963379947079747348439124065751763751965066233457714212932749802978787973999067178653441274647642396226001 : Int) * 7355467903256402710997379295225004911659450875150951595987258843130399580947313257199334486486214995547088235852241 = (963379947079747348439124065751763751965066233457714212932749802978787973999067178653441274647642396226001 : Int) * 7355467903256402710997379295225004911659450875150951595987258843130399580947313257199334486486214995547088235852241 := rfl
  have hBridge19 : (q11EdgeS002G022082E2LogP5 * (q11EdgeS002G022082E2LogY ^ 2)) = q11EdgeS002G022082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E2LogY ^ 2) 5 q11EdgeS002G022082E2LogP5 q11EdgeS002G022082E2LogP6 q11EdgeS002G022082E2LogP5_exact hBridge19
def q11EdgeS002G022082E2LogPositive : QI := ⟨((-928436590273 : Rat) / 549755813888), ((-1856873180455 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082E2LogPositive_exact : logPos q11EdgeS002G022082E2LogArgument q11EdgeS002G022082E2LogK = q11EdgeS002G022082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082E2LogArgument q11EdgeS002G022082E2LogK q11EdgeS002G022082E2LogDown q11EdgeS002G022082E2LogUp q11EdgeS002G022082E2LogY q11EdgeS002G022082E2LogH0 q11EdgeS002G022082E2LogP6 q11EdgeS002G022082E2LogPositive
    q11EdgeS002G022082E2LogDown_exact q11EdgeS002G022082E2LogUp_exact q11EdgeS002G022082E2LogY_exact q11EdgeS002G022082E2LogH0_exact q11EdgeS002G022082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082E2LogDown = N3.frac (1586887899) (2147483648) := rfl
  have hBridge5 : q11EdgeS002G022082E2LogUp = N3.frac (812486604289) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G022082E2LogY = N3.frac (-560595749) (3734371547) := rfl
  have hBridge7 : q11EdgeS002G022082E2LogH0 = N3.frac (263072278079981112532107450538385587499080657059984721112507739026853041769701693536319832386842516) (261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255) := rfl
  have hBridge8 : q11EdgeS002G022082E2LogP6 = N3.frac (963379947079747348439124065751763751965066233457714212932749802978787973999067178653441274647642396226001) (7355467903256402710997379295225004911659450875150951595987258843130399580947313257199334486486214995547088235852241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (2147483648 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147483647 rfl
  have hInt11 : (0 : Int) * 2147483648 < (1586887899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1586887898 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (3734371547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3734371546 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-560595749 : Int) * 1 < (0 : Int) * 3734371547 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560595748 rfl
  have hBridge16 : q11EdgeS002G022082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G022082E2LogY) = N3.frac (560595749) (3734371547) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-560595749) (3734371547))
  have hInt18 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (974985098908241907174027306591509179381455956449777716778885132007339545148082198129941613656654294017897485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-560595749 : Int) * (263072278079981112532107450538385587499080657059984721112507739026853041769701693536319832386842516 : Int) * (974985098908241907174027306591509179381455956449777716778885132007339545148082198129941613656654294017897485 : Int) = (-147477200771383293685790062783046721674852157755954272660622389228055212063814206394561675140456438002064484 : Int) * 3734371547 * 261084117270413079005292481838714368123760759911814344374578412030552980524859970000714450510099255 := rfl
  have hBridge22 : (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogH0) = N3.frac (-147477200771383293685790062783046721674852157755954272660622389228055212063814206394561675140456438002064484) (974985098908241907174027306591509179381455956449777716778885132007339545148082198129941613656654294017897485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (974985098908241907174027306591509179381455956449777716778885132007339545148082198129941613656654294017897485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (974985098908241907174027306591509179381455956449777716778885132007339545148082198129941613656654294017897485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-147477200771383293685790062783046721674852157755954272660622389228055212063814206394561675140456438002064484 : Int) * (974985098908241907174027306591509179381455956449777716778885132007339545148082198129941613656654294017897485 : Int) = (-294954401542766587371580125566093443349704315511908545321244778456110424127628412789123350280912876004128968 : Int) * 1 * 974985098908241907174027306591509179381455956449777716778885132007339545148082198129941613656654294017897485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogH0)) = N3.frac (-294954401542766587371580125566093443349704315511908545321244778456110424127628412789123350280912876004128968) (974985098908241907174027306591509179381455956449777716778885132007339545148082198129941613656654294017897485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7355467903256402710997379295225004911659450875150951595987258843130399580947313257199334486486214995547088235852241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27468050052792458929522277231655171305036301901807962970029058798310300605830369933781087613669977287095778006665034086586827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (560595749 : Int) * (963379947079747348439124065751763751965066233457714212932749802978787973999067178653441274647642396226001 : Int) * (27468050052792458929522277231655171305036301901807962970029058798310300605830369933781087613669977287095778006665034086586827 : Int) = (540066703004751327528994736544035248603906526979836159026980362430496075396199590318542722788609800196469803869749 : Int) * 3734371547 * 7355467903256402710997379295225004911659450875150951595987258843130399580947313257199334486486214995547088235852241 := rfl
  have hBridge32 : ((-q11EdgeS002G022082E2LogY) * q11EdgeS002G022082E2LogP6) = N3.frac (540066703004751327528994736544035248603906526979836159026980362430496075396199590318542722788609800196469803869749) (27468050052792458929522277231655171305036301901807962970029058798310300605830369933781087613669977287095778006665034086586827) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (3734371547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-560595749 : Int) * (-560595749 : Int) * (13945530851043173209 : Int) = (314267593796871001 : Int) * 3734371547 * 3734371547 := rfl
  have hBridge37 : (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) = N3.frac (314267593796871001) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G022082E2LogY ^ 2) = (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogY) := pow_two q11EdgeS002G022082E2LogY
  have hBridge39 : (q11EdgeS002G022082E2LogY ^ 2) = N3.frac (314267593796871001) (13945530851043173209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13945530851043173209 - (314267593796871001 : Int) * 1) * (13945530851043173209 : Int) = (13631263257246302208 : Int) * 1 * 13945530851043173209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G022082E2LogY ^ 2)) = N3.frac (13631263257246302208) (13945530851043173209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (27468050052792458929522277231655171305036301901807962970029058798310300605830369933781087613669977287095778006665034086586827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13945530851043173209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26849047586081959002741659596344660506962513598488015823987275527489051013923080189010415277087149862529611705419187852673024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13631263257246302208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (540066703004751327528994736544035248603906526979836159026980362430496075396199590318542722788609800196469803869749 : Int) * 13945530851043173209 * (26849047586081959002741659596344660506962513598488015823987275527489051013923080189010415277087149862529611705419187852673024 : Int) = (540066703004751327528994736544035248603906526979836159026980362430496075396199590318542722788609800196469803869749 : Int) * 27468050052792458929522277231655171305036301901807962970029058798310300605830369933781087613669977287095778006665034086586827 * (13631263257246302208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G022082E2LogY) * q11EdgeS002G022082E2LogP6) / ((1 : Rat) - (q11EdgeS002G022082E2LogY ^ 2))) = N3.frac (540066703004751327528994736544035248603906526979836159026980362430496075396199590318542722788609800196469803869749) (26849047586081959002741659596344660506962513598488015823987275527489051013923080189010415277087149862529611705419187852673024) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26849047586081959002741659596344660506962513598488015823987275527489051013923080189010415277087149862529611705419187852673024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13424523793040979501370829798172330253481256799244007911993637763744525506961540094505207638543574931264805852709593926336512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (540066703004751327528994736544035248603906526979836159026980362430496075396199590318542722788609800196469803869749 : Int) * (13424523793040979501370829798172330253481256799244007911993637763744525506961540094505207638543574931264805852709593926336512 : Int) = (540066703004751327528994736544035248603906526979836159026980362430496075396199590318542722788609800196469803869749 : Int) * 1 * 26849047586081959002741659596344660506962513598488015823987275527489051013923080189010415277087149862529611705419187852673024 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G022082E2LogY) * q11EdgeS002G022082E2LogP6) / ((1 : Rat) - (q11EdgeS002G022082E2LogY ^ 2)))) = N3.frac (540066703004751327528994736544035248603906526979836159026980362430496075396199590318542722788609800196469803869749) (13424523793040979501370829798172330253481256799244007911993637763744525506961540094505207638543574931264805852709593926336512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G022082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G022082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G022082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G022082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((812486604289 : Int) * 2147483648 - (1586887899 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 2147483648 := rfl
  have hBridge71 : (q11EdgeS002G022082E2LogUp - q11EdgeS002G022082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (812486604288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1586887899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 2147483648 * (812486604288 : Int) = (1 : Int) * 1099511627776 * (1586887899 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G022082E2LogUp - q11EdgeS002G022082E2LogDown) / q11EdgeS002G022082E2LogDown) = N3.frac (1) (812486604288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (974985098908241907174027306591509179381455956449777716778885132007339545148082198129941613656654294017897485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13424523793040979501370829798172330253481256799244007911993637763744525506961540094505207638543574931264805852709593926336512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-294954401542766587371580125566093443349704315511908545321244778456110424127628412789123350280912876004128968 : Int) * 13424523793040979501370829798172330253481256799244007911993637763744525506961540094505207638543574931264805852709593926336512 - (540066703004751327528994736544035248603906526979836159026980362430496075396199590318542722788609800196469803869749 : Int) * 974985098908241907174027306591509179381455956449777716778885132007339545148082198129941613656654294017897485) * (2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480 : Int) = (-670100182807942042149917700468747628319312733166839441758258788752547404765671567499715826702300355035425024266280177294368809 : Int) * 974985098908241907174027306591509179381455956449777716778885132007339545148082198129941613656654294017897485 * 13424523793040979501370829798172330253481256799244007911993637763744525506961540094505207638543574931264805852709593926336512 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082E2LogY) * q11EdgeS002G022082E2LogP6) / ((1 : Rat) - (q11EdgeS002G022082E2LogY ^ 2))))) = N3.frac (-670100182807942042149917700468747628319312733166839441758258788752547404765671567499715826702300355035425024266280177294368809) (2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G022082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (211243288598228608868235294027179192717018830478216295764822981931481047501435672339759756122559534421796127862652110848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-670100182807942042149917700468747628319312733166839441758258788752547404765671567499715826702300355035425024266280177294368809 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480) * (211243288598228608868235294027179192717018830478216295764822981931481047501435672339759756122559534421796127862652110848000000000000000000000 : Int) = (-356751113184452732225971789729090606547257553880842167607146392624407974996193456864004599914844070796101033491667741594785494369813085998553 : Int) * 2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082E2LogY) * q11EdgeS002G022082E2LogP6) / ((1 : Rat) - (q11EdgeS002G022082E2LogY ^ 2))))) + ((q11EdgeS002G022082E2LogK : Rat) * L2.hi)) = N3.frac (-356751113184452732225971789729090606547257553880842167607146392624407974996193456864004599914844070796101033491667741594785494369813085998553) (211243288598228608868235294027179192717018830478216295764822981931481047501435672339759756122559534421796127862652110848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (974985098908241907174027306591509179381455956449777716778885132007339545148082198129941613656654294017897485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13424523793040979501370829798172330253481256799244007911993637763744525506961540094505207638543574931264805852709593926336512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-294954401542766587371580125566093443349704315511908545321244778456110424127628412789123350280912876004128968 : Int) * 13424523793040979501370829798172330253481256799244007911993637763744525506961540094505207638543574931264805852709593926336512 + (540066703004751327528994736544035248603906526979836159026980362430496075396199590318542722788609800196469803869749 : Int) * 974985098908241907174027306591509179381455956449777716778885132007339545148082198129941613656654294017897485) * (2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480 : Int) = (-670100182629720030158349762384179365259781101127550287854912856273643885163607862618969961897181256515183790201445142017351639 : Int) * 974985098908241907174027306591509179381455956449777716778885132007339545148082198129941613656654294017897485 * 13424523793040979501370829798172330253481256799244007911993637763744525506961540094505207638543574931264805852709593926336512 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082E2LogY) * q11EdgeS002G022082E2LogP6) / ((1 : Rat) - (q11EdgeS002G022082E2LogY ^ 2))))) = N3.frac (-670100182629720030158349762384179365259781101127550287854912856273643885163607862618969961897181256515183790201445142017351639) (2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (812486604288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-670100182629720030158349762384179365259781101127550287854912856273643885163607862618969961897181256515183790201445142017351639 : Int) * 812486604288 + (1 : Int) * 2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480) * (2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480 : Int) = (-670100182626993774224822272608027597641017105582806049025605437289246188480461921096588107393217785428566083713434179688734679 : Int) * 2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480 * 812486604288 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082E2LogY) * q11EdgeS002G022082E2LogP6) / ((1 : Rat) - (q11EdgeS002G022082E2LogY ^ 2))))) + ((q11EdgeS002G022082E2LogUp - q11EdgeS002G022082E2LogDown) / q11EdgeS002G022082E2LogDown)) = N3.frac (-670100182626993774224822272608027597641017105582806049025605437289246188480461921096588107393217785428566083713434179688734679) (2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G022082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (211243288598228608868235294027179192717018830478216295764822981931481047501435672339759756122559534421796127862652110848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-670100182626993774224822272608027597641017105582806049025605437289246188480461921096588107393217785428566083713434179688734679 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480) * (211243288598228608868235294027179192717018830478216295764822981931481047501435672339759756122559534421796127862652110848000000000000000000000 : Int) = (-356751113167196160653713267627457195720217072178282671517563742801500361347190661943544527137441204638755675685121971203993456793958387245607 : Int) * 2215046425851761617726186916698434491824407371875261305478950231017846708648654115593359260359689863658692965697082997845524480 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082E2LogY) * q11EdgeS002G022082E2LogP6) / ((1 : Rat) - (q11EdgeS002G022082E2LogY ^ 2))))) + ((q11EdgeS002G022082E2LogUp - q11EdgeS002G022082E2LogDown) / q11EdgeS002G022082E2LogDown)) + ((q11EdgeS002G022082E2LogK : Rat) * L2.lo)) = N3.frac (-356751113167196160653713267627457195720217072178282671517563742801500361347190661943544527137441204638755675685121971203993456793958387245607) (211243288598228608868235294027179192717018830478216295764822981931481047501435672339759756122559534421796127862652110848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (211243288598228608868235294027179192717018830478216295764822981931481047501435672339759756122559534421796127862652110848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1856873180546 : Int) * 211243288598228608868235294027179192717018830478216295764822981931481047501435672339759756122559534421796127862652110848000000000000000000000 ≤ (-356751113184452732225971789729090606547257553880842167607146392624407974996193456864004599914844070796101033491667741594785494369813085998553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51696345260197462051293684157118957221897638279731038995889741929988238409477970508583997794311521730622623213968054901930496865116589391872 rfl
  have hInt115 : (-356751113184452732225971789729090606547257553880842167607146392624407974996193456864004599914844070796101033491667741594785494369813085998553 : Int) * 1099511627776 < ((-1856873180546 : Int)+1) * 211243288598228608868235294027179192717018830478216295764822981931481047501435672339759756122559534421796127862652110848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159546943338031146816941609870060235495121192198485256768933240001492809091957701831175758328248012691173504648684055946069503134883410608127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082E2LogY) * q11EdgeS002G022082E2LogP6) / ((1 : Rat) - (q11EdgeS002G022082E2LogY ^ 2))))) + ((q11EdgeS002G022082E2LogK : Rat) * L2.hi))) = N3.frac (-1856873180546) 1099511627776 := root129_rdn_cert (-1856873180546 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (211243288598228608868235294027179192717018830478216295764822981931481047501435672339759756122559534421796127862652110848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1856873180455 : Int)-1) * 211243288598228608868235294027179192717018830478216295764822981931481047501435672339759756122559534421796127862652110848000000000000000000000 < (-356751113167196160653713267627457195720217072178282671517563742801500361347190661943544527137441204638755675685121971203993456793958387245607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13601470666637904565141268577214046118538306183590443434369784575472125448826526227856625154609924641260025802974955509687397174890324819967 rfl
  have hInt119 : (-356751113167196160653713267627457195720217072178282671517563742801500361347190661943544527137441204638755675685121971203993456793958387245607 : Int) * 1099511627776 ≤ (-1856873180455 : Int) * 211243288598228608868235294027179192717018830478216295764822981931481047501435672339759756122559534421796127862652110848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197641817931590704303094025449965146598480524294625852330453197356008922052609146111903130967949609780536102059677155338312602825109675180032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082E2LogY) * q11EdgeS002G022082E2LogP6) / ((1 : Rat) - (q11EdgeS002G022082E2LogY ^ 2))))) + ((q11EdgeS002G022082E2LogUp - q11EdgeS002G022082E2LogDown) / q11EdgeS002G022082E2LogDown)) + ((q11EdgeS002G022082E2LogK : Rat) * L2.lo))) = N3.frac (-1856873180455) 1099511627776 := root129_rup_cert (-1856873180455 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G022082E2LogPositive.lo = N3.frac (-928436590273) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G022082E2LogPositive.hi = N3.frac (-1856873180455) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1856873180546 : Int) * 549755813888 = (-928436590273 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082E2LogY) * q11EdgeS002G022082E2LogP6) / ((1 : Rat) - (q11EdgeS002G022082E2LogY ^ 2))))) + ((q11EdgeS002G022082E2LogK : Rat) * L2.hi))) = q11EdgeS002G022082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1856873180455 : Int) * 1099511627776 = (-1856873180455 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G022082E2LogY * q11EdgeS002G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082E2LogY) * q11EdgeS002G022082E2LogP6) / ((1 : Rat) - (q11EdgeS002G022082E2LogY ^ 2))))) + ((q11EdgeS002G022082E2LogUp - q11EdgeS002G022082E2LogDown) / q11EdgeS002G022082E2LogDown)) + ((q11EdgeS002G022082E2LogK : Rat) * L2.lo))) = q11EdgeS002G022082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G022082E2LogValue : QI := ⟨((-928436590273 : Rat) / 549755813888), ((-1856873180455 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082E2LogValue_exact : logI q11EdgeS002G022082E2LogArgument = q11EdgeS002G022082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082E2LogArgument q11EdgeS002G022082E2LogK q11EdgeS002G022082E2LogPositive q11EdgeS002G022082E2LogValue q11EdgeS002G022082E2LogK_exact q11EdgeS002G022082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082E2LogArgument = N3.frac (4675954777213116544796828386397357471953921) (25311268500262949416796221301077248025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt7 : (0 : Int) * 25311268500262949416796221301077248025000000 < (4675954777213116544796828386397357471953921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4675954777213116544796828386397357471953920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082E2LogPositive.lo = N3.frac (-928436590273) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G022082E2LogPositive.hi = N3.frac (-1856873180455) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G022082E2LogValue.lo = N3.frac (-928436590273) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G022082E2LogValue.hi = N3.frac (-1856873180455) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-928436590273 : Int) * 549755813888 = (-928436590273 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G022082E2LogPositive.lo = q11EdgeS002G022082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1856873180455 : Int) * 1099511627776 = (-1856873180455 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G022082E2LogPositive.hi = q11EdgeS002G022082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082E2AtanMagnitude : Rat := ((1965278088903077657089 : Rat) / 902018187450000000000)
def q11EdgeS002G022082E2AtanReduced : Rat := ((902018187450000000000 : Rat) / 1965278088903077657089)
def q11EdgeS002G022082E2AtanRatio : Rat := ((-161241714003077657089 : Rat) / 4832574365256155314178)
def q11EdgeS002G022082E2AtanDown : Rat := ((-9171464629 : Rat) / 274877906944)
def q11EdgeS002G022082E2AtanUp : Rat := ((-36685858515 : Rat) / 1099511627776)
def q11EdgeS002G022082E2AtanIndex : Nat := 2
theorem q11EdgeS002G022082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082E2AtanArgument = q11EdgeS002G022082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082E2AtanArgument = N3.frac (1965278088903077657089) (902018187450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (0 : Int) * 902018187450000000000 ≤ (1965278088903077657089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1965278088903077657089 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082E2AtanMagnitude = N3.frac (1965278088903077657089) (902018187450000000000) := rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1965278088903077657089 : Int) * 902018187450000000000 = (1965278088903077657089 : Int) * 902018187450000000000 := rfl
  have hBridge11 : q11EdgeS002G022082E2AtanArgument = q11EdgeS002G022082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082E2AtanMagnitude = q11EdgeS002G022082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G022082E2AtanMagnitude = N3.frac (1965278088903077657089) (902018187450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (1 : Int) * 902018187450000000000 < (1965278088903077657089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1063259901453077657088 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1965278088903077657089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1965278088903077657089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 902018187450000000000 * (1965278088903077657089 : Int) = (902018187450000000000 : Int) * 1 * (1965278088903077657089 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082E2AtanMagnitude) = N3.frac (902018187450000000000) (1965278088903077657089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082E2AtanReduced = N3.frac (902018187450000000000) (1965278088903077657089) := rfl
  have hInt14 : (1965278088903077657089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1965278088903077657089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (902018187450000000000 : Int) * 1965278088903077657089 = (902018187450000000000 : Int) * 1965278088903077657089 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082E2AtanMagnitude) = q11EdgeS002G022082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082E2AtanIndex_exact : atIdx q11EdgeS002G022082E2AtanReduced = q11EdgeS002G022082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G022082E2AtanReduced = N3.frac (902018187450000000000) (1965278088903077657089) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1965278088903077657089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1965278088903077657088 rfl
  have hInt12 : (1 : Int) * 1965278088903077657089 ≤ (902018187450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5250867410696922342911 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G022082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1965278088903077657089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1965278088903077657088 rfl
  have hInt24 : (3 : Int) * 1965278088903077657089 ≤ (902018187450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1320311232890767028733 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G022082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1965278088903077657089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1965278088903077657088 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (902018187450000000000 : Int) * 8 < (5 : Int) * 1965278088903077657089 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2610244944915388285444 rfl
  have hBridge37 : q11EdgeS002G022082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G022082E2AtanIndex]
theorem q11EdgeS002G022082E2AtanRatio_exact : (q11EdgeS002G022082E2AtanReduced - (q11EdgeS002G022082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082E2AtanReduced * ((q11EdgeS002G022082E2AtanIndex : Rat) / 4)) = q11EdgeS002G022082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G022082E2AtanReduced = N3.frac (902018187450000000000) (1965278088903077657089) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G022082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G022082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G022082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1965278088903077657089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3930556177806155314178 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((902018187450000000000 : Int) * 2 - (1 : Int) * 1965278088903077657089) * (3930556177806155314178 : Int) = (-161241714003077657089 : Int) * 1965278088903077657089 * 2 := rfl
  have hBridge16 : (q11EdgeS002G022082E2AtanReduced - ((q11EdgeS002G022082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-161241714003077657089) (3930556177806155314178) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1965278088903077657089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1965278088903077657089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (902018187450000000000 : Int) * (1 : Int) * (1965278088903077657089 : Int) = (451009093725000000000 : Int) * 1965278088903077657089 * 2 := rfl
  have hBridge22 : (q11EdgeS002G022082E2AtanReduced * ((q11EdgeS002G022082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (451009093725000000000) (1965278088903077657089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1965278088903077657089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1965278088903077657089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1965278088903077657089 + (451009093725000000000 : Int) * 1) * (1965278088903077657089 : Int) = (2416287182628077657089 : Int) * 1 * 1965278088903077657089 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082E2AtanReduced * ((q11EdgeS002G022082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2416287182628077657089) (1965278088903077657089) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3930556177806155314178 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1965278088903077657089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4832574365256155314178 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2416287182628077657089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-161241714003077657089 : Int) * 1965278088903077657089 * (4832574365256155314178 : Int) = (-161241714003077657089 : Int) * 3930556177806155314178 * (2416287182628077657089 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082E2AtanReduced - ((q11EdgeS002G022082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082E2AtanReduced * ((q11EdgeS002G022082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-161241714003077657089) (4832574365256155314178) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082E2AtanRatio = N3.frac (-161241714003077657089) (4832574365256155314178) := rfl
  have hInt35 : (4832574365256155314178 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4832574365256155314178 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-161241714003077657089 : Int) * 4832574365256155314178 = (-161241714003077657089 : Int) * 4832574365256155314178 := rfl
  have hBridge38 : ((q11EdgeS002G022082E2AtanReduced - ((q11EdgeS002G022082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082E2AtanReduced * ((q11EdgeS002G022082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082E2AtanDown_exact : rdn q11EdgeS002G022082E2AtanRatio = q11EdgeS002G022082E2AtanDown := by
  have hBridge1 : q11EdgeS002G022082E2AtanRatio = N3.frac (-161241714003077657089) (4832574365256155314178) := rfl
  have hInt2 : 0 < (4832574365256155314178 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-36685858516 : Int) * 4832574365256155314178 ≤ (-161241714003077657089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2919652134392901135784 rfl
  have hInt4 : (-161241714003077657089 : Int) * 1099511627776 < ((-36685858516 : Int)+1) * 4832574365256155314178 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1912922230863254178393 rfl
  have hBridge5 : (rdn q11EdgeS002G022082E2AtanRatio) = N3.frac (-36685858516) 1099511627776 := root129_rdn_cert (-36685858516 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082E2AtanDown = N3.frac (-9171464629) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-36685858516 : Int) * 274877906944 = (-9171464629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082E2AtanRatio) = q11EdgeS002G022082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082E2AtanUp_exact : rup q11EdgeS002G022082E2AtanRatio = q11EdgeS002G022082E2AtanUp := by
  have hBridge1 : q11EdgeS002G022082E2AtanRatio = N3.frac (-161241714003077657089) (4832574365256155314178) := rfl
  have hInt2 : 0 < (4832574365256155314178 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-36685858515 : Int)-1) * 4832574365256155314178 < (-161241714003077657089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2919652134392901135783 rfl
  have hInt4 : (-161241714003077657089 : Int) * 1099511627776 ≤ (-36685858515 : Int) * 4832574365256155314178 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1912922230863254178394 rfl
  have hBridge5 : (rup q11EdgeS002G022082E2AtanRatio) = N3.frac (-36685858515) 1099511627776 := root129_rup_cert (-36685858515 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082E2AtanUp = N3.frac (-36685858515) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-36685858515 : Int) * 1099511627776 = (-36685858515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082E2AtanRatio) = q11EdgeS002G022082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082E2AtanH0 : Rat := ((8529832590772426876505304222525003418773648879890318536392855165098269982814171554484041873324301686379495137915191933 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G022082E2AtanH1 : Rat := ((37619299936237727775415521729024750854052460521176321835403273010606906697354499131181622657627 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G022082E2AtanH2 : Rat := ((298694387303500287592029917352982888500367191757673819755126828129950733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G022082E2AtanH3 : Rat := ((564701150296516380456889353332124942901674711055 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G022082E2AtanH4 : Rat := ((830379459114088574641727 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G022082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082E2AtanP1 : Rat := ((84115763440998107641 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G022082E2AtanP2 : Rat := ((7075461659261953806037021108943022584881 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G022082E2AtanP3 : Rat := ((595157859166330463686529605996532338886141840826245297175721 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G022082E2AtanP4 : Rat := ((50062157691685920503156750978297317906574478524172443160983928931891642849784161 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G022082E2AtanP5 : Rat := ((4211016613739796765939197677955765084788067634453007661846736922397385554210533959047286426294874201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G022082E2AtanP6 : Rat := ((354212877327449646335970238040195440400021746065497569451979978303012893245608225015388746475357711638275508699151869841 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G022082E2AtanH6_exact : hsum (-q11EdgeS002G022082E2AtanDown ^ 2) 6 0 = q11EdgeS002G022082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G022082E2AtanDown = N3.frac (-9171464629) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9171464629 : Int) * (-9171464629 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84115763440998107641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E2AtanDown ^ 2) = (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) := pow_two q11EdgeS002G022082E2AtanDown
  have hBridge8 : (q11EdgeS002G022082E2AtanDown ^ 2) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082E2AtanDown ^ 2)) = N3.frac (-84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082E2AtanH5_exact : hsum (-q11EdgeS002G022082E2AtanDown ^ 2) 5 1 = q11EdgeS002G022082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G022082E2AtanDown = N3.frac (-9171464629) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9171464629 : Int) * (-9171464629 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84115763440998107641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E2AtanDown ^ 2) = (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) := pow_two q11EdgeS002G022082E2AtanDown
  have hBridge8 : (q11EdgeS002G022082E2AtanDown ^ 2) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082E2AtanDown ^ 2)) = N3.frac (-84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-84115763440998107641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH6)) = q11EdgeS002G022082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082E2AtanDown ^ 2) 5 0 q11EdgeS002G022082E2AtanH6 q11EdgeS002G022082E2AtanH5 q11EdgeS002G022082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e296e0408bc877a9 : q11EdgeS002G022082E2AtanH4 = N3.frac (830379459114088574641727) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E2AtanH4_exact : hsum (-q11EdgeS002G022082E2AtanDown ^ 2) 4 2 = q11EdgeS002G022082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G022082E2AtanDown = N3.frac (-9171464629) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9171464629 : Int) * (-9171464629 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84115763440998107641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E2AtanDown ^ 2) = (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) := pow_two q11EdgeS002G022082E2AtanDown
  have hBridge8 : (q11EdgeS002G022082E2AtanDown ^ 2) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082E2AtanDown ^ 2)) = N3.frac (-84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082E2AtanH4 = N3.frac (830379459114088574641727) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e296e0408bc877a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-84115763440998107641 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-84115763440998107641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH5) = N3.frac (-84115763440998107641) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-84115763440998107641 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830379459114088574641727 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH5)) = N3.frac (830379459114088574641727) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830379459114088574641727 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830379459114088574641727 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH5)) = q11EdgeS002G022082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082E2AtanDown ^ 2) 4 1 q11EdgeS002G022082E2AtanH5 q11EdgeS002G022082E2AtanH4 q11EdgeS002G022082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d64e0400346e60c2 : q11EdgeS002G022082E2AtanH3 = N3.frac (564701150296516380456889353332124942901674711055) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E2AtanH3_exact : hsum (-q11EdgeS002G022082E2AtanDown ^ 2) 3 3 = q11EdgeS002G022082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G022082E2AtanDown = N3.frac (-9171464629) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9171464629 : Int) * (-9171464629 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84115763440998107641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E2AtanDown ^ 2) = (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) := pow_two q11EdgeS002G022082E2AtanDown
  have hBridge8 : (q11EdgeS002G022082E2AtanDown ^ 2) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082E2AtanDown ^ 2)) = N3.frac (-84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082E2AtanH3 = N3.frac (564701150296516380456889353332124942901674711055) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d64e0400346e60c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082E2AtanH4 = N3.frac (830379459114088574641727) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e296e0408bc877a9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-84115763440998107641 : Int) * (830379459114088574641727 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-69848002149104634598841509982161586556136007 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH4) = N3.frac (-69848002149104634598841509982161586556136007) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-69848002149104634598841509982161586556136007 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564701150296516380456889353332124942901674711055 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH4)) = N3.frac (564701150296516380456889353332124942901674711055) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564701150296516380456889353332124942901674711055 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564701150296516380456889353332124942901674711055 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH4)) = q11EdgeS002G022082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082E2AtanDown ^ 2) 3 2 q11EdgeS002G022082E2AtanH4 q11EdgeS002G022082E2AtanH3 q11EdgeS002G022082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c2f66055c67908be : q11EdgeS002G022082E2AtanH2 = N3.frac (298694387303500287592029917352982888500367191757673819755126828129950733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E2AtanH2_exact : hsum (-q11EdgeS002G022082E2AtanDown ^ 2) 2 4 = q11EdgeS002G022082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G022082E2AtanDown = N3.frac (-9171464629) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9171464629 : Int) * (-9171464629 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84115763440998107641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E2AtanDown ^ 2) = (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) := pow_two q11EdgeS002G022082E2AtanDown
  have hBridge8 : (q11EdgeS002G022082E2AtanDown ^ 2) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082E2AtanDown ^ 2)) = N3.frac (-84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082E2AtanH2 = N3.frac (298694387303500287592029917352982888500367191757673819755126828129950733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c2f66055c67908be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082E2AtanH3 = N3.frac (564701150296516380456889353332124942901674711055) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d64e0400346e60c2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-84115763440998107641 : Int) * (564701150296516380456889353332124942901674711055 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-47500268373201290247589186378155281784293119891209583070000462671255 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH3) = N3.frac (-47500268373201290247589186378155281784293119891209583070000462671255) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-47500268373201290247589186378155281784293119891209583070000462671255 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298694387303500287592029917352982888500367191757673819755126828129950733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH3)) = N3.frac (298694387303500287592029917352982888500367191757673819755126828129950733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298694387303500287592029917352982888500367191757673819755126828129950733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298694387303500287592029917352982888500367191757673819755126828129950733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH3)) = q11EdgeS002G022082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082E2AtanDown ^ 2) 2 3 q11EdgeS002G022082E2AtanH3 q11EdgeS002G022082E2AtanH2 q11EdgeS002G022082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_12ea9e62640fe5a3 : q11EdgeS002G022082E2AtanH1 = N3.frac (37619299936237727775415521729024750854052460521176321835403273010606906697354499131181622657627) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E2AtanH1_exact : hsum (-q11EdgeS002G022082E2AtanDown ^ 2) 1 5 = q11EdgeS002G022082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G022082E2AtanDown = N3.frac (-9171464629) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9171464629 : Int) * (-9171464629 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84115763440998107641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E2AtanDown ^ 2) = (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) := pow_two q11EdgeS002G022082E2AtanDown
  have hBridge8 : (q11EdgeS002G022082E2AtanDown ^ 2) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082E2AtanDown ^ 2)) = N3.frac (-84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082E2AtanH1 = N3.frac (37619299936237727775415521729024750854052460521176321835403273010606906697354499131181622657627) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_12ea9e62640fe5a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082E2AtanH2 = N3.frac (298694387303500287592029917352982888500367191757673819755126828129950733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c2f66055c67908be
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-84115763440998107641 : Int) * (298694387303500287592029917352982888500367191757673819755126828129950733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-25124906423575098825354592780557562178675393770180076352602493462059722271963199087560850853 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH2) = N3.frac (-25124906423575098825354592780557562178675393770180076352602493462059722271963199087560850853) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-25124906423575098825354592780557562178675393770180076352602493462059722271963199087560850853 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37619299936237727775415521729024750854052460521176321835403273010606906697354499131181622657627 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH2)) = N3.frac (37619299936237727775415521729024750854052460521176321835403273010606906697354499131181622657627) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37619299936237727775415521729024750854052460521176321835403273010606906697354499131181622657627 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37619299936237727775415521729024750854052460521176321835403273010606906697354499131181622657627 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH2)) = q11EdgeS002G022082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082E2AtanDown ^ 2) 1 4 q11EdgeS002G022082E2AtanH2 q11EdgeS002G022082E2AtanH1 q11EdgeS002G022082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_873a87c054cdda47 : q11EdgeS002G022082E2AtanH0 = N3.frac (8529832590772426876505304222525003418773648879890318536392855165098269982814171554484041873324301686379495137915191933) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E2AtanH0_exact : hsum (-q11EdgeS002G022082E2AtanDown ^ 2) 0 6 = q11EdgeS002G022082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G022082E2AtanDown = N3.frac (-9171464629) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9171464629 : Int) * (-9171464629 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84115763440998107641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E2AtanDown ^ 2) = (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) := pow_two q11EdgeS002G022082E2AtanDown
  have hBridge8 : (q11EdgeS002G022082E2AtanDown ^ 2) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082E2AtanDown ^ 2)) = N3.frac (-84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082E2AtanH0 = N3.frac (8529832590772426876505304222525003418773648879890318536392855165098269982814171554484041873324301686379495137915191933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_873a87c054cdda47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082E2AtanH1 = N3.frac (37619299936237727775415521729024750854052460521176321835403273010606906697354499131181622657627) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_12ea9e62640fe5a3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-84115763440998107641 : Int) * (37619299936237727775415521729024750854052460521176321835403273010606906697354499131181622657627 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-3164376134252527903875399162347945888932155869854757634697125258694138325693118550360162499212857082690236235627907 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH1) = N3.frac (-3164376134252527903875399162347945888932155869854757634697125258694138325693118550360162499212857082690236235627907) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-3164376134252527903875399162347945888932155869854757634697125258694138325693118550360162499212857082690236235627907 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8529832590772426876505304222525003418773648879890318536392855165098269982814171554484041873324301686379495137915191933 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH1)) = N3.frac (8529832590772426876505304222525003418773648879890318536392855165098269982814171554484041873324301686379495137915191933) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8529832590772426876505304222525003418773648879890318536392855165098269982814171554484041873324301686379495137915191933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8529832590772426876505304222525003418773648879890318536392855165098269982814171554484041873324301686379495137915191933 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082E2AtanDown ^ 2)) * q11EdgeS002G022082E2AtanH1)) = q11EdgeS002G022082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082E2AtanDown ^ 2) 0 5 q11EdgeS002G022082E2AtanH1 q11EdgeS002G022082E2AtanH0 q11EdgeS002G022082E2AtanH1_exact hBridge33
theorem q11EdgeS002G022082E2AtanP0_exact : (q11EdgeS002G022082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G022082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1f2babc166731030 : q11EdgeS002G022082E2AtanP1 = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E2AtanP1_exact : (q11EdgeS002G022082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G022082E2AtanP1 = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1f2babc166731030
  have hBridge2 : q11EdgeS002G022082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082E2AtanDown = N3.frac (-9171464629) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9171464629 : Int) * (-9171464629 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84115763440998107641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E2AtanDown ^ 2) = (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) := pow_two q11EdgeS002G022082E2AtanDown
  have hBridge10 : (q11EdgeS002G022082E2AtanDown ^ 2) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (84115763440998107641 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84115763440998107641 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082E2AtanP0 * (q11EdgeS002G022082E2AtanDown ^ 2)) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84115763440998107641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (84115763440998107641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082E2AtanP0 * (q11EdgeS002G022082E2AtanDown ^ 2)) = q11EdgeS002G022082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E2AtanDown ^ 2) 0 q11EdgeS002G022082E2AtanP0 q11EdgeS002G022082E2AtanP1 q11EdgeS002G022082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f0f8dd95354994ff : q11EdgeS002G022082E2AtanP2 = N3.frac (7075461659261953806037021108943022584881) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E2AtanP2_exact : (q11EdgeS002G022082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G022082E2AtanP2 = N3.frac (7075461659261953806037021108943022584881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f0f8dd95354994ff
  have hBridge2 : q11EdgeS002G022082E2AtanP1 = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1f2babc166731030
  have hBridge3 : q11EdgeS002G022082E2AtanDown = N3.frac (-9171464629) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9171464629 : Int) * (-9171464629 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84115763440998107641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E2AtanDown ^ 2) = (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) := pow_two q11EdgeS002G022082E2AtanDown
  have hBridge10 : (q11EdgeS002G022082E2AtanDown ^ 2) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84115763440998107641 : Int) * (84115763440998107641 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (7075461659261953806037021108943022584881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082E2AtanP1 * (q11EdgeS002G022082E2AtanDown ^ 2)) = N3.frac (7075461659261953806037021108943022584881) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7075461659261953806037021108943022584881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (7075461659261953806037021108943022584881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082E2AtanP1 * (q11EdgeS002G022082E2AtanDown ^ 2)) = q11EdgeS002G022082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E2AtanDown ^ 2) 1 q11EdgeS002G022082E2AtanP1 q11EdgeS002G022082E2AtanP2 q11EdgeS002G022082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bb282990c1af5dd7 : q11EdgeS002G022082E2AtanP3 = N3.frac (595157859166330463686529605996532338886141840826245297175721) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E2AtanP3_exact : (q11EdgeS002G022082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G022082E2AtanP3 = N3.frac (595157859166330463686529605996532338886141840826245297175721) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bb282990c1af5dd7
  have hBridge2 : q11EdgeS002G022082E2AtanP2 = N3.frac (7075461659261953806037021108943022584881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f0f8dd95354994ff
  have hBridge3 : q11EdgeS002G022082E2AtanDown = N3.frac (-9171464629) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9171464629 : Int) * (-9171464629 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84115763440998107641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E2AtanDown ^ 2) = (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) := pow_two q11EdgeS002G022082E2AtanDown
  have hBridge10 : (q11EdgeS002G022082E2AtanDown ^ 2) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7075461659261953806037021108943022584881 : Int) * (84115763440998107641 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (595157859166330463686529605996532338886141840826245297175721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082E2AtanP2 * (q11EdgeS002G022082E2AtanDown ^ 2)) = N3.frac (595157859166330463686529605996532338886141840826245297175721) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (595157859166330463686529605996532338886141840826245297175721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (595157859166330463686529605996532338886141840826245297175721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082E2AtanP2 * (q11EdgeS002G022082E2AtanDown ^ 2)) = q11EdgeS002G022082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E2AtanDown ^ 2) 2 q11EdgeS002G022082E2AtanP2 q11EdgeS002G022082E2AtanP3 q11EdgeS002G022082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1a4b365023d487ca : q11EdgeS002G022082E2AtanP4 = N3.frac (50062157691685920503156750978297317906574478524172443160983928931891642849784161) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E2AtanP4_exact : (q11EdgeS002G022082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G022082E2AtanP4 = N3.frac (50062157691685920503156750978297317906574478524172443160983928931891642849784161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1a4b365023d487ca
  have hBridge2 : q11EdgeS002G022082E2AtanP3 = N3.frac (595157859166330463686529605996532338886141840826245297175721) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bb282990c1af5dd7
  have hBridge3 : q11EdgeS002G022082E2AtanDown = N3.frac (-9171464629) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9171464629 : Int) * (-9171464629 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84115763440998107641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E2AtanDown ^ 2) = (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) := pow_two q11EdgeS002G022082E2AtanDown
  have hBridge10 : (q11EdgeS002G022082E2AtanDown ^ 2) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (595157859166330463686529605996532338886141840826245297175721 : Int) * (84115763440998107641 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (50062157691685920503156750978297317906574478524172443160983928931891642849784161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082E2AtanP3 * (q11EdgeS002G022082E2AtanDown ^ 2)) = N3.frac (50062157691685920503156750978297317906574478524172443160983928931891642849784161) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50062157691685920503156750978297317906574478524172443160983928931891642849784161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (50062157691685920503156750978297317906574478524172443160983928931891642849784161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082E2AtanP3 * (q11EdgeS002G022082E2AtanDown ^ 2)) = q11EdgeS002G022082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E2AtanDown ^ 2) 3 q11EdgeS002G022082E2AtanP3 q11EdgeS002G022082E2AtanP4 q11EdgeS002G022082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6fc7e4686b23224d : q11EdgeS002G022082E2AtanP5 = N3.frac (4211016613739796765939197677955765084788067634453007661846736922397385554210533959047286426294874201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E2AtanP5_exact : (q11EdgeS002G022082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G022082E2AtanP5 = N3.frac (4211016613739796765939197677955765084788067634453007661846736922397385554210533959047286426294874201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6fc7e4686b23224d
  have hBridge2 : q11EdgeS002G022082E2AtanP4 = N3.frac (50062157691685920503156750978297317906574478524172443160983928931891642849784161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1a4b365023d487ca
  have hBridge3 : q11EdgeS002G022082E2AtanDown = N3.frac (-9171464629) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9171464629 : Int) * (-9171464629 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84115763440998107641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E2AtanDown ^ 2) = (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) := pow_two q11EdgeS002G022082E2AtanDown
  have hBridge10 : (q11EdgeS002G022082E2AtanDown ^ 2) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50062157691685920503156750978297317906574478524172443160983928931891642849784161 : Int) * (84115763440998107641 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (4211016613739796765939197677955765084788067634453007661846736922397385554210533959047286426294874201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082E2AtanP4 * (q11EdgeS002G022082E2AtanDown ^ 2)) = N3.frac (4211016613739796765939197677955765084788067634453007661846736922397385554210533959047286426294874201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4211016613739796765939197677955765084788067634453007661846736922397385554210533959047286426294874201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (4211016613739796765939197677955765084788067634453007661846736922397385554210533959047286426294874201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082E2AtanP4 * (q11EdgeS002G022082E2AtanDown ^ 2)) = q11EdgeS002G022082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E2AtanDown ^ 2) 4 q11EdgeS002G022082E2AtanP4 q11EdgeS002G022082E2AtanP5 q11EdgeS002G022082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_14496e80c796e775 : q11EdgeS002G022082E2AtanP6 = N3.frac (354212877327449646335970238040195440400021746065497569451979978303012893245608225015388746475357711638275508699151869841) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E2AtanP6_exact : (q11EdgeS002G022082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G022082E2AtanP6 = N3.frac (354212877327449646335970238040195440400021746065497569451979978303012893245608225015388746475357711638275508699151869841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_14496e80c796e775
  have hBridge2 : q11EdgeS002G022082E2AtanP5 = N3.frac (4211016613739796765939197677955765084788067634453007661846736922397385554210533959047286426294874201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6fc7e4686b23224d
  have hBridge3 : q11EdgeS002G022082E2AtanDown = N3.frac (-9171464629) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9171464629 : Int) * (-9171464629 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84115763440998107641 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E2AtanDown ^ 2) = (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanDown) := pow_two q11EdgeS002G022082E2AtanDown
  have hBridge10 : (q11EdgeS002G022082E2AtanDown ^ 2) = N3.frac (84115763440998107641) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4211016613739796765939197677955765084788067634453007661846736922397385554210533959047286426294874201 : Int) * (84115763440998107641 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (354212877327449646335970238040195440400021746065497569451979978303012893245608225015388746475357711638275508699151869841 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082E2AtanP5 * (q11EdgeS002G022082E2AtanDown ^ 2)) = N3.frac (354212877327449646335970238040195440400021746065497569451979978303012893245608225015388746475357711638275508699151869841) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (354212877327449646335970238040195440400021746065497569451979978303012893245608225015388746475357711638275508699151869841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (354212877327449646335970238040195440400021746065497569451979978303012893245608225015388746475357711638275508699151869841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082E2AtanP5 * (q11EdgeS002G022082E2AtanDown ^ 2)) = q11EdgeS002G022082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E2AtanDown ^ 2) 5 q11EdgeS002G022082E2AtanP5 q11EdgeS002G022082E2AtanP6 q11EdgeS002G022082E2AtanP5_exact hBridge19
def q11EdgeS002G022082E2AtanSeries : QI := ⟨((-76842630952854107396097818037756707133123109666272740772846091864411588150856165199838579000366210714549545176301556022913181921209996067894160639382061 : Rat) / (45045 * 2 ^ 494)), ((-76842630950758718552087348277602880572546989468399541227148008384534506718128148183717893947053572560199482146362840674804028770971583322087672576749011 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G022082E2AtanShifted : QI := ⟨((94543182696791224052131257732062902820825680710347277607367130016580692087341908735610237507256540880436425603619427425882766903061798543745100939259038878666874496867 : Rat) / (4295825958251953125 * 2 ^ 494)), ((18908636539398211180938534378255040782359744777541957030286412610771196236696812718240144267407905923652531027799558271125618914578717523755462683236508255100776255929 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G022082E2AtanPositive : QI := ⟨((50117633905175241679097864473215305838108850291902003630075182324504767171608539172707096167774806605907429414975491815879964179361695758779326676269308872554625330759 : Rat) / (859165191650390625 * 2 ^ 494)), ((250588169526076040249149323739734016766381232505747784883834950935864309528328997010112877715337774442037745269728440164152136098768109754306388468148746297200929069213 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS002G022082E2AtanValue : QI := ⟨((1253995142825 : Rat) / 1099511627776), ((1253995142827 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_543d8a4a9f413c89 : q11EdgeS002G022082E2AtanSeries.lo = N3.frac (-76842630952854107396097818037756707133123109666272740772846091864411588150856165199838579000366210714549545176301556022913181921209996067894160639382061) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce24dc2a0c41637f : q11EdgeS002G022082E2AtanSeries.hi = N3.frac (-76842630950758718552087348277602880572546989468399541227148008384534506718128148183717893947053572560199482146362840674804028770971583322087672576749011) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E2AtanSeries_exact : atser q11EdgeS002G022082E2AtanRatio = q11EdgeS002G022082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082E2AtanRatio q11EdgeS002G022082E2AtanDown q11EdgeS002G022082E2AtanUp q11EdgeS002G022082E2AtanH0 q11EdgeS002G022082E2AtanP6 q11EdgeS002G022082E2AtanSeries
    q11EdgeS002G022082E2AtanDown_exact q11EdgeS002G022082E2AtanUp_exact q11EdgeS002G022082E2AtanH0_exact q11EdgeS002G022082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082E2AtanDown = N3.frac (-9171464629) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G022082E2AtanUp = N3.frac (-36685858515) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G022082E2AtanH0 = N3.frac (8529832590772426876505304222525003418773648879890318536392855165098269982814171554484041873324301686379495137915191933) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_873a87c054cdda47
  have hBridge7 : q11EdgeS002G022082E2AtanP6 = N3.frac (354212877327449646335970238040195440400021746065497569451979978303012893245608225015388746475357711638275508699151869841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_14496e80c796e775
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-9171464629 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9171464628 rfl
  have hBridge11 : q11EdgeS002G022082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-9171464629 : Int) * (8529832590772426876505304222525003418773648879890318536392855165098269982814171554484041873324301686379495137915191933 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-78231057897560744886357348807772413923386595259179525856070120395018738456472612291888336386148731562754590728266659615255637857 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanH0) = N3.frac (-78231057897560744886357348807772413923386595259179525856070120395018738456472612291888336386148731562754590728266659615255637857) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G022082E2AtanDown) = N3.frac (9171464629) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-9171464629) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (9171464629 : Int) * (354212877327449646335970238040195440400021746065497569451979978303012893245608225015388746475357711638275508699151869841 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (3248650875545020482148910488582362761875877054870530875514305285022270194533048845320110868983391672412825470591253176545943353989 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G022082E2AtanDown) * q11EdgeS002G022082E2AtanP6) = N3.frac (3248650875545020482148910488582362761875877054870530875514305285022270194533048845320110868983391672412825470591253176545943353989) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3248650875545020482148910488582362761875877054870530875514305285022270194533048845320110868983391672412825470591253176545943353989 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (3248650875545020482148910488582362761875877054870530875514305285022270194533048845320110868983391672412825470591253176545943353989 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G022082E2AtanDown) * q11EdgeS002G022082E2AtanP6) / (13 : Rat)) = N3.frac (3248650875545020482148910488582362761875877054870530875514305285022270194533048845320110868983391672412825470591253176545943353989) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-78231057897560744886357348807772413923386595259179525856070120395018738456472612291888336386148731562754590728266659615255637857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (3248650875545020482148910488582362761875877054870530875514305285022270194533048845320110868983391672412825470591253176545943353989 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-76842630952854107396097818037756707133123109666272740772846091864411588150856165199838579000366210714549545176301556022913181921209996067894160639382061 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanH0) - (((-q11EdgeS002G022082E2AtanDown) * q11EdgeS002G022082E2AtanP6) / (13 : Rat))) = N3.frac (-76842630952854107396097818037756707133123109666272740772846091864411588150856165199838579000366210714549545176301556022913181921209996067894160639382061) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-78231057897560744886357348807772413923386595259179525856070120395018738456472612291888336386148731562754590728266659615255637857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (3248650875545020482148910488582362761875877054870530875514305285022270194533048845320110868983391672412825470591253176545943353989 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-76842630952854107373584667470229715191831159980396966833046263874158809183542029574634246552252182216481176854246651733092301410012611554430773196238291 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanH0) + (((-q11EdgeS002G022082E2AtanDown) * q11EdgeS002G022082E2AtanP6) / (13 : Rat))) = N3.frac (-76842630952854107373584667470229715191831159980396966833046263874158809183542029574634246552252182216481176854246651733092301410012611554430773196238291) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-36685858515 : Int) * 274877906944 - (-9171464629 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G022082E2AtanUp - q11EdgeS002G022082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-76842630952854107373584667470229715191831159980396966833046263874158809183542029574634246552252182216481176854246651733092301410012611554430773196238291 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-76842630950758718552087348277602880572546989468399541227148008384534506718128148183717893947053572560199482146362840674804028770971583322087672576749011 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanH0) + (((-q11EdgeS002G022082E2AtanDown) * q11EdgeS002G022082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G022082E2AtanUp - q11EdgeS002G022082E2AtanDown)) = N3.frac (-76842630950758718552087348277602880572546989468399541227148008384534506718128148183717893947053572560199482146362840674804028770971583322087672576749011) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G022082E2AtanSeries.lo = N3.frac (-76842630952854107396097818037756707133123109666272740772846091864411588150856165199838579000366210714549545176301556022913181921209996067894160639382061) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_543d8a4a9f413c89
  have hBridge53 : q11EdgeS002G022082E2AtanSeries.hi = N3.frac (-76842630950758718552087348277602880572546989468399541227148008384534506718128148183717893947053572560199482146362840674804028770971583322087672576749011) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce24dc2a0c41637f
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-76842630952854107396097818037756707133123109666272740772846091864411588150856165199838579000366210714549545176301556022913181921209996067894160639382061 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-76842630952854107396097818037756707133123109666272740772846091864411588150856165199838579000366210714549545176301556022913181921209996067894160639382061 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanH0) - (((-q11EdgeS002G022082E2AtanDown) * q11EdgeS002G022082E2AtanP6) / (13 : Rat))) = q11EdgeS002G022082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-76842630950758718552087348277602880572546989468399541227148008384534506718128148183717893947053572560199482146362840674804028770971583322087672576749011 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-76842630950758718552087348277602880572546989468399541227148008384534506718128148183717893947053572560199482146362840674804028770971583322087672576749011 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G022082E2AtanDown * q11EdgeS002G022082E2AtanH0) + (((-q11EdgeS002G022082E2AtanDown) * q11EdgeS002G022082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G022082E2AtanUp - q11EdgeS002G022082E2AtanDown)) = q11EdgeS002G022082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bb8bdcdfba056516 : q11EdgeS002G022082E2AtanShifted.lo = N3.frac (94543182696791224052131257732062902820825680710347277607367130016580692087341908735610237507256540880436425603619427425882766903061798543745100939259038878666874496867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c05b349d82ddc86 : q11EdgeS002G022082E2AtanShifted.hi = N3.frac (18908636539398211180938534378255040782359744777541957030286412610771196236696812718240144267407905923652531027799558271125618914578717523755462683236508255100776255929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E2AtanShifted_exact : atanS q11EdgeS002G022082E2AtanReduced = q11EdgeS002G022082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082E2AtanReduced q11EdgeS002G022082E2AtanRatio q11EdgeS002G022082E2AtanIndex q11EdgeS002G022082E2AtanSeries q11EdgeS002G022082E2AtanShifted
    q11EdgeS002G022082E2AtanIndex_exact q11EdgeS002G022082E2AtanRatio_exact q11EdgeS002G022082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G022082E2AtanSeries.lo = N3.frac (-76842630952854107396097818037756707133123109666272740772846091864411588150856165199838579000366210714549545176301556022913181921209996067894160639382061) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_543d8a4a9f413c89
  have hBridge9 : q11EdgeS002G022082E2AtanSeries.hi = N3.frac (-76842630950758718552087348277602880572546989468399541227148008384534506718128148183717893947053572560199482146362840674804028770971583322087672576749011) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce24dc2a0c41637f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-76842630952854107396097818037756707133123109666272740772846091864411588150856165199838579000366210714549545176301556022913181921209996067894160639382061 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (94543182696791224052131257732062902820825680710347277607367130016580692087341908735610237507256540880436425603619427425882766903061798543745100939259038878666874496867 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G022082E2AtanSeries.lo) = N3.frac (94543182696791224052131257732062902820825680710347277607367130016580692087341908735610237507256540880436425603619427425882766903061798543745100939259038878666874496867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-76842630950758718552087348277602880572546989468399541227148008384534506718128148183717893947053572560199482146362840674804028770971583322087672576749011 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (18908636539398211180938534378255040782359744777541957030286412610771196236696812718240144267407905923652531027799558271125618914578717523755462683236508255100776255929 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G022082E2AtanSeries.hi) = N3.frac (18908636539398211180938534378255040782359744777541957030286412610771196236696812718240144267407905923652531027799558271125618914578717523755462683236508255100776255929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G022082E2AtanShifted.lo = N3.frac (94543182696791224052131257732062902820825680710347277607367130016580692087341908735610237507256540880436425603619427425882766903061798543745100939259038878666874496867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bb8bdcdfba056516
  have hBridge21 : q11EdgeS002G022082E2AtanShifted.hi = N3.frac (18908636539398211180938534378255040782359744777541957030286412610771196236696812718240144267407905923652531027799558271125618914578717523755462683236508255100776255929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2c05b349d82ddc86
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (94543182696791224052131257732062902820825680710347277607367130016580692087341908735610237507256540880436425603619427425882766903061798543745100939259038878666874496867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (94543182696791224052131257732062902820825680710347277607367130016580692087341908735610237507256540880436425603619427425882766903061798543745100939259038878666874496867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G022082E2AtanSeries.lo) = q11EdgeS002G022082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (18908636539398211180938534378255040782359744777541957030286412610771196236696812718240144267407905923652531027799558271125618914578717523755462683236508255100776255929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (18908636539398211180938534378255040782359744777541957030286412610771196236696812718240144267407905923652531027799558271125618914578717523755462683236508255100776255929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G022082E2AtanSeries.hi) = q11EdgeS002G022082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G022082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_98d9b71eb79df207 : q11EdgeS002G022082E2AtanPositive.lo = N3.frac (50117633905175241679097864473215305838108850291902003630075182324504767171608539172707096167774806605907429414975491815879964179361695758779326676269308872554625330759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e8a7e2e1725ee80 : q11EdgeS002G022082E2AtanPositive.hi = N3.frac (250588169526076040249149323739734016766381232505747784883834950935864309528328997010112877715337774442037745269728440164152136098768109754306388468148746297200929069213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G022082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E2AtanPositive_exact : atanP q11EdgeS002G022082E2AtanMagnitude = q11EdgeS002G022082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082E2AtanMagnitude q11EdgeS002G022082E2AtanReduced q11EdgeS002G022082E2AtanShifted q11EdgeS002G022082E2AtanPositive
    q11EdgeS002G022082E2AtanReduced_exact q11EdgeS002G022082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082E2AtanMagnitude = N3.frac (1965278088903077657089) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (1 : Int) * 902018187450000000000 < (1965278088903077657089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1063259901453077657088 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082E2AtanShifted.lo = N3.frac (94543182696791224052131257732062902820825680710347277607367130016580692087341908735610237507256540880436425603619427425882766903061798543745100939259038878666874496867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bb8bdcdfba056516
  have hBridge24 : q11EdgeS002G022082E2AtanShifted.hi = N3.frac (18908636539398211180938534378255040782359744777541957030286412610771196236696812718240144267407905923652531027799558271125618914578717523755462683236508255100776255929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2c05b349d82ddc86
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (18908636539398211180938534378255040782359744777541957030286412610771196236696812718240144267407905923652531027799558271125618914578717523755462683236508255100776255929 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (50117633905175241679097864473215305838108850291902003630075182324504767171608539172707096167774806605907429414975491815879964179361695758779326676269308872554625330759 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082E2AtanShifted.hi) = N3.frac (50117633905175241679097864473215305838108850291902003630075182324504767171608539172707096167774806605907429414975491815879964179361695758779326676269308872554625330759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (94543182696791224052131257732062902820825680710347277607367130016580692087341908735610237507256540880436425603619427425882766903061798543745100939259038878666874496867 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (250588169526076040249149323739734016766381232505747784883834950935864309528328997010112877715337774442037745269728440164152136098768109754306388468148746297200929069213 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082E2AtanShifted.lo) = N3.frac (250588169526076040249149323739734016766381232505747784883834950935864309528328997010112877715337774442037745269728440164152136098768109754306388468148746297200929069213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082E2AtanPositive.lo = N3.frac (50117633905175241679097864473215305838108850291902003630075182324504767171608539172707096167774806605907429414975491815879964179361695758779326676269308872554625330759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_98d9b71eb79df207
  have hBridge46 : q11EdgeS002G022082E2AtanPositive.hi = N3.frac (250588169526076040249149323739734016766381232505747784883834950935864309528328997010112877715337774442037745269728440164152136098768109754306388468148746297200929069213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e8a7e2e1725ee80
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (50117633905175241679097864473215305838108850291902003630075182324504767171608539172707096167774806605907429414975491815879964179361695758779326676269308872554625330759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (50117633905175241679097864473215305838108850291902003630075182324504767171608539172707096167774806605907429414975491815879964179361695758779326676269308872554625330759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082E2AtanShifted.hi) = q11EdgeS002G022082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (250588169526076040249149323739734016766381232505747784883834950935864309528328997010112877715337774442037745269728440164152136098768109754306388468148746297200929069213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (250588169526076040249149323739734016766381232505747784883834950935864309528328997010112877715337774442037745269728440164152136098768109754306388468148746297200929069213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082E2AtanShifted.lo) = q11EdgeS002G022082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082E2AtanValue_exact : atanI q11EdgeS002G022082E2AtanArgument = q11EdgeS002G022082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082E2AtanArgument q11EdgeS002G022082E2AtanMagnitude q11EdgeS002G022082E2AtanPositive q11EdgeS002G022082E2AtanValue
    q11EdgeS002G022082E2AtanMagnitude_exact q11EdgeS002G022082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082E2AtanArgument = N3.frac (1965278088903077657089) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (0 : Int) * 902018187450000000000 ≤ (1965278088903077657089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1965278088903077657089 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082E2AtanPositive.lo = N3.frac (50117633905175241679097864473215305838108850291902003630075182324504767171608539172707096167774806605907429414975491815879964179361695758779326676269308872554625330759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_98d9b71eb79df207
  have hBridge10 : q11EdgeS002G022082E2AtanPositive.hi = N3.frac (250588169526076040249149323739734016766381232505747784883834950935864309528328997010112877715337774442037745269728440164152136098768109754306388468148746297200929069213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e8a7e2e1725ee80
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1253995142825 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (50117633905175241679097864473215305838108850291902003630075182324504767171608539172707096167774806605907429414975491815879964179361695758779326676269308872554625330759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4456440290553659264130902050496923217464399824803454723098558795738739773212199813515668283575684685631949103192535780026825741883886290806317093055428900630491561984 rfl
  have hInt13 : (50117633905175241679097864473215305838108850291902003630075182324504767171608539172707096167774806605907429414975491815879964179361695758779326676269308872554625330759 : Int) * 1099511627776 < ((1253995142825 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39487048287253800130426612704513444358299851217803928242667292843737782094017907173459078095329001514647552181921139635074878653264095212825508212544571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS002G022082E2AtanPositive.lo) = N3.frac (1253995142825) 1099511627776 := root129_rdn_cert (1253995142825 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1253995142827 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (250588169526076040249149323739734016766381232505747784883834950935864309528328997010112877715337774442037745269728440164152136098768109754306388468148746297200929069213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22282205262934532960407107676448053975047165743510997218825053100671187157359274942130912625029188221091673336998603315889629054055551375257682401046193429902197260287 rfl
  have hInt17 : (250588169526076040249149323739734016766381232505747784883834950935864309528328997010112877715337774442037745269728440164152136098768109754306388468148746297200929069213 : Int) * 1099511627776 ≤ (1253995142827 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 197435237626102764012380466098603783903774089469525917610004205096711422178791259992742819269494242780305833088569773759618892921684356142901444126953806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS002G022082E2AtanPositive.hi) = N3.frac (1253995142827) 1099511627776 := root129_rup_cert (1253995142827 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082E2AtanValue.lo = N3.frac (1253995142825) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G022082E2AtanValue.hi = N3.frac (1253995142827) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1253995142825 : Int) * 1099511627776 = (1253995142825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082E2AtanPositive.lo) = q11EdgeS002G022082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1253995142827 : Int) * 1099511627776 = (1253995142827 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082E2AtanPositive.hi) = q11EdgeS002G022082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082E2 : EV := ⟨⟨((-567350116097 : Rat) / 1099511627776), ((-283675058039 : Rat) / 549755813888)⟩, ⟨((-928436590273 : Rat) / 1099511627776), ((-1856873180455 : Rat) / 2199023255552)⟩, ⟨((1253995142825 : Rat) / 1099511627776), ((1253995142827 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G022082E2AtU_exact : edge q11EdgeS002G022082E2U q11EdgeS002G022082Y = q11EdgeS002G022082E2 := by
  refine q11Edge082_exact q11EdgeS002G022082E2U q11EdgeS002G022082Y q11EdgeS002G022082E2LogArgument q11EdgeS002G022082E2AtanArgument q11EdgeS002G022082E2LogValue q11EdgeS002G022082E2AtanValue q11EdgeS002G022082E2
    q11EdgeS002G022082E2LogArgument_exact q11EdgeS002G022082E2AtanArgument_exact q11EdgeS002G022082E2LogValue_exact q11EdgeS002G022082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082E2U = N3.frac (1965278088903077657089) (5031030560458060805000) := rfl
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
  have hInt18 : (0 : Int) * 5031030560458060805000 ≤ (1965278088903077657089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1965278088903077657089 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082E2LogValue.lo = N3.frac (-928436590273) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G022082E2LogValue.hi = N3.frac (-1856873180455) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-928436590273 : Int) * (1099511627776 : Int) = (-928436590273 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E2LogValue.lo) = N3.frac (-928436590273) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1856873180455 : Int) * (2199023255552 : Int) = (-1856873180455 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E2LogValue.hi) = N3.frac (-1856873180455) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082E2AtanValue.lo = N3.frac (1253995142825) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G022082E2AtanValue.hi = N3.frac (1253995142827) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-928436590273 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2027948218049 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2027948218049) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1965278088903077657089 : Int) * (-2027948218049 : Int) * (5531676600920044015885934919680000 : Int) = (-3985482198361740535765503422599361 : Int) * 5031030560458060805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E2LogValue.lo) - (1 : Rat))) = N3.frac (-3985482198361740535765503422599361) (5531676600920044015885934919680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (1253995142825 : Int) * (8643244688937568774821773312 : Int) = (1767385040315797457103515625 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082E2AtanValue.lo) = N3.frac (1767385040315797457103515625) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3985482198361740535765503422599361 : Int) * 8643244688937568774821773312 + (1767385040315797457103515625 : Int) * 5531676600920044015885934919680000) * (5531676600920044015885934919680000 : Int) = (-2854355772559630163219253422599361 : Int) * 5531676600920044015885934919680000 * 8643244688937568774821773312 := rfl
  have hBridge57 : ((q11EdgeS002G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082E2AtanValue.lo)) = N3.frac (-2854355772559630163219253422599361) (5531676600920044015885934919680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1856873180455 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4055896436007 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4055896436007) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1965278088903077657089 : Int) * (-4055896436007 : Int) * (11063353201840088031771869839360000 : Int) = (-7970964396544640765440826778403623 : Int) * 5031030560458060805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E2LogValue.hi) - (1 : Rat))) = N3.frac (-7970964396544640765440826778403623) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (1253995142827 : Int) * (8643244688937568774821773312 : Int) = (1767385040318616263939296875 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082E2AtanValue.hi) = N3.frac (1767385040318616263939296875) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7970964396544640765440826778403623 : Int) * 8643244688937568774821773312 + (1767385040318616263939296875 : Int) * 11063353201840088031771869839360000) * (11063353201840088031771869839360000 : Int) = (-5708711544936811947598526778403623 : Int) * 11063353201840088031771869839360000 * 8643244688937568774821773312 := rfl
  have hBridge77 : ((q11EdgeS002G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082E2AtanValue.hi)) = N3.frac (-5708711544936811947598526778403623) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5531676600920044015885934919680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-567350116097 : Int) * 5531676600920044015885934919680000 ≤ (-2854355772559630163219253422599361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4184314641485393924151731881508864 rfl
  have hInt80 : (-2854355772559630163219253422599361 : Int) * 1099511627776 < ((-567350116097 : Int)+1) * 5531676600920044015885934919680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1347361959434650091734203038171135 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082E2AtanValue.lo))) = N3.frac (-567350116097) 1099511627776 := root129_rdn_cert (-567350116097 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11063353201840088031771869839360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-567350116078 : Int)-1) * 11063353201840088031771869839360000 < (-5708711544936811947598526778403623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9832385653288001145682315603607551 rfl
  have hInt84 : (-5708711544936811947598526778403623 : Int) * 1099511627776 ≤ (-567350116078 : Int) * 11063353201840088031771869839360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1230967548552086886089554235752448 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082E2AtanValue.hi))) = N3.frac (-567350116078) 1099511627776 := root129_rup_cert (-567350116078 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082E2.g.lo = N3.frac (-567350116097) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-567350116097 : Int) * 1099511627776 = (-567350116097 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082E2AtanValue.lo))) = q11EdgeS002G022082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082E2.g.hi = N3.frac (-283675058039) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-567350116078 : Int) * 549755813888 = (-283675058039 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082E2AtanValue.hi))) = q11EdgeS002G022082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082E2.l.lo = N3.frac (-928436590273) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-928436590273 : Int) * 1099511627776 = (-928436590273 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E2LogValue.lo) = q11EdgeS002G022082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082E2.l.hi = N3.frac (-1856873180455) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1856873180455 : Int) * 2199023255552 = (-1856873180455 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E2LogValue.hi) = q11EdgeS002G022082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082E2.a.lo = N3.frac (1253995142825) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1253995142825 : Int) * 1099511627776 = (1253995142825 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G022082E2AtanValue.lo = q11EdgeS002G022082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082E2.a.hi = N3.frac (1253995142827) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1253995142827 : Int) * 1099511627776 = (1253995142827 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G022082E2AtanValue.hi = q11EdgeS002G022082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082E2_exact : edge (q11EdgeS002G022082X - 2) q11EdgeS002G022082Y = q11EdgeS002G022082E2 := by
  rw [q11EdgeS002G022082E2U_exact]
  exact q11EdgeS002G022082E2AtU_exact

end Li2Lean.P0.Q11Data
end
