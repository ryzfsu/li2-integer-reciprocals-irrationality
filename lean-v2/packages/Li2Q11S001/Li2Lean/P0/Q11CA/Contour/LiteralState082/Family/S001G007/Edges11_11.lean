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
def q11EdgeS001G007082F02U : Rat := ((24547608184269462336509 : Rat) / 5006642345846226205000)
def q11EdgeS001G007082F02LogArgument : Rat := ((602759233197674063778211290730108889554307081 : Rat) / 25066467579220602928519400240028702025000000)
def q11EdgeS001G007082F02AtanArgument : Rat := ((24547608184269462336509 : Rat) / 417331557950000000000)
theorem q11EdgeS001G007082F02U_exact : q11EdgeS001G007082X + frequencyEdge 2 = q11EdgeS001G007082F02U := by
  have hBridge1 : q11EdgeS001G007082X = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031002319653896824009 : Int) * 2 + (5 : Int) * 5006642345846226205000) * (5006642345846226205000 : Int) = (24547608184269462336509 : Int) * 5006642345846226205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G007082X + frequencyEdge 2) = N3.frac (24547608184269462336509) (5006642345846226205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G007082F02U = N3.frac (24547608184269462336509) (5006642345846226205000) := rfl
  have hInt9 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24547608184269462336509 : Int) * 5006642345846226205000 = (24547608184269462336509 : Int) * 5006642345846226205000 := rfl
  have hBridge12 : (q11EdgeS001G007082X + frequencyEdge 2) = q11EdgeS001G007082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G007082F02LogArgument_exact : q11EdgeS001G007082F02U ^ 2 + q11EdgeS001G007082Y ^ 2 = q11EdgeS001G007082F02LogArgument := by
  have hBridge1 : q11EdgeS001G007082F02U = N3.frac (24547608184269462336509) (5006642345846226205000) := rfl
  have hInt2 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24547608184269462336509 : Int) * (24547608184269462336509 : Int) * (25066467579220602928519400240028702025000000 : Int) = (602585067568413089570008790730108889554307081 : Int) * 5006642345846226205000 * 5006642345846226205000 := rfl
  have hBridge6 : (q11EdgeS001G007082F02U * q11EdgeS001G007082F02U) = N3.frac (602585067568413089570008790730108889554307081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F02U ^ 2) = (q11EdgeS001G007082F02U * q11EdgeS001G007082F02U) := pow_two q11EdgeS001G007082F02U
  have hBridge8 : (q11EdgeS001G007082F02U ^ 2) = N3.frac (602585067568413089570008790730108889554307081) (25066467579220602928519400240028702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((602585067568413089570008790730108889554307081 : Int) * 1002658703168824117140776009601148081 + (6966625170438968328100000000000000 : Int) * 25066467579220602928519400240028702025000000) * (25066467579220602928519400240028702025000000 : Int) = (602759233197674063778211290730108889554307081 : Int) * 25066467579220602928519400240028702025000000 * 1002658703168824117140776009601148081 := rfl
  have hBridge21 : ((q11EdgeS001G007082F02U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = N3.frac (602759233197674063778211290730108889554307081) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G007082F02LogArgument = N3.frac (602759233197674063778211290730108889554307081) (25066467579220602928519400240028702025000000) := rfl
  have hInt23 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (602759233197674063778211290730108889554307081 : Int) * 25066467579220602928519400240028702025000000 = (602759233197674063778211290730108889554307081 : Int) * 25066467579220602928519400240028702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G007082F02U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = q11EdgeS001G007082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G007082F02AtanArgument_exact : q11EdgeS001G007082F02U / q11EdgeS001G007082Y = q11EdgeS001G007082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G007082F02U = N3.frac (24547608184269462336509) (5006642345846226205000) := rfl
  have hBridge2 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83466311590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24547608184269462336509 : Int) * 1001328469169245241 * (417331557950000000000 : Int) = (24547608184269462336509 : Int) * 5006642345846226205000 * (83466311590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G007082F02U / q11EdgeS001G007082Y) = N3.frac (24547608184269462336509) (417331557950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G007082F02AtanArgument = N3.frac (24547608184269462336509) (417331557950000000000) := rfl
  have hInt10 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24547608184269462336509 : Int) * 417331557950000000000 = (24547608184269462336509 : Int) * 417331557950000000000 := rfl
  have hBridge13 : (q11EdgeS001G007082F02U / q11EdgeS001G007082Y) = q11EdgeS001G007082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G007082F02LogK : Int := 5
def q11EdgeS001G007082F02LogDown : Rat := ((12909832557 : Rat) / 17179869184)
def q11EdgeS001G007082F02LogUp : Rat := ((826229283649 : Rat) / 1099511627776)
def q11EdgeS001G007082F02LogY : Rat := ((-4270036627 : Rat) / 30089701741)
theorem q11EdgeS001G007082F02LogK_exact : logRed q11EdgeS001G007082F02LogArgument = q11EdgeS001G007082F02LogK := by
  have hBridge1 : q11EdgeS001G007082F02LogArgument = N3.frac (602759233197674063778211290730108889554307081) (25066467579220602928519400240028702025000000) := rfl
  have hInt2 : (25066467579220602928519400240028702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4786977135338907573891125686193893803067321 : Int) * 602759233197674063778211290730108889554307081 + (-115109744055982958938662016094225489621534422 : Int) * 25066467579220602928519400240028702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G007082F02LogArgument.num = (602759233197674063778211290730108889554307081 : Int) ∧ q11EdgeS001G007082F02LogArgument.den = (25066467579220602928519400240028702025000000 : Nat) := N3.canonical hInt2 (4786977135338907573891125686193893803067321) (-115109744055982958938662016094225489621534422) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 602759233197674063778211290730108889554307081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (602759233197674063778211290730108889554307081 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 602759233197674063778211290730108889554307081 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (602759233197674063778211290730108889554307081 : Int) * 1 * (401063481267529646856310403840459232400000000 : Int) = (602759233197674063778211290730108889554307081 : Int) * 25066467579220602928519400240028702025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G007082F02LogArgument / pow2z (4 : Int)) = N3.frac (602759233197674063778211290730108889554307081) (401063481267529646856310403840459232400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (401063481267529646856310403840459232400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401063481267529646856310403840459232399999999 rfl
  have hInt41 : (4 : Int) * 401063481267529646856310403840459232400000000 < (602759233197674063778211290730108889554307081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204023774522903603909392256828489739062921242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G007082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G007082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G007082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 602759233197674063778211290730108889554307081 : Int) - (Nat.log2 25066467579220602928519400240028702025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G007082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G007082F02LogDown_exact : rdn (q11EdgeS001G007082F02LogArgument / pow2z q11EdgeS001G007082F02LogK) = q11EdgeS001G007082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G007082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G007082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F02LogArgument = N3.frac (602759233197674063778211290730108889554307081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802126962535059293712620807680918464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602759233197674063778211290730108889554307081 : Int) * 1 * (802126962535059293712620807680918464800000000 : Int) = (602759233197674063778211290730108889554307081 : Int) * 25066467579220602928519400240028702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F02LogArgument / pow2z q11EdgeS001G007082F02LogK) = N3.frac (602759233197674063778211290730108889554307081) (802126962535059293712620807680918464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802126962535059293712620807680918464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826229283648 : Int) * 802126962535059293712620807680918464800000000 ≤ (602759233197674063778211290730108889554307081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100013112494416605459565317184078191673081856 rfl
  have hInt18 : (602759233197674063778211290730108889554307081 : Int) * 1099511627776 < ((826229283648 : Int)+1) * 802126962535059293712620807680918464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 702113850040642688253055490496840273126918143 rfl
  have hBridge19 : (rdn (q11EdgeS001G007082F02LogArgument / pow2z q11EdgeS001G007082F02LogK)) = N3.frac (826229283648) 1099511627776 := root129_rdn_cert (826229283648 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082F02LogDown = N3.frac (12909832557) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826229283648 : Int) * 17179869184 = (12909832557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G007082F02LogArgument / pow2z q11EdgeS001G007082F02LogK)) = q11EdgeS001G007082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082F02LogUp_exact : rup (q11EdgeS001G007082F02LogArgument / pow2z q11EdgeS001G007082F02LogK) = q11EdgeS001G007082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G007082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G007082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F02LogArgument = N3.frac (602759233197674063778211290730108889554307081) (25066467579220602928519400240028702025000000) := rfl
  have hInt10 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802126962535059293712620807680918464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602759233197674063778211290730108889554307081 : Int) * 1 * (802126962535059293712620807680918464800000000 : Int) = (602759233197674063778211290730108889554307081 : Int) * 25066467579220602928519400240028702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F02LogArgument / pow2z q11EdgeS001G007082F02LogK) = N3.frac (602759233197674063778211290730108889554307081) (802126962535059293712620807680918464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802126962535059293712620807680918464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826229283649 : Int)-1) * 802126962535059293712620807680918464800000000 < (602759233197674063778211290730108889554307081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100013112494416605459565317184078191673081855 rfl
  have hInt18 : (602759233197674063778211290730108889554307081 : Int) * 1099511627776 ≤ (826229283649 : Int) * 802126962535059293712620807680918464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 702113850040642688253055490496840273126918144 rfl
  have hBridge19 : (rup (q11EdgeS001G007082F02LogArgument / pow2z q11EdgeS001G007082F02LogK)) = N3.frac (826229283649) 1099511627776 := root129_rup_cert (826229283649 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082F02LogUp = N3.frac (826229283649) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826229283649 : Int) * 1099511627776 = (826229283649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G007082F02LogArgument / pow2z q11EdgeS001G007082F02LogK)) = q11EdgeS001G007082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082F02LogY_exact : logCoordinate q11EdgeS001G007082F02LogDown = q11EdgeS001G007082F02LogY := by
  have hBridge1 : q11EdgeS001G007082F02LogDown = N3.frac (12909832557) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12909832557 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-4270036627 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS001G007082F02LogDown - (1 : Rat)) = N3.frac (-4270036627) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((12909832557 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (30089701741 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS001G007082F02LogDown + (1 : Rat)) = N3.frac (30089701741) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4270036627 : Int) * 17179869184 * (30089701741 : Int) = (-4270036627 : Int) * 17179869184 * (30089701741 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G007082F02LogDown - (1 : Rat)) / (q11EdgeS001G007082F02LogDown + (1 : Rat))) = N3.frac (-4270036627) (30089701741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G007082F02LogDown = ((q11EdgeS001G007082F02LogDown - (1 : Rat)) / (q11EdgeS001G007082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G007082F02LogDown = N3.frac (-4270036627) (30089701741) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G007082F02LogY = N3.frac (-4270036627) (30089701741) := rfl
  have hInt23 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4270036627 : Int) * 30089701741 = (-4270036627 : Int) * 30089701741 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G007082F02LogDown = q11EdgeS001G007082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G007082F02LogH0 : Rat := ((2122380155966465299220827220030713860646316065097621877831781426372229945542255718351172167632840709099621068 : Rat) / 2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465)
def q11EdgeS001G007082F02LogH1 : Rat := ((785628064459397521859846669941260472679337230129796857610993901928811880248495832362307 : Rat) / 2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265)
def q11EdgeS001G007082F02LogH2 : Rat := ((521844660529922265089061017954843670168652725373645543672108321888 : Rat) / 2571642155522670724682703050750342243108058942700947745294033888065)
def q11EdgeS001G007082F02LogH3 : Rat := ((82445474744520879947804820251229376687670495 : Rat) / 568073808418019864968860981295333726672192773)
def q11EdgeS001G007082F02LogH4 : Rat := ((10123390574649016576052 : Rat) / 89633624935371504677019)
def q11EdgeS001G007082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082F02LogP1 : Rat := ((18233212795921537129 : Rat) / 905390150862338431081)
def q11EdgeS001G007082F02LogP2 : Rat := ((332450048861356877168949961790125562641 : Rat) / 819731325278527943678010074019240586828561)
def q11EdgeS001G007082F02LogP3 : Rat := ((6061632484903632457421746355657158309135187203140696797689 : Rat) / 742176668260511031654459754906303677664663475526969046260904441)
def q11EdgeS001G007082F02LogP4 : Rat := ((110523034987918575061830707659696370394222771273524151924898418740756814894881 : Rat) / 671959445642891785718978958087781075428919019361170077359288338028535395040005330721)
def q11EdgeS001G007082F02LogP5 : Rat := ((2015190015785800713586672608372930834307756729449591662444408848336265657747787659687808073536649 : Rat) / 608385463863991094411624020606706577332419493739239626807550139663318470553806883549360544273823670539401)
def q11EdgeS001G007082F02LogP6 : Rat := ((36743388382038985971825360813026160187933147009511192846094122840527371105564051520385040717923061136613939395740721 : Rat) / 550826206910272642968964934086585163796226448942856251030068043989419595714990276831206400735972494513112194809937699333522481)
theorem q11EdgeS001G007082F02LogH6_exact : hsum (q11EdgeS001G007082F02LogY ^ 2) 6 0 = q11EdgeS001G007082F02LogH6 := by
  have hBridge1 : q11EdgeS001G007082F02LogY = N3.frac (-4270036627) (30089701741) := rfl
  have hInt2 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4270036627 : Int) * (-4270036627 : Int) * (905390150862338431081 : Int) = (18233212795921537129 : Int) * 30089701741 * 30089701741 := rfl
  have hBridge6 : (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) = N3.frac (18233212795921537129) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F02LogY ^ 2) = (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) := pow_two q11EdgeS001G007082F02LogY
  have hBridge8 : (q11EdgeS001G007082F02LogY ^ 2) = N3.frac (18233212795921537129) (905390150862338431081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G007082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G007082F02LogH5_exact : hsum (q11EdgeS001G007082F02LogY ^ 2) 5 1 = q11EdgeS001G007082F02LogH5 := by
  have hBridge1 : q11EdgeS001G007082F02LogY = N3.frac (-4270036627) (30089701741) := rfl
  have hInt2 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4270036627 : Int) * (-4270036627 : Int) * (905390150862338431081 : Int) = (18233212795921537129 : Int) * 30089701741 * 30089701741 := rfl
  have hBridge6 : (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) = N3.frac (18233212795921537129) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F02LogY ^ 2) = (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) := pow_two q11EdgeS001G007082F02LogY
  have hBridge8 : (q11EdgeS001G007082F02LogY ^ 2) = N3.frac (18233212795921537129) (905390150862338431081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18233212795921537129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 905390150862338431081 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH6)) = q11EdgeS001G007082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F02LogY ^ 2) 5 0 q11EdgeS001G007082F02LogH6 q11EdgeS001G007082F02LogH5 q11EdgeS001G007082F02LogH6_exact hBridge32
theorem q11EdgeS001G007082F02LogH4_exact : hsum (q11EdgeS001G007082F02LogY ^ 2) 4 2 = q11EdgeS001G007082F02LogH4 := by
  have hBridge1 : q11EdgeS001G007082F02LogY = N3.frac (-4270036627) (30089701741) := rfl
  have hInt2 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4270036627 : Int) * (-4270036627 : Int) * (905390150862338431081 : Int) = (18233212795921537129 : Int) * 30089701741 * 30089701741 := rfl
  have hBridge6 : (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) = N3.frac (18233212795921537129) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F02LogY ^ 2) = (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) := pow_two q11EdgeS001G007082F02LogY
  have hBridge8 : (q11EdgeS001G007082F02LogY ^ 2) = N3.frac (18233212795921537129) (905390150862338431081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F02LogH4 = N3.frac (10123390574649016576052) (89633624935371504677019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9959291659485722741891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18233212795921537129 : Int) * (1 : Int) * (9959291659485722741891 : Int) = (18233212795921537129 : Int) * 905390150862338431081 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH5) = N3.frac (18233212795921537129) (9959291659485722741891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9959291659485722741891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89633624935371504677019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9959291659485722741891 + (18233212795921537129 : Int) * 9) * (89633624935371504677019 : Int) = (10123390574649016576052 : Int) * 9 * 9959291659485722741891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH5)) = N3.frac (10123390574649016576052) (89633624935371504677019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89633624935371504677019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89633624935371504677019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10123390574649016576052 : Int) * 89633624935371504677019 = (10123390574649016576052 : Int) * 89633624935371504677019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH5)) = q11EdgeS001G007082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F02LogY ^ 2) 4 1 q11EdgeS001G007082F02LogH5 q11EdgeS001G007082F02LogH4 q11EdgeS001G007082F02LogH5_exact hBridge32
theorem q11EdgeS001G007082F02LogH3_exact : hsum (q11EdgeS001G007082F02LogY ^ 2) 3 3 = q11EdgeS001G007082F02LogH3 := by
  have hBridge1 : q11EdgeS001G007082F02LogY = N3.frac (-4270036627) (30089701741) := rfl
  have hInt2 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4270036627 : Int) * (-4270036627 : Int) * (905390150862338431081 : Int) = (18233212795921537129 : Int) * 30089701741 * 30089701741 := rfl
  have hBridge6 : (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) = N3.frac (18233212795921537129) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F02LogY ^ 2) = (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) := pow_two q11EdgeS001G007082F02LogY
  have hBridge8 : (q11EdgeS001G007082F02LogY ^ 2) = N3.frac (18233212795921537129) (905390150862338431081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F02LogH3 = N3.frac (82445474744520879947804820251229376687670495) (568073808418019864968860981295333726672192773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F02LogH4 = N3.frac (10123390574649016576052) (89633624935371504677019) := rfl
  have hInt19 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89633624935371504677019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81153401202574266424122997327904818096027539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18233212795921537129 : Int) * (10123390574649016576052 : Int) * (81153401202574266424122997327904818096027539 : Int) = (184581934563801931954546131903508370234708 : Int) * 905390150862338431081 * 89633624935371504677019 := rfl
  have hBridge23 : ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH4) = N3.frac (184581934563801931954546131903508370234708) (81153401202574266424122997327904818096027539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81153401202574266424122997327904818096027539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (568073808418019864968860981295333726672192773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81153401202574266424122997327904818096027539 + (184581934563801931954546131903508370234708 : Int) * 7) * (568073808418019864968860981295333726672192773 : Int) = (82445474744520879947804820251229376687670495 : Int) * 7 * 81153401202574266424122997327904818096027539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH4)) = N3.frac (82445474744520879947804820251229376687670495) (568073808418019864968860981295333726672192773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (568073808418019864968860981295333726672192773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (568073808418019864968860981295333726672192773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82445474744520879947804820251229376687670495 : Int) * 568073808418019864968860981295333726672192773 = (82445474744520879947804820251229376687670495 : Int) * 568073808418019864968860981295333726672192773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH4)) = q11EdgeS001G007082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F02LogY ^ 2) 3 2 q11EdgeS001G007082F02LogH4 q11EdgeS001G007082F02LogH3 q11EdgeS001G007082F02LogH4_exact hBridge32
theorem q11EdgeS001G007082F02LogH2_exact : hsum (q11EdgeS001G007082F02LogY ^ 2) 2 4 = q11EdgeS001G007082F02LogH2 := by
  have hBridge1 : q11EdgeS001G007082F02LogY = N3.frac (-4270036627) (30089701741) := rfl
  have hInt2 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4270036627 : Int) * (-4270036627 : Int) * (905390150862338431081 : Int) = (18233212795921537129 : Int) * 30089701741 * 30089701741 := rfl
  have hBridge6 : (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) = N3.frac (18233212795921537129) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F02LogY ^ 2) = (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) := pow_two q11EdgeS001G007082F02LogY
  have hBridge8 : (q11EdgeS001G007082F02LogY ^ 2) = N3.frac (18233212795921537129) (905390150862338431081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F02LogH2 = N3.frac (521844660529922265089061017954843670168652725373645543672108321888) (2571642155522670724682703050750342243108058942700947745294033888065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F02LogH3 = N3.frac (82445474744520879947804820251229376687670495) (568073808418019864968860981295333726672192773) := rfl
  have hInt19 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (568073808418019864968860981295333726672192773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514328431104534144936540610150068448621611788540189549058806777613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18233212795921537129 : Int) * (82445474744520879947804820251229376687670495 : Int) * (514328431104534144936540610150068448621611788540189549058806777613 : Int) = (1503245885077624030504081560955044309408187366691198922660308855 : Int) * 905390150862338431081 * 568073808418019864968860981295333726672192773 := rfl
  have hBridge23 : ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH3) = N3.frac (1503245885077624030504081560955044309408187366691198922660308855) (514328431104534144936540610150068448621611788540189549058806777613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (514328431104534144936540610150068448621611788540189549058806777613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2571642155522670724682703050750342243108058942700947745294033888065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 514328431104534144936540610150068448621611788540189549058806777613 + (1503245885077624030504081560955044309408187366691198922660308855 : Int) * 5) * (2571642155522670724682703050750342243108058942700947745294033888065 : Int) = (521844660529922265089061017954843670168652725373645543672108321888 : Int) * 5 * 514328431104534144936540610150068448621611788540189549058806777613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH3)) = N3.frac (521844660529922265089061017954843670168652725373645543672108321888) (2571642155522670724682703050750342243108058942700947745294033888065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2571642155522670724682703050750342243108058942700947745294033888065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2571642155522670724682703050750342243108058942700947745294033888065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (521844660529922265089061017954843670168652725373645543672108321888 : Int) * 2571642155522670724682703050750342243108058942700947745294033888065 = (521844660529922265089061017954843670168652725373645543672108321888 : Int) * 2571642155522670724682703050750342243108058942700947745294033888065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH3)) = q11EdgeS001G007082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F02LogY ^ 2) 2 3 q11EdgeS001G007082F02LogH3 q11EdgeS001G007082F02LogH2 q11EdgeS001G007082F02LogH3_exact hBridge32
theorem q11EdgeS001G007082F02LogH1_exact : hsum (q11EdgeS001G007082F02LogY ^ 2) 1 5 = q11EdgeS001G007082F02LogH1 := by
  have hBridge1 : q11EdgeS001G007082F02LogY = N3.frac (-4270036627) (30089701741) := rfl
  have hInt2 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4270036627 : Int) * (-4270036627 : Int) * (905390150862338431081 : Int) = (18233212795921537129 : Int) * 30089701741 * 30089701741 := rfl
  have hBridge6 : (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) = N3.frac (18233212795921537129) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F02LogY ^ 2) = (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) := pow_two q11EdgeS001G007082F02LogY
  have hBridge8 : (q11EdgeS001G007082F02LogY ^ 2) = N3.frac (18233212795921537129) (905390150862338431081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F02LogH1 = N3.frac (785628064459397521859846669941260472679337230129796857610993901928811880248495832362307) (2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F02LogH2 = N3.frac (521844660529922265089061017954843670168652725373645543672108321888) (2571642155522670724682703050750342243108058942700947745294033888065) := rfl
  have hInt19 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2571642155522670724682703050750342243108058942700947745294033888065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18233212795921537129 : Int) * (521844660529922265089061017954843670168652725373645543672108321888 : Int) * (2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265 : Int) = (9514904741857509354425973349873330558935762767645418261015871505853498977289675379552 : Int) * 905390150862338431081 * 2571642155522670724682703050750342243108058942700947745294033888065 := rfl
  have hBridge23 : ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH2) = N3.frac (9514904741857509354425973349873330558935762767645418261015871505853498977289675379552) (2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265 + (9514904741857509354425973349873330558935762767645418261015871505853498977289675379552 : Int) * 3) * (2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265 : Int) = (785628064459397521859846669941260472679337230129796857610993901928811880248495832362307 : Int) * 3 * 2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH2)) = N3.frac (785628064459397521859846669941260472679337230129796857610993901928811880248495832362307) (2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (785628064459397521859846669941260472679337230129796857610993901928811880248495832362307 : Int) * 2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265 = (785628064459397521859846669941260472679337230129796857610993901928811880248495832362307 : Int) * 2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH2)) = q11EdgeS001G007082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F02LogY ^ 2) 1 4 q11EdgeS001G007082F02LogH2 q11EdgeS001G007082F02LogH1 q11EdgeS001G007082F02LogH2_exact hBridge32
theorem q11EdgeS001G007082F02LogH0_exact : hsum (q11EdgeS001G007082F02LogY ^ 2) 0 6 = q11EdgeS001G007082F02LogH0 := by
  have hBridge1 : q11EdgeS001G007082F02LogY = N3.frac (-4270036627) (30089701741) := rfl
  have hInt2 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4270036627 : Int) * (-4270036627 : Int) * (905390150862338431081 : Int) = (18233212795921537129 : Int) * 30089701741 * 30089701741 := rfl
  have hBridge6 : (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) = N3.frac (18233212795921537129) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F02LogY ^ 2) = (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) := pow_two q11EdgeS001G007082F02LogY
  have hBridge8 : (q11EdgeS001G007082F02LogY ^ 2) = N3.frac (18233212795921537129) (905390150862338431081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082F02LogH0 = N3.frac (2122380155966465299220827220030713860646316065097621877831781426372229945542255718351172167632840709099621068) (2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082F02LogH1 = N3.frac (785628064459397521859846669941260472679337230129796857610993901928811880248495832362307) (2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265) := rfl
  have hInt19 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18233212795921537129 : Int) * (785628064459397521859846669941260472679337230129796857610993901928811880248495832362307 : Int) * (2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465 : Int) = (14324523677736157084549988628475570189482519291156570943620192438831445073314866852637881724041690680596603 : Int) * 905390150862338431081 * 2328339479152620037516262089774161426361204402086454318049934091268875143813618470948265 := rfl
  have hBridge23 : ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH1) = N3.frac (14324523677736157084549988628475570189482519291156570943620192438831445073314866852637881724041690680596603) (2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465 + (14324523677736157084549988628475570189482519291156570943620192438831445073314866852637881724041690680596603 : Int) * 1) * (2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465 : Int) = (2122380155966465299220827220030713860646316065097621877831781426372229945542255718351172167632840709099621068 : Int) * 1 * 2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH1)) = N3.frac (2122380155966465299220827220030713860646316065097621877831781426372229945542255718351172167632840709099621068) (2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2122380155966465299220827220030713860646316065097621877831781426372229945542255718351172167632840709099621068 : Int) * 2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465 = (2122380155966465299220827220030713860646316065097621877831781426372229945542255718351172167632840709099621068 : Int) * 2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082F02LogY ^ 2) * q11EdgeS001G007082F02LogH1)) = q11EdgeS001G007082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082F02LogY ^ 2) 0 5 q11EdgeS001G007082F02LogH1 q11EdgeS001G007082F02LogH0 q11EdgeS001G007082F02LogH1_exact hBridge32
theorem q11EdgeS001G007082F02LogP0_exact : (q11EdgeS001G007082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G007082F02LogP0 := by
  have hBridge1 : q11EdgeS001G007082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G007082F02LogP1_exact : (q11EdgeS001G007082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G007082F02LogP1 := by
  have hBridge1 : q11EdgeS001G007082F02LogP1 = N3.frac (18233212795921537129) (905390150862338431081) := rfl
  have hBridge2 : q11EdgeS001G007082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082F02LogY = N3.frac (-4270036627) (30089701741) := rfl
  have hInt4 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4270036627 : Int) * (-4270036627 : Int) * (905390150862338431081 : Int) = (18233212795921537129 : Int) * 30089701741 * 30089701741 := rfl
  have hBridge8 : (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) = N3.frac (18233212795921537129) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F02LogY ^ 2) = (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) := pow_two q11EdgeS001G007082F02LogY
  have hBridge10 : (q11EdgeS001G007082F02LogY ^ 2) = N3.frac (18233212795921537129) (905390150862338431081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18233212795921537129 : Int) * (905390150862338431081 : Int) = (18233212795921537129 : Int) * 1 * 905390150862338431081 := rfl
  have hBridge15 : (q11EdgeS001G007082F02LogP0 * (q11EdgeS001G007082F02LogY ^ 2)) = N3.frac (18233212795921537129) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18233212795921537129 : Int) * 905390150862338431081 = (18233212795921537129 : Int) * 905390150862338431081 := rfl
  have hBridge19 : (q11EdgeS001G007082F02LogP0 * (q11EdgeS001G007082F02LogY ^ 2)) = q11EdgeS001G007082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F02LogY ^ 2) 0 q11EdgeS001G007082F02LogP0 q11EdgeS001G007082F02LogP1 q11EdgeS001G007082F02LogP0_exact hBridge19
theorem q11EdgeS001G007082F02LogP2_exact : (q11EdgeS001G007082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G007082F02LogP2 := by
  have hBridge1 : q11EdgeS001G007082F02LogP2 = N3.frac (332450048861356877168949961790125562641) (819731325278527943678010074019240586828561) := rfl
  have hBridge2 : q11EdgeS001G007082F02LogP1 = N3.frac (18233212795921537129) (905390150862338431081) := rfl
  have hBridge3 : q11EdgeS001G007082F02LogY = N3.frac (-4270036627) (30089701741) := rfl
  have hInt4 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4270036627 : Int) * (-4270036627 : Int) * (905390150862338431081 : Int) = (18233212795921537129 : Int) * 30089701741 * 30089701741 := rfl
  have hBridge8 : (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) = N3.frac (18233212795921537129) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F02LogY ^ 2) = (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) := pow_two q11EdgeS001G007082F02LogY
  have hBridge10 : (q11EdgeS001G007082F02LogY ^ 2) = N3.frac (18233212795921537129) (905390150862338431081) := hBridge9.trans hBridge8
  have hInt11 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (819731325278527943678010074019240586828561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18233212795921537129 : Int) * (18233212795921537129 : Int) * (819731325278527943678010074019240586828561 : Int) = (332450048861356877168949961790125562641 : Int) * 905390150862338431081 * 905390150862338431081 := rfl
  have hBridge15 : (q11EdgeS001G007082F02LogP1 * (q11EdgeS001G007082F02LogY ^ 2)) = N3.frac (332450048861356877168949961790125562641) (819731325278527943678010074019240586828561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (819731325278527943678010074019240586828561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (819731325278527943678010074019240586828561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (332450048861356877168949961790125562641 : Int) * 819731325278527943678010074019240586828561 = (332450048861356877168949961790125562641 : Int) * 819731325278527943678010074019240586828561 := rfl
  have hBridge19 : (q11EdgeS001G007082F02LogP1 * (q11EdgeS001G007082F02LogY ^ 2)) = q11EdgeS001G007082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F02LogY ^ 2) 1 q11EdgeS001G007082F02LogP1 q11EdgeS001G007082F02LogP2 q11EdgeS001G007082F02LogP1_exact hBridge19
theorem q11EdgeS001G007082F02LogP3_exact : (q11EdgeS001G007082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G007082F02LogP3 := by
  have hBridge1 : q11EdgeS001G007082F02LogP3 = N3.frac (6061632484903632457421746355657158309135187203140696797689) (742176668260511031654459754906303677664663475526969046260904441) := rfl
  have hBridge2 : q11EdgeS001G007082F02LogP2 = N3.frac (332450048861356877168949961790125562641) (819731325278527943678010074019240586828561) := rfl
  have hBridge3 : q11EdgeS001G007082F02LogY = N3.frac (-4270036627) (30089701741) := rfl
  have hInt4 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4270036627 : Int) * (-4270036627 : Int) * (905390150862338431081 : Int) = (18233212795921537129 : Int) * 30089701741 * 30089701741 := rfl
  have hBridge8 : (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) = N3.frac (18233212795921537129) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F02LogY ^ 2) = (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) := pow_two q11EdgeS001G007082F02LogY
  have hBridge10 : (q11EdgeS001G007082F02LogY ^ 2) = N3.frac (18233212795921537129) (905390150862338431081) := hBridge9.trans hBridge8
  have hInt11 : (819731325278527943678010074019240586828561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (742176668260511031654459754906303677664663475526969046260904441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (332450048861356877168949961790125562641 : Int) * (18233212795921537129 : Int) * (742176668260511031654459754906303677664663475526969046260904441 : Int) = (6061632484903632457421746355657158309135187203140696797689 : Int) * 819731325278527943678010074019240586828561 * 905390150862338431081 := rfl
  have hBridge15 : (q11EdgeS001G007082F02LogP2 * (q11EdgeS001G007082F02LogY ^ 2)) = N3.frac (6061632484903632457421746355657158309135187203140696797689) (742176668260511031654459754906303677664663475526969046260904441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (742176668260511031654459754906303677664663475526969046260904441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (742176668260511031654459754906303677664663475526969046260904441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6061632484903632457421746355657158309135187203140696797689 : Int) * 742176668260511031654459754906303677664663475526969046260904441 = (6061632484903632457421746355657158309135187203140696797689 : Int) * 742176668260511031654459754906303677664663475526969046260904441 := rfl
  have hBridge19 : (q11EdgeS001G007082F02LogP2 * (q11EdgeS001G007082F02LogY ^ 2)) = q11EdgeS001G007082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F02LogY ^ 2) 2 q11EdgeS001G007082F02LogP2 q11EdgeS001G007082F02LogP3 q11EdgeS001G007082F02LogP2_exact hBridge19
theorem q11EdgeS001G007082F02LogP4_exact : (q11EdgeS001G007082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G007082F02LogP4 := by
  have hBridge1 : q11EdgeS001G007082F02LogP4 = N3.frac (110523034987918575061830707659696370394222771273524151924898418740756814894881) (671959445642891785718978958087781075428919019361170077359288338028535395040005330721) := rfl
  have hBridge2 : q11EdgeS001G007082F02LogP3 = N3.frac (6061632484903632457421746355657158309135187203140696797689) (742176668260511031654459754906303677664663475526969046260904441) := rfl
  have hBridge3 : q11EdgeS001G007082F02LogY = N3.frac (-4270036627) (30089701741) := rfl
  have hInt4 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4270036627 : Int) * (-4270036627 : Int) * (905390150862338431081 : Int) = (18233212795921537129 : Int) * 30089701741 * 30089701741 := rfl
  have hBridge8 : (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) = N3.frac (18233212795921537129) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F02LogY ^ 2) = (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) := pow_two q11EdgeS001G007082F02LogY
  have hBridge10 : (q11EdgeS001G007082F02LogY ^ 2) = N3.frac (18233212795921537129) (905390150862338431081) := hBridge9.trans hBridge8
  have hInt11 : (742176668260511031654459754906303677664663475526969046260904441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (671959445642891785718978958087781075428919019361170077359288338028535395040005330721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6061632484903632457421746355657158309135187203140696797689 : Int) * (18233212795921537129 : Int) * (671959445642891785718978958087781075428919019361170077359288338028535395040005330721 : Int) = (110523034987918575061830707659696370394222771273524151924898418740756814894881 : Int) * 742176668260511031654459754906303677664663475526969046260904441 * 905390150862338431081 := rfl
  have hBridge15 : (q11EdgeS001G007082F02LogP3 * (q11EdgeS001G007082F02LogY ^ 2)) = N3.frac (110523034987918575061830707659696370394222771273524151924898418740756814894881) (671959445642891785718978958087781075428919019361170077359288338028535395040005330721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (671959445642891785718978958087781075428919019361170077359288338028535395040005330721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (671959445642891785718978958087781075428919019361170077359288338028535395040005330721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110523034987918575061830707659696370394222771273524151924898418740756814894881 : Int) * 671959445642891785718978958087781075428919019361170077359288338028535395040005330721 = (110523034987918575061830707659696370394222771273524151924898418740756814894881 : Int) * 671959445642891785718978958087781075428919019361170077359288338028535395040005330721 := rfl
  have hBridge19 : (q11EdgeS001G007082F02LogP3 * (q11EdgeS001G007082F02LogY ^ 2)) = q11EdgeS001G007082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F02LogY ^ 2) 3 q11EdgeS001G007082F02LogP3 q11EdgeS001G007082F02LogP4 q11EdgeS001G007082F02LogP3_exact hBridge19
theorem q11EdgeS001G007082F02LogP5_exact : (q11EdgeS001G007082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G007082F02LogP5 := by
  have hBridge1 : q11EdgeS001G007082F02LogP5 = N3.frac (2015190015785800713586672608372930834307756729449591662444408848336265657747787659687808073536649) (608385463863991094411624020606706577332419493739239626807550139663318470553806883549360544273823670539401) := rfl
  have hBridge2 : q11EdgeS001G007082F02LogP4 = N3.frac (110523034987918575061830707659696370394222771273524151924898418740756814894881) (671959445642891785718978958087781075428919019361170077359288338028535395040005330721) := rfl
  have hBridge3 : q11EdgeS001G007082F02LogY = N3.frac (-4270036627) (30089701741) := rfl
  have hInt4 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4270036627 : Int) * (-4270036627 : Int) * (905390150862338431081 : Int) = (18233212795921537129 : Int) * 30089701741 * 30089701741 := rfl
  have hBridge8 : (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) = N3.frac (18233212795921537129) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F02LogY ^ 2) = (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) := pow_two q11EdgeS001G007082F02LogY
  have hBridge10 : (q11EdgeS001G007082F02LogY ^ 2) = N3.frac (18233212795921537129) (905390150862338431081) := hBridge9.trans hBridge8
  have hInt11 : (671959445642891785718978958087781075428919019361170077359288338028535395040005330721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608385463863991094411624020606706577332419493739239626807550139663318470553806883549360544273823670539401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110523034987918575061830707659696370394222771273524151924898418740756814894881 : Int) * (18233212795921537129 : Int) * (608385463863991094411624020606706577332419493739239626807550139663318470553806883549360544273823670539401 : Int) = (2015190015785800713586672608372930834307756729449591662444408848336265657747787659687808073536649 : Int) * 671959445642891785718978958087781075428919019361170077359288338028535395040005330721 * 905390150862338431081 := rfl
  have hBridge15 : (q11EdgeS001G007082F02LogP4 * (q11EdgeS001G007082F02LogY ^ 2)) = N3.frac (2015190015785800713586672608372930834307756729449591662444408848336265657747787659687808073536649) (608385463863991094411624020606706577332419493739239626807550139663318470553806883549360544273823670539401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608385463863991094411624020606706577332419493739239626807550139663318470553806883549360544273823670539401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608385463863991094411624020606706577332419493739239626807550139663318470553806883549360544273823670539401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2015190015785800713586672608372930834307756729449591662444408848336265657747787659687808073536649 : Int) * 608385463863991094411624020606706577332419493739239626807550139663318470553806883549360544273823670539401 = (2015190015785800713586672608372930834307756729449591662444408848336265657747787659687808073536649 : Int) * 608385463863991094411624020606706577332419493739239626807550139663318470553806883549360544273823670539401 := rfl
  have hBridge19 : (q11EdgeS001G007082F02LogP4 * (q11EdgeS001G007082F02LogY ^ 2)) = q11EdgeS001G007082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F02LogY ^ 2) 4 q11EdgeS001G007082F02LogP4 q11EdgeS001G007082F02LogP5 q11EdgeS001G007082F02LogP4_exact hBridge19
theorem q11EdgeS001G007082F02LogP6_exact : (q11EdgeS001G007082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G007082F02LogP6 := by
  have hBridge1 : q11EdgeS001G007082F02LogP6 = N3.frac (36743388382038985971825360813026160187933147009511192846094122840527371105564051520385040717923061136613939395740721) (550826206910272642968964934086585163796226448942856251030068043989419595714990276831206400735972494513112194809937699333522481) := rfl
  have hBridge2 : q11EdgeS001G007082F02LogP5 = N3.frac (2015190015785800713586672608372930834307756729449591662444408848336265657747787659687808073536649) (608385463863991094411624020606706577332419493739239626807550139663318470553806883549360544273823670539401) := rfl
  have hBridge3 : q11EdgeS001G007082F02LogY = N3.frac (-4270036627) (30089701741) := rfl
  have hInt4 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4270036627 : Int) * (-4270036627 : Int) * (905390150862338431081 : Int) = (18233212795921537129 : Int) * 30089701741 * 30089701741 := rfl
  have hBridge8 : (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) = N3.frac (18233212795921537129) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F02LogY ^ 2) = (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) := pow_two q11EdgeS001G007082F02LogY
  have hBridge10 : (q11EdgeS001G007082F02LogY ^ 2) = N3.frac (18233212795921537129) (905390150862338431081) := hBridge9.trans hBridge8
  have hInt11 : (608385463863991094411624020606706577332419493739239626807550139663318470553806883549360544273823670539401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (550826206910272642968964934086585163796226448942856251030068043989419595714990276831206400735972494513112194809937699333522481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2015190015785800713586672608372930834307756729449591662444408848336265657747787659687808073536649 : Int) * (18233212795921537129 : Int) * (550826206910272642968964934086585163796226448942856251030068043989419595714990276831206400735972494513112194809937699333522481 : Int) = (36743388382038985971825360813026160187933147009511192846094122840527371105564051520385040717923061136613939395740721 : Int) * 608385463863991094411624020606706577332419493739239626807550139663318470553806883549360544273823670539401 * 905390150862338431081 := rfl
  have hBridge15 : (q11EdgeS001G007082F02LogP5 * (q11EdgeS001G007082F02LogY ^ 2)) = N3.frac (36743388382038985971825360813026160187933147009511192846094122840527371105564051520385040717923061136613939395740721) (550826206910272642968964934086585163796226448942856251030068043989419595714990276831206400735972494513112194809937699333522481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (550826206910272642968964934086585163796226448942856251030068043989419595714990276831206400735972494513112194809937699333522481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (550826206910272642968964934086585163796226448942856251030068043989419595714990276831206400735972494513112194809937699333522481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36743388382038985971825360813026160187933147009511192846094122840527371105564051520385040717923061136613939395740721 : Int) * 550826206910272642968964934086585163796226448942856251030068043989419595714990276831206400735972494513112194809937699333522481 = (36743388382038985971825360813026160187933147009511192846094122840527371105564051520385040717923061136613939395740721 : Int) * 550826206910272642968964934086585163796226448942856251030068043989419595714990276831206400735972494513112194809937699333522481 := rfl
  have hBridge19 : (q11EdgeS001G007082F02LogP5 * (q11EdgeS001G007082F02LogY ^ 2)) = q11EdgeS001G007082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F02LogY ^ 2) 5 q11EdgeS001G007082F02LogP5 q11EdgeS001G007082F02LogP6 q11EdgeS001G007082F02LogP5_exact hBridge19
def q11EdgeS001G007082F02LogPositive : QI := ⟨((1748216250871 : Rat) / 549755813888), ((3496432501787 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G007082F02LogPositive_exact : logPos q11EdgeS001G007082F02LogArgument q11EdgeS001G007082F02LogK = q11EdgeS001G007082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G007082F02LogArgument q11EdgeS001G007082F02LogK q11EdgeS001G007082F02LogDown q11EdgeS001G007082F02LogUp q11EdgeS001G007082F02LogY q11EdgeS001G007082F02LogH0 q11EdgeS001G007082F02LogP6 q11EdgeS001G007082F02LogPositive
    q11EdgeS001G007082F02LogDown_exact q11EdgeS001G007082F02LogUp_exact q11EdgeS001G007082F02LogY_exact q11EdgeS001G007082F02LogH0_exact q11EdgeS001G007082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F02LogDown = N3.frac (12909832557) (17179869184) := rfl
  have hBridge5 : q11EdgeS001G007082F02LogUp = N3.frac (826229283649) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G007082F02LogY = N3.frac (-4270036627) (30089701741) := rfl
  have hBridge7 : q11EdgeS001G007082F02LogH0 = N3.frac (2122380155966465299220827220030713860646316065097621877831781426372229945542255718351172167632840709099621068) (2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465) := rfl
  have hBridge8 : q11EdgeS001G007082F02LogP6 = N3.frac (36743388382038985971825360813026160187933147009511192846094122840527371105564051520385040717923061136613939395740721) (550826206910272642968964934086585163796226448942856251030068043989419595714990276831206400735972494513112194809937699333522481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (12909832557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12909832556 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G007082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (30089701741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30089701740 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4270036627 : Int) * 1 < (0 : Int) * 30089701741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4270036626 rfl
  have hBridge16 : q11EdgeS001G007082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G007082F02LogY) = N3.frac (4270036627) (30089701741) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4270036627) (30089701741))
  have hInt18 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63430765229003029082815377468982589359655848028600002393728804372974489137607078855761469561658181591742011512032093565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4270036627 : Int) * (2122380155966465299220827220030713860646316065097621877831781426372229945542255718351172167632840709099621068 : Int) * (63430765229003029082815377468982589359655848028600002393728804372974489137607078855761469561658181591742011512032093565 : Int) = (-9062641002394779411397446790769736249916343490585361748938226035267725603131647293559701204175213715912034152180857636 : Int) * 30089701741 * 2108055632288729142136277231402238290456833545806465306888161233933398500468940851498534285908799018419024465 := rfl
  have hBridge22 : (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogH0) = N3.frac (-9062641002394779411397446790769736249916343490585361748938226035267725603131647293559701204175213715912034152180857636) (63430765229003029082815377468982589359655848028600002393728804372974489137607078855761469561658181591742011512032093565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (63430765229003029082815377468982589359655848028600002393728804372974489137607078855761469561658181591742011512032093565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63430765229003029082815377468982589359655848028600002393728804372974489137607078855761469561658181591742011512032093565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9062641002394779411397446790769736249916343490585361748938226035267725603131647293559701204175213715912034152180857636 : Int) * (63430765229003029082815377468982589359655848028600002393728804372974489137607078855761469561658181591742011512032093565 : Int) = (-18125282004789558822794893581539472499832686981170723497876452070535451206263294587119402408350427431824068304361715272 : Int) * 1 * 63430765229003029082815377468982589359655848028600002393728804372974489137607078855761469561658181591742011512032093565 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogH0)) = N3.frac (-18125282004789558822794893581539472499832686981170723497876452070535451206263294587119402408350427431824068304361715272) (63430765229003029082815377468982589359655848028600002393728804372974489137607078855761469561658181591742011512032093565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (550826206910272642968964934086585163796226448942856251030068043989419595714990276831206400735972494513112194809937699333522481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16574196277056456975927935586153071847824085149986109346132171466576903394764859072566023199355535249479304955500913555737425936208339421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4270036627 : Int) * (36743388382038985971825360813026160187933147009511192846094122840527371105564051520385040717923061136613939395740721 : Int) * (16574196277056456975927935586153071847824085149986109346132171466576903394764859072566023199355535249479304955500913555737425936208339421 : Int) = (156895614191392739041633480719112202711643741157988310819282278418489154616779983486559161008417846421301771978571126465388067 : Int) * 30089701741 * 550826206910272642968964934086585163796226448942856251030068043989419595714990276831206400735972494513112194809937699333522481 := rfl
  have hBridge32 : ((-q11EdgeS001G007082F02LogY) * q11EdgeS001G007082F02LogP6) = N3.frac (156895614191392739041633480719112202711643741157988310819282278418489154616779983486559161008417846421301771978571126465388067) (16574196277056456975927935586153071847824085149986109346132171466576903394764859072566023199355535249479304955500913555737425936208339421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (30089701741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4270036627 : Int) * (-4270036627 : Int) * (905390150862338431081 : Int) = (18233212795921537129 : Int) * 30089701741 * 30089701741 := rfl
  have hBridge37 : (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) = N3.frac (18233212795921537129) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G007082F02LogY ^ 2) = (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogY) := pow_two q11EdgeS001G007082F02LogY
  have hBridge39 : (q11EdgeS001G007082F02LogY ^ 2) = N3.frac (18233212795921537129) (905390150862338431081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 905390150862338431081 - (18233212795921537129 : Int) * 1) * (905390150862338431081 : Int) = (887156938066416893952 : Int) * 1 * 905390150862338431081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G007082F02LogY ^ 2)) = N3.frac (887156938066416893952) (905390150862338431081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16574196277056456975927935586153071847824085149986109346132171466576903394764859072566023199355535249479304955500913555737425936208339421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (905390150862338431081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (16240416582906802447718424782677317374480787785766447502495027737933705594609338304373943516914425861951554514004914869377403376717791232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (887156938066416893952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (156895614191392739041633480719112202711643741157988310819282278418489154616779983486559161008417846421301771978571126465388067 : Int) * 905390150862338431081 * (16240416582906802447718424782677317374480787785766447502495027737933705594609338304373943516914425861951554514004914869377403376717791232 : Int) = (156895614191392739041633480719112202711643741157988310819282278418489154616779983486559161008417846421301771978571126465388067 : Int) * 16574196277056456975927935586153071847824085149986109346132171466576903394764859072566023199355535249479304955500913555737425936208339421 * (887156938066416893952 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G007082F02LogY) * q11EdgeS001G007082F02LogP6) / ((1 : Rat) - (q11EdgeS001G007082F02LogY ^ 2))) = N3.frac (156895614191392739041633480719112202711643741157988310819282278418489154616779983486559161008417846421301771978571126465388067) (16240416582906802447718424782677317374480787785766447502495027737933705594609338304373943516914425861951554514004914869377403376717791232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16240416582906802447718424782677317374480787785766447502495027737933705594609338304373943516914425861951554514004914869377403376717791232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8120208291453401223859212391338658687240393892883223751247513868966852797304669152186971758457212930975777257002457434688701688358895616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (156895614191392739041633480719112202711643741157988310819282278418489154616779983486559161008417846421301771978571126465388067 : Int) * (8120208291453401223859212391338658687240393892883223751247513868966852797304669152186971758457212930975777257002457434688701688358895616 : Int) = (156895614191392739041633480719112202711643741157988310819282278418489154616779983486559161008417846421301771978571126465388067 : Int) * 1 * 16240416582906802447718424782677317374480787785766447502495027737933705594609338304373943516914425861951554514004914869377403376717791232 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G007082F02LogY) * q11EdgeS001G007082F02LogP6) / ((1 : Rat) - (q11EdgeS001G007082F02LogY ^ 2)))) = N3.frac (156895614191392739041633480719112202711643741157988310819282278418489154616779983486559161008417846421301771978571126465388067) (8120208291453401223859212391338658687240393892883223751247513868966852797304669152186971758457212930975777257002457434688701688358895616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G007082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G007082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G007082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G007082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826229283649 : Int) * 17179869184 - (12909832557 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS001G007082F02LogUp - q11EdgeS001G007082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826229283648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12909832557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (826229283648 : Int) = (1 : Int) * 1099511627776 * (12909832557 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G007082F02LogUp - q11EdgeS001G007082F02LogDown) / q11EdgeS001G007082F02LogDown) = N3.frac (1) (826229283648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (63430765229003029082815377468982589359655848028600002393728804372974489137607078855761469561658181591742011512032093565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8120208291453401223859212391338658687240393892883223751247513868966852797304669152186971758457212930975777257002457434688701688358895616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18125282004789558822794893581539472499832686981170723497876452070535451206263294587119402408350427431824068304361715272 : Int) * 8120208291453401223859212391338658687240393892883223751247513868966852797304669152186971758457212930975777257002457434688701688358895616 - (156895614191392739041633480719112202711643741157988310819282278418489154616779983486559161008417846421301771978571126465388067 : Int) * 63430765229003029082815377468982589359655848028600002393728804372974489137607078855761469561658181591742011512032093565) * (9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480 : Int) = (-2679994947674452979785026026300561029620408711540496958136201446423865319400640762636328046887781798685600600882223916573141924112397023209 : Int) * 63430765229003029082815377468982589359655848028600002393728804372974489137607078855761469561658181591742011512032093565 * 8120208291453401223859212391338658687240393892883223751247513868966852797304669152186971758457212930975777257002457434688701688358895616 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082F02LogY) * q11EdgeS001G007082F02LogP6) / ((1 : Rat) - (q11EdgeS001G007082F02LogY ^ 2))))) = N3.frac (-2679994947674452979785026026300561029620408711540496958136201446423865319400640762636328046887781798685600600882223916573141924112397023209) (9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G007082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (178887187511991089125774198760912910151723002362825840619866915104994105928171021857756660099374407487431006085163847676571854592409600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2679994947674452979785026026300561029620408711540496958136201446423865319400640762636328046887781798685600600882223916573141924112397023209 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480) * (178887187511991089125774198760912910151723002362825840619866915104994105928171021857756660099374407487431006085163847676571854592409600000000000000000000 : Int) = (568858901317261652200721139016582630790092004828070310514315719253516431639496652316158358091905977481263915249642402792707355001362175634542819643552891 : Int) * 9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082F02LogY) * q11EdgeS001G007082F02LogP6) / ((1 : Rat) - (q11EdgeS001G007082F02LogY ^ 2))))) + ((q11EdgeS001G007082F02LogK : Rat) * L2.lo)) = N3.frac (568858901317261652200721139016582630790092004828070310514315719253516431639496652316158358091905977481263915249642402792707355001362175634542819643552891) (178887187511991089125774198760912910151723002362825840619866915104994105928171021857756660099374407487431006085163847676571854592409600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (63430765229003029082815377468982589359655848028600002393728804372974489137607078855761469561658181591742011512032093565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8120208291453401223859212391338658687240393892883223751247513868966852797304669152186971758457212930975777257002457434688701688358895616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18125282004789558822794893581539472499832686981170723497876452070535451206263294587119402408350427431824068304361715272 : Int) * 8120208291453401223859212391338658687240393892883223751247513868966852797304669152186971758457212930975777257002457434688701688358895616 + (156895614191392739041633480719112202711643741157988310819282278418489154616779983486559161008417846421301771978571126465388067 : Int) * 63430765229003029082815377468982589359655848028600002393728804372974489137607078855761469561658181591742011512032093565) * (9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480 : Int) = (-2679994947312024111002908799114387689159259523276599916061248448431323256253930815471566285033830136756155375649016823302642621977350588439 : Int) * 63430765229003029082815377468982589359655848028600002393728804372974489137607078855761469561658181591742011512032093565 * 8120208291453401223859212391338658687240393892883223751247513868966852797304669152186971758457212930975777257002457434688701688358895616 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082F02LogY) * q11EdgeS001G007082F02LogP6) / ((1 : Rat) - (q11EdgeS001G007082F02LogY ^ 2))))) = N3.frac (-2679994947312024111002908799114387689159259523276599916061248448431323256253930815471566285033830136756155375649016823302642621977350588439) (9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826229283648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2679994947312024111002908799114387689159259523276599916061248448431323256253930815471566285033830136756155375649016823302642621977350588439 : Int) * 826229283648 + (1 : Int) * 9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480) * (9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480 : Int) = (-2679994947300672733410457884089569817416127211789386605682165819975215467492468014759552549726180611216812819587876774839582898962180294679 : Int) * 9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480 * 826229283648 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082F02LogY) * q11EdgeS001G007082F02LogP6) / ((1 : Rat) - (q11EdgeS001G007082F02LogY ^ 2))))) + ((q11EdgeS001G007082F02LogUp - q11EdgeS001G007082F02LogDown) / q11EdgeS001G007082F02LogDown)) = N3.frac (-2679994947300672733410457884089569817416127211789386605682165819975215467492468014759552549726180611216812819587876774839582898962180294679) (9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G007082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (178887187511991089125774198760912910151723002362825840619866915104994105928171021857756660099374407487431006085163847676571854592409600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2679994947300672733410457884089569817416127211789386605682165819975215467492468014759552549726180611216812819587876774839582898962180294679 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480) * (178887187511991089125774198760912910151723002362825840619866915104994105928171021857756660099374407487431006085163847676571854592409600000000000000000000 : Int) = (568858901324390944620564094512305107830803759651966548962894532828880553440331825741261718688868632583472387371824057654347219709488356668923298545421189 : Int) * 9378840576628678413557390311996150783762654946280123432690878518656714980886892870775952381018080935277022731837838337065450450054524436480 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082F02LogY) * q11EdgeS001G007082F02LogP6) / ((1 : Rat) - (q11EdgeS001G007082F02LogY ^ 2))))) + ((q11EdgeS001G007082F02LogUp - q11EdgeS001G007082F02LogDown) / q11EdgeS001G007082F02LogDown)) + ((q11EdgeS001G007082F02LogK : Rat) * L2.hi)) = N3.frac (568858901324390944620564094512305107830803759651966548962894532828880553440331825741261718688868632583472387371824057654347219709488356668923298545421189) (178887187511991089125774198760912910151723002362825840619866915104994105928171021857756660099374407487431006085163847676571854592409600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (178887187511991089125774198760912910151723002362825840619866915104994105928171021857756660099374407487431006085163847676571854592409600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496432501742 : Int) * 178887187511991089125774198760912910151723002362825840619866915104994105928171021857756660099374407487431006085163847676571854592409600000000000000000000 ≤ (568858901317261652200721139016582630790092004828070310514315719253516431639496652316158358091905977481263915249642402792707355001362175634542819643552891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68045442476098774961269271247951258052307031407602219567604975306433692897313353501032810361558971015770254750768564791870977275458119855627287360700416 rfl
  have hInt115 : (568858901317261652200721139016582630790092004828070310514315719253516431639496652316158358091905977481263915249642402792707355001362175634542819643552891 : Int) * 1099511627776 < ((3496432501742 : Int)+1) * 178887187511991089125774198760912910151723002362825840619866915104994105928171021857756660099374407487431006085163847676571854592409600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110841745035892314164504927512961652099415970955223621052261939798560413030857668356723849737815436471660751334395282884700877316951480144372712639299583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082F02LogY) * q11EdgeS001G007082F02LogP6) / ((1 : Rat) - (q11EdgeS001G007082F02LogY ^ 2))))) + ((q11EdgeS001G007082F02LogK : Rat) * L2.lo))) = N3.frac (3496432501742) 1099511627776 := root129_rdn_cert (3496432501742 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (178887187511991089125774198760912910151723002362825840619866915104994105928171021857756660099374407487431006085163847676571854592409600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496432501787 : Int)-1) * 178887187511991089125774198760912910151723002362825840619866915104994105928171021857756660099374407487431006085163847676571854592409600000000000000000000 < (568858901324390944620564094512305107830803759651966548962894532828880553440331825741261718688868632583472387371824057654347219709488356668923298545421189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35749105381116852815750261951552179416068286563593420368912723831703040968441622774047758901193877126674480290630972946941819123575496967264588911345663 rfl
  have hInt119 : (568858901324390944620564094512305107830803759651966548962894532828880553440331825741261718688868632583472387371824057654347219709488356668923298545421189 : Int) * 1099511627776 ≤ (3496432501787 : Int) * 178887187511991089125774198760912910151723002362825840619866915104994105928171021857756660099374407487431006085163847676571854592409600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143138082130874236310023936809360730735654715799232420250954191273291064959729399083708901198180530360756525794532874729630035468834103032735411088654336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082F02LogY) * q11EdgeS001G007082F02LogP6) / ((1 : Rat) - (q11EdgeS001G007082F02LogY ^ 2))))) + ((q11EdgeS001G007082F02LogUp - q11EdgeS001G007082F02LogDown) / q11EdgeS001G007082F02LogDown)) + ((q11EdgeS001G007082F02LogK : Rat) * L2.hi))) = N3.frac (3496432501787) 1099511627776 := root129_rup_cert (3496432501787 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G007082F02LogPositive.lo = N3.frac (1748216250871) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G007082F02LogPositive.hi = N3.frac (3496432501787) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496432501742 : Int) * 549755813888 = (1748216250871 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082F02LogY) * q11EdgeS001G007082F02LogP6) / ((1 : Rat) - (q11EdgeS001G007082F02LogY ^ 2))))) + ((q11EdgeS001G007082F02LogK : Rat) * L2.lo))) = q11EdgeS001G007082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496432501787 : Int) * 1099511627776 = (3496432501787 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G007082F02LogY * q11EdgeS001G007082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082F02LogY) * q11EdgeS001G007082F02LogP6) / ((1 : Rat) - (q11EdgeS001G007082F02LogY ^ 2))))) + ((q11EdgeS001G007082F02LogUp - q11EdgeS001G007082F02LogDown) / q11EdgeS001G007082F02LogDown)) + ((q11EdgeS001G007082F02LogK : Rat) * L2.hi))) = q11EdgeS001G007082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G007082F02LogValue : QI := ⟨((1748216250871 : Rat) / 549755813888), ((3496432501787 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G007082F02LogValue_exact : logI q11EdgeS001G007082F02LogArgument = q11EdgeS001G007082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G007082F02LogArgument q11EdgeS001G007082F02LogK q11EdgeS001G007082F02LogPositive q11EdgeS001G007082F02LogValue q11EdgeS001G007082F02LogK_exact q11EdgeS001G007082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F02LogArgument = N3.frac (602759233197674063778211290730108889554307081) (25066467579220602928519400240028702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25066467579220602928519400240028702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25066467579220602928519400240028702024999999 rfl
  have hInt7 : (0 : Int) * 25066467579220602928519400240028702025000000 < (602759233197674063778211290730108889554307081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602759233197674063778211290730108889554307080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G007082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082F02LogPositive.lo = N3.frac (1748216250871) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G007082F02LogPositive.hi = N3.frac (3496432501787) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G007082F02LogValue.lo = N3.frac (1748216250871) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G007082F02LogValue.hi = N3.frac (3496432501787) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1748216250871 : Int) * 549755813888 = (1748216250871 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G007082F02LogPositive.lo = q11EdgeS001G007082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3496432501787 : Int) * 1099511627776 = (3496432501787 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G007082F02LogPositive.hi = q11EdgeS001G007082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G007082F02AtanMagnitude : Rat := ((24547608184269462336509 : Rat) / 417331557950000000000)
def q11EdgeS001G007082F02AtanReduced : Rat := ((417331557950000000000 : Rat) / 24547608184269462336509)
def q11EdgeS001G007082F02AtanRatio : Rat := ((417331557950000000000 : Rat) / 24547608184269462336509)
def q11EdgeS001G007082F02AtanDown : Rat := ((9346346437 : Rat) / 549755813888)
def q11EdgeS001G007082F02AtanUp : Rat := ((18692692875 : Rat) / 1099511627776)
def q11EdgeS001G007082F02AtanIndex : Nat := 0
theorem q11EdgeS001G007082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G007082F02AtanArgument = q11EdgeS001G007082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G007082F02AtanArgument = N3.frac (24547608184269462336509) (417331557950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (0 : Int) * 417331557950000000000 ≤ (24547608184269462336509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24547608184269462336509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G007082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G007082F02AtanMagnitude = N3.frac (24547608184269462336509) (417331557950000000000) := rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24547608184269462336509 : Int) * 417331557950000000000 = (24547608184269462336509 : Int) * 417331557950000000000 := rfl
  have hBridge11 : q11EdgeS001G007082F02AtanArgument = q11EdgeS001G007082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G007082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G007082F02AtanMagnitude = q11EdgeS001G007082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G007082F02AtanMagnitude = N3.frac (24547608184269462336509) (417331557950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt5 : (1 : Int) * 417331557950000000000 < (24547608184269462336509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24130276626319462336508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G007082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (417331557950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24547608184269462336509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24547608184269462336509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 417331557950000000000 * (24547608184269462336509 : Int) = (417331557950000000000 : Int) * 1 * (24547608184269462336509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G007082F02AtanMagnitude) = N3.frac (417331557950000000000) (24547608184269462336509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G007082F02AtanReduced = N3.frac (417331557950000000000) (24547608184269462336509) := rfl
  have hInt14 : (24547608184269462336509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24547608184269462336509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (417331557950000000000 : Int) * 24547608184269462336509 = (417331557950000000000 : Int) * 24547608184269462336509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G007082F02AtanMagnitude) = q11EdgeS001G007082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G007082F02AtanIndex_exact : atIdx q11EdgeS001G007082F02AtanReduced = q11EdgeS001G007082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G007082F02AtanReduced = N3.frac (417331557950000000000) (24547608184269462336509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24547608184269462336509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24547608184269462336508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (417331557950000000000 : Int) * 8 < (1 : Int) * 24547608184269462336509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21208955720669462336508 rfl
  have hBridge13 : q11EdgeS001G007082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G007082F02AtanIndex]
theorem q11EdgeS001G007082F02AtanRatio_exact : (q11EdgeS001G007082F02AtanReduced - (q11EdgeS001G007082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G007082F02AtanReduced * ((q11EdgeS001G007082F02AtanIndex : Rat) / 4)) = q11EdgeS001G007082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G007082F02AtanReduced = N3.frac (417331557950000000000) (24547608184269462336509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G007082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G007082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G007082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G007082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24547608184269462336509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24547608184269462336509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((417331557950000000000 : Int) * 1 - (0 : Int) * 24547608184269462336509) * (24547608184269462336509 : Int) = (417331557950000000000 : Int) * 24547608184269462336509 * 1 := rfl
  have hBridge16 : (q11EdgeS001G007082F02AtanReduced - ((q11EdgeS001G007082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (417331557950000000000) (24547608184269462336509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24547608184269462336509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (417331557950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24547608184269462336509 * 1 := rfl
  have hBridge22 : (q11EdgeS001G007082F02AtanReduced * ((q11EdgeS001G007082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G007082F02AtanReduced * ((q11EdgeS001G007082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24547608184269462336509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24547608184269462336509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (417331557950000000000 : Int) * 1 * (24547608184269462336509 : Int) = (417331557950000000000 : Int) * 24547608184269462336509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082F02AtanReduced - ((q11EdgeS001G007082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082F02AtanReduced * ((q11EdgeS001G007082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (417331557950000000000) (24547608184269462336509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G007082F02AtanRatio = N3.frac (417331557950000000000) (24547608184269462336509) := rfl
  have hInt35 : (24547608184269462336509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24547608184269462336509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (417331557950000000000 : Int) * 24547608184269462336509 = (417331557950000000000 : Int) * 24547608184269462336509 := rfl
  have hBridge38 : ((q11EdgeS001G007082F02AtanReduced - ((q11EdgeS001G007082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082F02AtanReduced * ((q11EdgeS001G007082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G007082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G007082F02AtanDown_exact : rdn q11EdgeS001G007082F02AtanRatio = q11EdgeS001G007082F02AtanDown := by
  have hBridge1 : q11EdgeS001G007082F02AtanRatio = N3.frac (417331557950000000000) (24547608184269462336509) := rfl
  have hInt2 : 0 < (24547608184269462336509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18692692874 : Int) * 24547608184269462336509 ≤ (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24060716105726825663134 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 < ((18692692874 : Int)+1) * 24547608184269462336509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486892078542636673374 rfl
  have hBridge5 : (rdn q11EdgeS001G007082F02AtanRatio) = N3.frac (18692692874) 1099511627776 := root129_rdn_cert (18692692874 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082F02AtanDown = N3.frac (9346346437) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18692692874 : Int) * 549755813888 = (9346346437 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G007082F02AtanRatio) = q11EdgeS001G007082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G007082F02AtanUp_exact : rup q11EdgeS001G007082F02AtanRatio = q11EdgeS001G007082F02AtanUp := by
  have hBridge1 : q11EdgeS001G007082F02AtanRatio = N3.frac (417331557950000000000) (24547608184269462336509) := rfl
  have hInt2 : 0 < (24547608184269462336509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18692692875 : Int)-1) * 24547608184269462336509 < (417331557950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24060716105726825663133 rfl
  have hInt4 : (417331557950000000000 : Int) * 1099511627776 ≤ (18692692875 : Int) * 24547608184269462336509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486892078542636673375 rfl
  have hBridge5 : (rup q11EdgeS001G007082F02AtanRatio) = N3.frac (18692692875) 1099511627776 := root129_rup_cert (18692692875 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082F02AtanUp = N3.frac (18692692875) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18692692875 : Int) * 1099511627776 = (18692692875 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G007082F02AtanRatio) = q11EdgeS001G007082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G007082F02AtanH0 : Rat := ((8736947210105110457632443539128934326647296436523244760687584850703962760578866668102340165977165521451099529674235610397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G007082F02AtanH1 : Rat := ((9635301875645134209925348062816767658022854557889669473614033091895653564663564916540274839166427 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G007082F02AtanH2 : Rat := ((19127692023148658743021009898566525133337962305649676938295846122348387437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G007082F02AtanH3 : Rat := ((9041008970519433989687483665003850862982408150735 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G007082F02AtanH4 : Rat := ((3323759816214746427087263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G007082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082F02AtanP1 : Rat := ((87354191720422594969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G007082F02AtanP2 : Rat := ((7630754811128347442284045499867824110961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G007082F02AtanP3 : Rat := ((666578418742842770592907530135050397545336980077189016355209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G007082F02AtanP4 : Rat := ((58228418987558421446393523119259453788354872138232699090561415916643250040343521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G007082F02AtanP5 : Rat := ((5086496475816273678645785783622870356714816036335912298082226979604076132619955628928704339006345849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G007082F02AtanP6 : Rat := ((444326788333708642240929828737565485122381577008704685832496721632085773652256498092869387078544710903524722494861433681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G007082F02AtanH6_exact : hsum (-q11EdgeS001G007082F02AtanDown ^ 2) 6 0 = q11EdgeS001G007082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G007082F02AtanDown = N3.frac (9346346437) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9346346437 : Int) * (9346346437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (87354191720422594969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F02AtanDown ^ 2) = (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) := pow_two q11EdgeS001G007082F02AtanDown
  have hBridge8 : (q11EdgeS001G007082F02AtanDown ^ 2) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F02AtanDown ^ 2)) = N3.frac (-87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G007082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G007082F02AtanH5_exact : hsum (-q11EdgeS001G007082F02AtanDown ^ 2) 5 1 = q11EdgeS001G007082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G007082F02AtanDown = N3.frac (9346346437) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9346346437 : Int) * (9346346437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (87354191720422594969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F02AtanDown ^ 2) = (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) := pow_two q11EdgeS001G007082F02AtanDown
  have hBridge8 : (q11EdgeS001G007082F02AtanDown ^ 2) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F02AtanDown ^ 2)) = N3.frac (-87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-87354191720422594969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH6)) = q11EdgeS001G007082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F02AtanDown ^ 2) 5 0 q11EdgeS001G007082F02AtanH6 q11EdgeS001G007082F02AtanH5 q11EdgeS001G007082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_327c5cca6bbd6e68 : q11EdgeS001G007082F02AtanH4 = N3.frac (3323759816214746427087263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F02AtanH4_exact : hsum (-q11EdgeS001G007082F02AtanDown ^ 2) 4 2 = q11EdgeS001G007082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G007082F02AtanDown = N3.frac (9346346437) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9346346437 : Int) * (9346346437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (87354191720422594969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F02AtanDown ^ 2) = (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) := pow_two q11EdgeS001G007082F02AtanDown
  have hBridge8 : (q11EdgeS001G007082F02AtanDown ^ 2) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F02AtanDown ^ 2)) = N3.frac (-87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F02AtanH4 = N3.frac (3323759816214746427087263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_327c5cca6bbd6e68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-87354191720422594969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-87354191720422594969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH5) = N3.frac (-87354191720422594969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-87354191720422594969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323759816214746427087263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH5)) = N3.frac (3323759816214746427087263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323759816214746427087263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323759816214746427087263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH5)) = q11EdgeS001G007082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F02AtanDown ^ 2) 4 1 q11EdgeS001G007082F02AtanH5 q11EdgeS001G007082F02AtanH4 q11EdgeS001G007082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d53d1ac6618efb78 : q11EdgeS001G007082F02AtanH3 = N3.frac (9041008970519433989687483665003850862982408150735) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F02AtanH3_exact : hsum (-q11EdgeS001G007082F02AtanDown ^ 2) 3 3 = q11EdgeS001G007082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G007082F02AtanDown = N3.frac (9346346437) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9346346437 : Int) * (9346346437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (87354191720422594969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F02AtanDown ^ 2) = (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) := pow_two q11EdgeS001G007082F02AtanDown
  have hBridge8 : (q11EdgeS001G007082F02AtanDown ^ 2) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F02AtanDown ^ 2)) = N3.frac (-87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F02AtanH3 = N3.frac (9041008970519433989687483665003850862982408150735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d53d1ac6618efb78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F02AtanH4 = N3.frac (3323759816214746427087263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_327c5cca6bbd6e68
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-87354191720422594969 : Int) * (3323759816214746427087263 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-290344352218259528259462489735760162667779847 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH4) = N3.frac (-290344352218259528259462489735760162667779847) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-290344352218259528259462489735760162667779847 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041008970519433989687483665003850862982408150735 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH4)) = N3.frac (9041008970519433989687483665003850862982408150735) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041008970519433989687483665003850862982408150735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041008970519433989687483665003850862982408150735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH4)) = q11EdgeS001G007082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F02AtanDown ^ 2) 3 2 q11EdgeS001G007082F02AtanH4 q11EdgeS001G007082F02AtanH3 q11EdgeS001G007082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dfd75c85eb868043 : q11EdgeS001G007082F02AtanH2 = N3.frac (19127692023148658743021009898566525133337962305649676938295846122348387437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F02AtanH2_exact : hsum (-q11EdgeS001G007082F02AtanDown ^ 2) 2 4 = q11EdgeS001G007082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G007082F02AtanDown = N3.frac (9346346437) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9346346437 : Int) * (9346346437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (87354191720422594969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F02AtanDown ^ 2) = (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) := pow_two q11EdgeS001G007082F02AtanDown
  have hBridge8 : (q11EdgeS001G007082F02AtanDown ^ 2) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F02AtanDown ^ 2)) = N3.frac (-87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F02AtanH2 = N3.frac (19127692023148658743021009898566525133337962305649676938295846122348387437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dfd75c85eb868043
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F02AtanH3 = N3.frac (9041008970519433989687483665003850862982408150735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d53d1ac6618efb78
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-87354191720422594969 : Int) * (9041008970519433989687483665003850862982408150735 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-789770030956815149626670333077884171302353041326918522934205204652215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH3) = N3.frac (-789770030956815149626670333077884171302353041326918522934205204652215) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-789770030956815149626670333077884171302353041326918522934205204652215 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19127692023148658743021009898566525133337962305649676938295846122348387437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH3)) = N3.frac (19127692023148658743021009898566525133337962305649676938295846122348387437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19127692023148658743021009898566525133337962305649676938295846122348387437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19127692023148658743021009898566525133337962305649676938295846122348387437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH3)) = q11EdgeS001G007082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F02AtanDown ^ 2) 2 3 q11EdgeS001G007082F02AtanH3 q11EdgeS001G007082F02AtanH2 q11EdgeS001G007082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bd77e5aaa6c08e21 : q11EdgeS001G007082F02AtanH1 = N3.frac (9635301875645134209925348062816767658022854557889669473614033091895653564663564916540274839166427) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F02AtanH1_exact : hsum (-q11EdgeS001G007082F02AtanDown ^ 2) 1 5 = q11EdgeS001G007082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G007082F02AtanDown = N3.frac (9346346437) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9346346437 : Int) * (9346346437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (87354191720422594969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F02AtanDown ^ 2) = (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) := pow_two q11EdgeS001G007082F02AtanDown
  have hBridge8 : (q11EdgeS001G007082F02AtanDown ^ 2) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F02AtanDown ^ 2)) = N3.frac (-87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F02AtanH1 = N3.frac (9635301875645134209925348062816767658022854557889669473614033091895653564663564916540274839166427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bd77e5aaa6c08e21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F02AtanH2 = N3.frac (19127692023148658743021009898566525133337962305649676938295846122348387437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dfd75c85eb868043
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-87354191720422594969 : Int) * (19127692023148658743021009898566525133337962305649676938295846122348387437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1670884076159325880316275565391296532316236336635015795471037146001838760809440008636139004453 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH2) = N3.frac (-1670884076159325880316275565391296532316236336635015795471037146001838760809440008636139004453) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1670884076159325880316275565391296532316236336635015795471037146001838760809440008636139004453 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635301875645134209925348062816767658022854557889669473614033091895653564663564916540274839166427 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH2)) = N3.frac (9635301875645134209925348062816767658022854557889669473614033091895653564663564916540274839166427) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635301875645134209925348062816767658022854557889669473614033091895653564663564916540274839166427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635301875645134209925348062816767658022854557889669473614033091895653564663564916540274839166427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH2)) = q11EdgeS001G007082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F02AtanDown ^ 2) 1 4 q11EdgeS001G007082F02AtanH2 q11EdgeS001G007082F02AtanH1 q11EdgeS001G007082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a0e207864fe60c3f : q11EdgeS001G007082F02AtanH0 = N3.frac (8736947210105110457632443539128934326647296436523244760687584850703962760578866668102340165977165521451099529674235610397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F02AtanH0_exact : hsum (-q11EdgeS001G007082F02AtanDown ^ 2) 0 6 = q11EdgeS001G007082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G007082F02AtanDown = N3.frac (9346346437) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9346346437 : Int) * (9346346437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (87354191720422594969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082F02AtanDown ^ 2) = (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) := pow_two q11EdgeS001G007082F02AtanDown
  have hBridge8 : (q11EdgeS001G007082F02AtanDown ^ 2) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082F02AtanDown ^ 2)) = N3.frac (-87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082F02AtanH0 = N3.frac (8736947210105110457632443539128934326647296436523244760687584850703962760578866668102340165977165521451099529674235610397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a0e207864fe60c3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082F02AtanH1 = N3.frac (9635301875645134209925348062816767658022854557889669473614033091895653564663564916540274839166427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bd77e5aaa6c08e21
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-87354191720422594969 : Int) * (9635301875645134209925348062816767658022854557889669473614033091895653564663564916540274839166427 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-841684007329252482556393478913470767186544095172692396628694621568499468354757084887518706113371054178293456203905763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH1) = N3.frac (-841684007329252482556393478913470767186544095172692396628694621568499468354757084887518706113371054178293456203905763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-841684007329252482556393478913470767186544095172692396628694621568499468354757084887518706113371054178293456203905763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736947210105110457632443539128934326647296436523244760687584850703962760578866668102340165977165521451099529674235610397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH1)) = N3.frac (8736947210105110457632443539128934326647296436523244760687584850703962760578866668102340165977165521451099529674235610397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736947210105110457632443539128934326647296436523244760687584850703962760578866668102340165977165521451099529674235610397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736947210105110457632443539128934326647296436523244760687584850703962760578866668102340165977165521451099529674235610397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082F02AtanDown ^ 2)) * q11EdgeS001G007082F02AtanH1)) = q11EdgeS001G007082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082F02AtanDown ^ 2) 0 5 q11EdgeS001G007082F02AtanH1 q11EdgeS001G007082F02AtanH0 q11EdgeS001G007082F02AtanH1_exact hBridge33
theorem q11EdgeS001G007082F02AtanP0_exact : (q11EdgeS001G007082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G007082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G007082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_30a174808356570b : q11EdgeS001G007082F02AtanP1 = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F02AtanP1_exact : (q11EdgeS001G007082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G007082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G007082F02AtanP1 = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_30a174808356570b
  have hBridge2 : q11EdgeS001G007082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082F02AtanDown = N3.frac (9346346437) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9346346437 : Int) * (9346346437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (87354191720422594969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F02AtanDown ^ 2) = (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) := pow_two q11EdgeS001G007082F02AtanDown
  have hBridge10 : (q11EdgeS001G007082F02AtanDown ^ 2) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (87354191720422594969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (87354191720422594969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F02AtanP0 * (q11EdgeS001G007082F02AtanDown ^ 2)) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87354191720422594969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (87354191720422594969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F02AtanP0 * (q11EdgeS001G007082F02AtanDown ^ 2)) = q11EdgeS001G007082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F02AtanDown ^ 2) 0 q11EdgeS001G007082F02AtanP0 q11EdgeS001G007082F02AtanP1 q11EdgeS001G007082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2d9d4617187036e4 : q11EdgeS001G007082F02AtanP2 = N3.frac (7630754811128347442284045499867824110961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F02AtanP2_exact : (q11EdgeS001G007082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G007082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G007082F02AtanP2 = N3.frac (7630754811128347442284045499867824110961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2d9d4617187036e4
  have hBridge2 : q11EdgeS001G007082F02AtanP1 = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_30a174808356570b
  have hBridge3 : q11EdgeS001G007082F02AtanDown = N3.frac (9346346437) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9346346437 : Int) * (9346346437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (87354191720422594969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F02AtanDown ^ 2) = (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) := pow_two q11EdgeS001G007082F02AtanDown
  have hBridge10 : (q11EdgeS001G007082F02AtanDown ^ 2) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87354191720422594969 : Int) * (87354191720422594969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7630754811128347442284045499867824110961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F02AtanP1 * (q11EdgeS001G007082F02AtanDown ^ 2)) = N3.frac (7630754811128347442284045499867824110961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7630754811128347442284045499867824110961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7630754811128347442284045499867824110961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F02AtanP1 * (q11EdgeS001G007082F02AtanDown ^ 2)) = q11EdgeS001G007082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F02AtanDown ^ 2) 1 q11EdgeS001G007082F02AtanP1 q11EdgeS001G007082F02AtanP2 q11EdgeS001G007082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_03d5c51660cf644b : q11EdgeS001G007082F02AtanP3 = N3.frac (666578418742842770592907530135050397545336980077189016355209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F02AtanP3_exact : (q11EdgeS001G007082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G007082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G007082F02AtanP3 = N3.frac (666578418742842770592907530135050397545336980077189016355209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_03d5c51660cf644b
  have hBridge2 : q11EdgeS001G007082F02AtanP2 = N3.frac (7630754811128347442284045499867824110961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2d9d4617187036e4
  have hBridge3 : q11EdgeS001G007082F02AtanDown = N3.frac (9346346437) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9346346437 : Int) * (9346346437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (87354191720422594969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F02AtanDown ^ 2) = (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) := pow_two q11EdgeS001G007082F02AtanDown
  have hBridge10 : (q11EdgeS001G007082F02AtanDown ^ 2) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7630754811128347442284045499867824110961 : Int) * (87354191720422594969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (666578418742842770592907530135050397545336980077189016355209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F02AtanP2 * (q11EdgeS001G007082F02AtanDown ^ 2)) = N3.frac (666578418742842770592907530135050397545336980077189016355209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (666578418742842770592907530135050397545336980077189016355209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (666578418742842770592907530135050397545336980077189016355209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F02AtanP2 * (q11EdgeS001G007082F02AtanDown ^ 2)) = q11EdgeS001G007082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F02AtanDown ^ 2) 2 q11EdgeS001G007082F02AtanP2 q11EdgeS001G007082F02AtanP3 q11EdgeS001G007082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c6019f9e69662b3c : q11EdgeS001G007082F02AtanP4 = N3.frac (58228418987558421446393523119259453788354872138232699090561415916643250040343521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F02AtanP4_exact : (q11EdgeS001G007082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G007082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G007082F02AtanP4 = N3.frac (58228418987558421446393523119259453788354872138232699090561415916643250040343521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c6019f9e69662b3c
  have hBridge2 : q11EdgeS001G007082F02AtanP3 = N3.frac (666578418742842770592907530135050397545336980077189016355209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_03d5c51660cf644b
  have hBridge3 : q11EdgeS001G007082F02AtanDown = N3.frac (9346346437) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9346346437 : Int) * (9346346437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (87354191720422594969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F02AtanDown ^ 2) = (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) := pow_two q11EdgeS001G007082F02AtanDown
  have hBridge10 : (q11EdgeS001G007082F02AtanDown ^ 2) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (666578418742842770592907530135050397545336980077189016355209 : Int) * (87354191720422594969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (58228418987558421446393523119259453788354872138232699090561415916643250040343521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F02AtanP3 * (q11EdgeS001G007082F02AtanDown ^ 2)) = N3.frac (58228418987558421446393523119259453788354872138232699090561415916643250040343521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58228418987558421446393523119259453788354872138232699090561415916643250040343521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (58228418987558421446393523119259453788354872138232699090561415916643250040343521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F02AtanP3 * (q11EdgeS001G007082F02AtanDown ^ 2)) = q11EdgeS001G007082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F02AtanDown ^ 2) 3 q11EdgeS001G007082F02AtanP3 q11EdgeS001G007082F02AtanP4 q11EdgeS001G007082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_340b15efcff5dd61 : q11EdgeS001G007082F02AtanP5 = N3.frac (5086496475816273678645785783622870356714816036335912298082226979604076132619955628928704339006345849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F02AtanP5_exact : (q11EdgeS001G007082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G007082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G007082F02AtanP5 = N3.frac (5086496475816273678645785783622870356714816036335912298082226979604076132619955628928704339006345849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_340b15efcff5dd61
  have hBridge2 : q11EdgeS001G007082F02AtanP4 = N3.frac (58228418987558421446393523119259453788354872138232699090561415916643250040343521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c6019f9e69662b3c
  have hBridge3 : q11EdgeS001G007082F02AtanDown = N3.frac (9346346437) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9346346437 : Int) * (9346346437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (87354191720422594969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F02AtanDown ^ 2) = (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) := pow_two q11EdgeS001G007082F02AtanDown
  have hBridge10 : (q11EdgeS001G007082F02AtanDown ^ 2) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58228418987558421446393523119259453788354872138232699090561415916643250040343521 : Int) * (87354191720422594969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5086496475816273678645785783622870356714816036335912298082226979604076132619955628928704339006345849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F02AtanP4 * (q11EdgeS001G007082F02AtanDown ^ 2)) = N3.frac (5086496475816273678645785783622870356714816036335912298082226979604076132619955628928704339006345849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5086496475816273678645785783622870356714816036335912298082226979604076132619955628928704339006345849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5086496475816273678645785783622870356714816036335912298082226979604076132619955628928704339006345849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F02AtanP4 * (q11EdgeS001G007082F02AtanDown ^ 2)) = q11EdgeS001G007082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F02AtanDown ^ 2) 4 q11EdgeS001G007082F02AtanP4 q11EdgeS001G007082F02AtanP5 q11EdgeS001G007082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_21c34d7a62954281 : q11EdgeS001G007082F02AtanP6 = N3.frac (444326788333708642240929828737565485122381577008704685832496721632085773652256498092869387078544710903524722494861433681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F02AtanP6_exact : (q11EdgeS001G007082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G007082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G007082F02AtanP6 = N3.frac (444326788333708642240929828737565485122381577008704685832496721632085773652256498092869387078544710903524722494861433681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_21c34d7a62954281
  have hBridge2 : q11EdgeS001G007082F02AtanP5 = N3.frac (5086496475816273678645785783622870356714816036335912298082226979604076132619955628928704339006345849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_340b15efcff5dd61
  have hBridge3 : q11EdgeS001G007082F02AtanDown = N3.frac (9346346437) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9346346437 : Int) * (9346346437 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (87354191720422594969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082F02AtanDown ^ 2) = (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanDown) := pow_two q11EdgeS001G007082F02AtanDown
  have hBridge10 : (q11EdgeS001G007082F02AtanDown ^ 2) = N3.frac (87354191720422594969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5086496475816273678645785783622870356714816036335912298082226979604076132619955628928704339006345849 : Int) * (87354191720422594969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (444326788333708642240929828737565485122381577008704685832496721632085773652256498092869387078544710903524722494861433681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082F02AtanP5 * (q11EdgeS001G007082F02AtanDown ^ 2)) = N3.frac (444326788333708642240929828737565485122381577008704685832496721632085773652256498092869387078544710903524722494861433681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (444326788333708642240929828737565485122381577008704685832496721632085773652256498092869387078544710903524722494861433681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (444326788333708642240929828737565485122381577008704685832496721632085773652256498092869387078544710903524722494861433681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082F02AtanP5 * (q11EdgeS001G007082F02AtanDown ^ 2)) = q11EdgeS001G007082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082F02AtanDown ^ 2) 5 q11EdgeS001G007082F02AtanP5 q11EdgeS001G007082F02AtanP6 q11EdgeS001G007082F02AtanP5_exact hBridge19
def q11EdgeS001G007082F02AtanSeries : QI := ⟨((320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603 : Rat) / (45045 * 2 ^ 507)), ((320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G007082F02AtanShifted : QI := ⟨((320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603 : Rat) / (45045 * 2 ^ 507)), ((320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G007082F02AtanPositive : QI := ⟨((559343725182234879297301003347130298848367332507267429229951335822268866836601234539499593020070022940125665510191765781358214398943123434715667086692496641743864007132471 : Rat) / (859165191650390625 * 2 ^ 507)), ((559343725182562283802460433681399511921548380366421846122480337792151219935555707038670658375287910484436127038343659959966926539733159973784115155016552500150995153681097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G007082F02AtanValue : QI := ⟨((213552241739 : Rat) / 137438953472), ((854208966957 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7256ee1544744558 : q11EdgeS001G007082F02AtanSeries.lo = N3.frac (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fbc11b2554f213ea : q11EdgeS001G007082F02AtanSeries.hi = N3.frac (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F02AtanSeries_exact : atser q11EdgeS001G007082F02AtanRatio = q11EdgeS001G007082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G007082F02AtanRatio q11EdgeS001G007082F02AtanDown q11EdgeS001G007082F02AtanUp q11EdgeS001G007082F02AtanH0 q11EdgeS001G007082F02AtanP6 q11EdgeS001G007082F02AtanSeries
    q11EdgeS001G007082F02AtanDown_exact q11EdgeS001G007082F02AtanUp_exact q11EdgeS001G007082F02AtanH0_exact q11EdgeS001G007082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F02AtanDown = N3.frac (9346346437) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G007082F02AtanUp = N3.frac (18692692875) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G007082F02AtanH0 = N3.frac (8736947210105110457632443539128934326647296436523244760687584850703962760578866668102340165977165521451099529674235610397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a0e207864fe60c3f
  have hBridge7 : q11EdgeS001G007082F02AtanP6 = N3.frac (444326788333708642240929828737565485122381577008704685832496721632085773652256498092869387078544710903524722494861433681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_21c34d7a62954281
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (9346346437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9346346437 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G007082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9346346437 : Int) * (8736947210105110457632443539128934326647296436523244760687584850703962760578866668102340165977165521451099529674235610397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (81658535427422989521184428127541385427466953205181825336731326339512159289116974540916368561642669594773731158903167767932521105489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanH0) = N3.frac (81658535427422989521184428127541385427466953205181825336731326339512159289116974540916368561642669594773731158903167767932521105489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9346346437 : Int) * (444326788333708642240929828737565485122381577008704685832496721632085773652256498092869387078544710903524722494861433681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4152832095006410935404622200388365379927747561229748158415760113040225695453155997960387091027930197898353340831261911493126144597 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanP6) = N3.frac (4152832095006410935404622200388365379927747561229748158415760113040225695453155997960387091027930197898353340831261911493126144597) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4152832095006410935404622200388365379927747561229748158415760113040225695453155997960387091027930197898353340831261911493126144597 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4152832095006410935404622200388365379927747561229748158415760113040225695453155997960387091027930197898353340831261911493126144597 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanP6) / (13 : Rat)) = N3.frac (4152832095006410935404622200388365379927747561229748158415760113040225695453155997960387091027930197898353340831261911493126144597) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((81658535427422989521184428127541385427466953205181825336731326339512159289116974540916368561642669594773731158903167767932521105489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4152832095006410935404622200388365379927747561229748158415760113040225695453155997960387091027930197898353340831261911493126144597 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanH0) - ((q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanP6) / (13 : Rat))) = N3.frac (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((81658535427422989521184428127541385427466953205181825336731326339512159289116974540916368561642669594773731158903167767932521105489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4152832095006410935404622200388365379927747561229748158415760113040225695453155997960387091027930197898353340831261911493126144597 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (320837113577914605437358960555685983407216874441560489921570273611377705956948793560112589983421580875426202329525730857922315250123748907717381302987378813 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanH0) + ((q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanP6) / (13 : Rat))) = N3.frac (320837113577914605437358960555685983407216874441560489921570273611377705956948793560112589983421580875426202329525730857922315250123748907717381302987378813) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18692692875 : Int) * 549755813888 - (9346346437 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G007082F02AtanUp - q11EdgeS001G007082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((320837113577914605437358960555685983407216874441560489921570273611377705956948793560112589983421580875426202329525730857922315250123748907717381302987378813 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanH0) + ((q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G007082F02AtanUp - q11EdgeS001G007082F02AtanDown)) = N3.frac (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G007082F02AtanSeries.lo = N3.frac (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7256ee1544744558
  have hBridge52 : q11EdgeS001G007082F02AtanSeries.hi = N3.frac (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbc11b2554f213ea
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanH0) - ((q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanP6) / (13 : Rat))) = q11EdgeS001G007082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanH0) + ((q11EdgeS001G007082F02AtanDown * q11EdgeS001G007082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G007082F02AtanUp - q11EdgeS001G007082F02AtanDown)) = q11EdgeS001G007082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e52908f9e9965bfd : q11EdgeS001G007082F02AtanShifted.lo = N3.frac (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9679f5ec84b84f66 : q11EdgeS001G007082F02AtanShifted.hi = N3.frac (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F02AtanShifted_exact : atanS q11EdgeS001G007082F02AtanReduced = q11EdgeS001G007082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G007082F02AtanReduced q11EdgeS001G007082F02AtanRatio q11EdgeS001G007082F02AtanIndex q11EdgeS001G007082F02AtanSeries q11EdgeS001G007082F02AtanShifted
    q11EdgeS001G007082F02AtanIndex_exact q11EdgeS001G007082F02AtanRatio_exact q11EdgeS001G007082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F02AtanSeries.lo = N3.frac (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7256ee1544744558
  have hBridge5 : q11EdgeS001G007082F02AtanSeries.hi = N3.frac (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbc11b2554f213ea
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G007082F02AtanSeries.lo) = N3.frac (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G007082F02AtanSeries.hi) = N3.frac (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G007082F02AtanShifted.lo = N3.frac (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e52908f9e9965bfd
  have hBridge17 : q11EdgeS001G007082F02AtanShifted.hi = N3.frac (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9679f5ec84b84f66
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G007082F02AtanSeries.lo) = q11EdgeS001G007082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G007082F02AtanSeries.hi) = q11EdgeS001G007082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G007082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a9c4580931f63105 : q11EdgeS001G007082F02AtanPositive.lo = N3.frac (559343725182234879297301003347130298848367332507267429229951335822268866836601234539499593020070022940125665510191765781358214398943123434715667086692496641743864007132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f91655a4f47d9022 : q11EdgeS001G007082F02AtanPositive.hi = N3.frac (559343725182562283802460433681399511921548380366421846122480337792151219935555707038670658375287910484436127038343659959966926539733159973784115155016552500150995153681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082F02AtanPositive_exact : atanP q11EdgeS001G007082F02AtanMagnitude = q11EdgeS001G007082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G007082F02AtanMagnitude q11EdgeS001G007082F02AtanReduced q11EdgeS001G007082F02AtanShifted q11EdgeS001G007082F02AtanPositive
    q11EdgeS001G007082F02AtanReduced_exact q11EdgeS001G007082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F02AtanMagnitude = N3.frac (24547608184269462336509) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (1 : Int) * 417331557950000000000 < (24547608184269462336509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24130276626319462336508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G007082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G007082F02AtanShifted.lo = N3.frac (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e52908f9e9965bfd
  have hBridge24 : q11EdgeS001G007082F02AtanShifted.hi = N3.frac (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9679f5ec84b84f66
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (320837113595080030663064999381685012608392799275843400485088782582379991753619309914499350525208591179685845376509911047419844709147852187072061577843560573 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (559343725182234879297301003347130298848367332507267429229951335822268866836601234539499593020070022940125665510191765781358214398943123434715667086692496641743864007132471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082F02AtanShifted.hi) = N3.frac (559343725182234879297301003347130298848367332507267429229951335822268866836601234539499593020070022940125665510191765781358214398943123434715667086692496641743864007132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (320837113577914605437330181429267588979434520409711798549487374320778383802210972342529221219352090504360336846984907301650879661471788262670733938805321603 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (559343725182562283802460433681399511921548380366421846122480337792151219935555707038670658375287910484436127038343659959966926539733159973784115155016552500150995153681097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082F02AtanShifted.lo) = N3.frac (559343725182562283802460433681399511921548380366421846122480337792151219935555707038670658375287910484436127038343659959966926539733159973784115155016552500150995153681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G007082F02AtanPositive.lo = N3.frac (559343725182234879297301003347130298848367332507267429229951335822268866836601234539499593020070022940125665510191765781358214398943123434715667086692496641743864007132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9c4580931f63105
  have hBridge46 : q11EdgeS001G007082F02AtanPositive.hi = N3.frac (559343725182562283802460433681399511921548380366421846122480337792151219935555707038670658375287910484436127038343659959966926539733159973784115155016552500150995153681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f91655a4f47d9022
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (559343725182234879297301003347130298848367332507267429229951335822268866836601234539499593020070022940125665510191765781358214398943123434715667086692496641743864007132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (559343725182234879297301003347130298848367332507267429229951335822268866836601234539499593020070022940125665510191765781358214398943123434715667086692496641743864007132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082F02AtanShifted.hi) = q11EdgeS001G007082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (559343725182562283802460433681399511921548380366421846122480337792151219935555707038670658375287910484436127038343659959966926539733159973784115155016552500150995153681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (559343725182562283802460433681399511921548380366421846122480337792151219935555707038670658375287910484436127038343659959966926539733159973784115155016552500150995153681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082F02AtanShifted.lo) = q11EdgeS001G007082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G007082F02AtanValue_exact : atanI q11EdgeS001G007082F02AtanArgument = q11EdgeS001G007082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G007082F02AtanArgument q11EdgeS001G007082F02AtanMagnitude q11EdgeS001G007082F02AtanPositive q11EdgeS001G007082F02AtanValue
    q11EdgeS001G007082F02AtanMagnitude_exact q11EdgeS001G007082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F02AtanArgument = N3.frac (24547608184269462336509) (417331557950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (417331557950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417331557949999999999 rfl
  have hInt7 : (0 : Int) * 417331557950000000000 ≤ (24547608184269462336509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24547608184269462336509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G007082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082F02AtanPositive.lo = N3.frac (559343725182234879297301003347130298848367332507267429229951335822268866836601234539499593020070022940125665510191765781358214398943123434715667086692496641743864007132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9c4580931f63105
  have hBridge10 : q11EdgeS001G007082F02AtanPositive.hi = N3.frac (559343725182562283802460433681399511921548380366421846122480337792151219935555707038670658375287910484436127038343659959966926539733159973784115155016552500150995153681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f91655a4f47d9022
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1708417933912 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (559343725182234879297301003347130298848367332507267429229951335822268866836601234539499593020070022940125665510191765781358214398943123434715667086692496641743864007132471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 266735024916016547135135805129047965242005519350321643129583421833356778837196211076377641577213434480602748988633126130052552288002453158100421798227025742201263275114496 rfl
  have hInt13 : (559343725182234879297301003347130298848367332507267429229951335822268866836601234539499593020070022940125665510191765781358214398943123434715667086692496641743864007132471 : Int) * 1099511627776 < ((1708417933912 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 93250033513382160225079355743996965938655225190718038125970434797234888299152825360919480758773754872086925539018102870460610117049811319651491105248174257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G007082F02AtanPositive.lo) = N3.frac (1708417933912) 1099511627776 := root129_rdn_cert (1708417933912 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1708417933914 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (559343725182562283802460433681399511921548380366421846122480337792151219935555707038670658375287910484436127038343659959966926539733159973784115155016552500150995153681097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 266735026895658877004134905751876376033577675253956571068086148251395172979852054034779708238137127452026691760745462024606151596616942965454030030325567210190240871350271 rfl
  have hInt17 : (559343725182562283802460433681399511921548380366421846122480337792151219935555707038670658375287910484436127038343659959966926539733159973784115155016552500150995153681097 : Int) * 1099511627776 ≤ (1708417933914 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 93250031533739830356080255121168555147083069287083110187467708379196494156496982402517414097850061900662982766905766975907010808435321512297882873149632789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G007082F02AtanPositive.hi) = N3.frac (1708417933914) 1099511627776 := root129_rup_cert (1708417933914 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G007082F02AtanValue.lo = N3.frac (213552241739) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G007082F02AtanValue.hi = N3.frac (854208966957) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708417933912 : Int) * 137438953472 = (213552241739 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G007082F02AtanPositive.lo) = q11EdgeS001G007082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708417933914 : Int) * 549755813888 = (854208966957 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G007082F02AtanPositive.hi) = q11EdgeS001G007082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G007082F02 : EV := ⟨⟨((830752552499 : Rat) / 274877906944), ((830752552527 : Rat) / 274877906944)⟩, ⟨((1748216250871 : Rat) / 1099511627776), ((3496432501787 : Rat) / 2199023255552)⟩, ⟨((213552241739 : Rat) / 137438953472), ((854208966957 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G007082F02AtU_exact : edge q11EdgeS001G007082F02U q11EdgeS001G007082Y = q11EdgeS001G007082F02 := by
  refine q11Edge082_exact q11EdgeS001G007082F02U q11EdgeS001G007082Y q11EdgeS001G007082F02LogArgument q11EdgeS001G007082F02AtanArgument q11EdgeS001G007082F02LogValue q11EdgeS001G007082F02AtanValue q11EdgeS001G007082F02
    q11EdgeS001G007082F02LogArgument_exact q11EdgeS001G007082F02AtanArgument_exact q11EdgeS001G007082F02LogValue_exact q11EdgeS001G007082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082F02U = N3.frac (24547608184269462336509) (5006642345846226205000) := rfl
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
  have hInt18 : (0 : Int) * 5006642345846226205000 ≤ (24547608184269462336509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24547608184269462336509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G007082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001328469169245241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001328469169245240 rfl
  have hInt22 : (0 : Int) * 1001328469169245241 ≤ (83466311590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83466311590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G007082F02LogValue.lo = N3.frac (1748216250871) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G007082F02LogValue.hi = N3.frac (3496432501787) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1748216250871 : Int) * (1099511627776 : Int) = (1748216250871 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F02LogValue.lo) = N3.frac (1748216250871) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3496432501787 : Int) * (2199023255552 : Int) = (3496432501787 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F02LogValue.hi) = N3.frac (3496432501787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G007082F02AtanValue.lo = N3.frac (213552241739) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G007082F02AtanValue.hi = N3.frac (854208966957) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1748216250871 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (648704623095 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F02LogValue.lo) - (1 : Rat)) = N3.frac (648704623095) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1100972295074727065369251414016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24547608184269462336509 : Int) * (648704623095 : Int) * (1100972295074727065369251414016000 : Int) = (3184829383012051774584673780615071 : Int) * 5006642345846226205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F02LogValue.lo) - (1 : Rat))) = N3.frac (3184829383012051774584673780615071) (1100972295074727065369251414016000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075168256908913149774659584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83466311590000000 : Int) * (213552241739 : Int) * (1075168256908913149774659584 : Int) = (139253265232268573867265625 : Int) * 1001328469169245241 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G007082Y * q11EdgeS001G007082F02AtanValue.lo) = N3.frac (139253265232268573867265625) (1075168256908913149774659584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1100972295074727065369251414016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075168256908913149774659584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1100972295074727065369251414016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3184829383012051774584673780615071 : Int) * 1075168256908913149774659584 + (139253265232268573867265625 : Int) * 1100972295074727065369251414016000) * (1100972295074727065369251414016000 : Int) = (3327424726609894794224753780615071 : Int) * 1100972295074727065369251414016000 * 1075168256908913149774659584 := rfl
  have hBridge57 : ((q11EdgeS001G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F02AtanValue.lo)) = N3.frac (3327424726609894794224753780615071) (1100972295074727065369251414016000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3496432501787 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297409246235 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F02LogValue.hi) - (1 : Rat)) = N3.frac (1297409246235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2201944590149454130738502828032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24547608184269462336509 : Int) * (1297409246235 : Int) * (2201944590149454130738502828032000 : Int) = (6369658766245032022827772722258723 : Int) * 5006642345846226205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F02LogValue.hi) - (1 : Rat))) = N3.frac (6369658766245032022827772722258723) (2201944590149454130738502828032000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (83466311590000000 : Int) * (854208966957 : Int) * (4300673027635652599098638336 : Int) = (557013060929726376028359375 : Int) * 1001328469169245241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G007082Y * q11EdgeS001G007082F02AtanValue.hi) = N3.frac (557013060929726376028359375) (4300673027635652599098638336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2201944590149454130738502828032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2201944590149454130738502828032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6369658766245032022827772722258723 : Int) * 4300673027635652599098638336 + (557013060929726376028359375 : Int) * 2201944590149454130738502828032000) * (2201944590149454130738502828032000 : Int) = (6654849453441051927354292722258723 : Int) * 2201944590149454130738502828032000 * 4300673027635652599098638336 := rfl
  have hBridge77 : ((q11EdgeS001G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F02AtanValue.hi)) = N3.frac (6654849453441051927354292722258723) (2201944590149454130738502828032000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1100972295074727065369251414016000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3323010209996 : Int) * 1100972295074727065369251414016000 ≤ (3327424726609894794224753780615071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 910345341106632746258611983876096 rfl
  have hInt80 : (3327424726609894794224753780615071 : Int) * 1099511627776 < ((3323010209996 : Int)+1) * 1100972295074727065369251414016000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190626953968094319110639430139903 rfl
  have hBridge81 : (rdn ((q11EdgeS001G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F02AtanValue.lo))) = N3.frac (3323010209996) 1099511627776 := root129_rdn_cert (3323010209996 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2201944590149454130738502828032000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3323010210108 : Int)-1) * 2201944590149454130738502828032000 < (6654849453441051927354292722258723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 685355590349162458648783825666047 rfl
  have hInt84 : (6654849453441051927354292722258723 : Int) * 1099511627776 ≤ (3323010210108 : Int) * 2201944590149454130738502828032000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1516588999800291672089719002365952 rfl
  have hBridge85 : (rup ((q11EdgeS001G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F02AtanValue.hi))) = N3.frac (3323010210108) 1099511627776 := root129_rup_cert (3323010210108 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G007082F02.g.lo = N3.frac (830752552499) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3323010209996 : Int) * 274877906944 = (830752552499 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F02AtanValue.lo))) = q11EdgeS001G007082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G007082F02.g.hi = N3.frac (830752552527) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3323010210108 : Int) * 274877906944 = (830752552527 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G007082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082F02AtanValue.hi))) = q11EdgeS001G007082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G007082F02.l.lo = N3.frac (1748216250871) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1748216250871 : Int) * 1099511627776 = (1748216250871 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F02LogValue.lo) = q11EdgeS001G007082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G007082F02.l.hi = N3.frac (3496432501787) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3496432501787 : Int) * 2199023255552 = (3496432501787 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082F02LogValue.hi) = q11EdgeS001G007082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G007082F02.a.lo = N3.frac (213552241739) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (213552241739 : Int) * 137438953472 = (213552241739 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G007082F02AtanValue.lo = q11EdgeS001G007082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G007082F02.a.hi = N3.frac (854208966957) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (854208966957 : Int) * 549755813888 = (854208966957 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G007082F02AtanValue.hi = q11EdgeS001G007082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G007082F02_exact : edge (q11EdgeS001G007082X + frequencyEdge 2) q11EdgeS001G007082Y = q11EdgeS001G007082F02 := by
  rw [q11EdgeS001G007082F02U_exact]
  exact q11EdgeS001G007082F02AtU_exact

end Li2Lean.P0.Q11Data
end
