/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G034.Coordinates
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
def q11EdgeS000G034082P03U : Rat := ((556517798932062269799 : Rat) / 312718912626338661250)
def q11EdgeS000G034082P03LogArgument : Rat := ((310070810435619343050184402486863867500401 : Rat) / 97793118314199633771573238576442251562500)
def q11EdgeS000G034082P03AtanArgument : Rat := ((556517798932062269799 : Rat) / 18940694481250000000)
theorem q11EdgeS000G034082P03U_exact : q11EdgeS000G034082X - pinnedEdge 3 = q11EdgeS000G034082P03U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312718912626338661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007868477294095732321 : Int) * 32 - (20 : Int) * 1250875650505354645000) * (312718912626338661250 : Int) = (556517798932062269799 : Int) * 1250875650505354645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G034082X - pinnedEdge 3) = N3.frac (556517798932062269799) (312718912626338661250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082P03U = N3.frac (556517798932062269799) (312718912626338661250) := rfl
  have hInt9 : (312718912626338661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312718912626338661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (556517798932062269799 : Int) * 312718912626338661250 = (556517798932062269799 : Int) * 312718912626338661250 := rfl
  have hBridge12 : (q11EdgeS000G034082X - pinnedEdge 3) = q11EdgeS000G034082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G034082P03LogArgument_exact : q11EdgeS000G034082P03U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082P03LogArgument := by
  have hBridge1 : q11EdgeS000G034082P03U = N3.frac (556517798932062269799) (312718912626338661250) := rfl
  have hInt2 : (312718912626338661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312718912626338661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97793118314199633771573238576442251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556517798932062269799 : Int) * (556517798932062269799 : Int) * (97793118314199633771573238576442251562500 : Int) = (309712060528187288843582839986863867500401 : Int) * 312718912626338661250 * 312718912626338661250 := rfl
  have hBridge6 : (q11EdgeS000G034082P03U * q11EdgeS000G034082P03U) = N3.frac (309712060528187288843582839986863867500401) (97793118314199633771573238576442251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P03U ^ 2) = (q11EdgeS000G034082P03U * q11EdgeS000G034082P03U) := pow_two q11EdgeS000G034082P03U
  have hBridge8 : (q11EdgeS000G034082P03U ^ 2) = N3.frac (309712060528187288843582839986863867500401) (97793118314199633771573238576442251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt10 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62587595721087765613806872688923041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15152555585000000 : Int) * (15152555585000000 : Int) * (62587595721087765613806872688923041 : Int) = (229599940756514692225000000000000 : Int) * 250175130101070929 * 250175130101070929 := rfl
  have hBridge14 : (q11EdgeS000G034082Y * q11EdgeS000G034082Y) = N3.frac (229599940756514692225000000000000) (62587595721087765613806872688923041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G034082Y ^ 2) = (q11EdgeS000G034082Y * q11EdgeS000G034082Y) := pow_two q11EdgeS000G034082Y
  have hBridge16 : (q11EdgeS000G034082Y ^ 2) = N3.frac (229599940756514692225000000000000) (62587595721087765613806872688923041) := hBridge15.trans hBridge14
  have hInt17 : (97793118314199633771573238576442251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62587595721087765613806872688923041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97793118314199633771573238576442251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309712060528187288843582839986863867500401 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 97793118314199633771573238576442251562500) * (97793118314199633771573238576442251562500 : Int) = (310070810435619343050184402486863867500401 : Int) * 97793118314199633771573238576442251562500 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082P03U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (310070810435619343050184402486863867500401) (97793118314199633771573238576442251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082P03LogArgument = N3.frac (310070810435619343050184402486863867500401) (97793118314199633771573238576442251562500) := rfl
  have hInt23 : (97793118314199633771573238576442251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97793118314199633771573238576442251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310070810435619343050184402486863867500401 : Int) * 97793118314199633771573238576442251562500 = (310070810435619343050184402486863867500401 : Int) * 97793118314199633771573238576442251562500 := rfl
  have hBridge26 : ((q11EdgeS000G034082P03U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082P03AtanArgument_exact : q11EdgeS000G034082P03U / q11EdgeS000G034082Y = q11EdgeS000G034082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G034082P03U = N3.frac (556517798932062269799) (312718912626338661250) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (312718912626338661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18940694481250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (556517798932062269799 : Int) * 250175130101070929 * (18940694481250000000 : Int) = (556517798932062269799 : Int) * 312718912626338661250 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082P03U / q11EdgeS000G034082Y) = N3.frac (556517798932062269799) (18940694481250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082P03AtanArgument = N3.frac (556517798932062269799) (18940694481250000000) := rfl
  have hInt10 : (18940694481250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (18940694481250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (556517798932062269799 : Int) * 18940694481250000000 = (556517798932062269799 : Int) * 18940694481250000000 := rfl
  have hBridge13 : (q11EdgeS000G034082P03U / q11EdgeS000G034082Y) = q11EdgeS000G034082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082P03LogK : Int := 2
def q11EdgeS000G034082P03LogDown : Rat := ((871550236317 : Rat) / 1099511627776)
def q11EdgeS000G034082P03LogUp : Rat := ((435775118159 : Rat) / 549755813888)
def q11EdgeS000G034082P03LogY : Rat := ((-227961391459 : Rat) / 1971061864093)
theorem q11EdgeS000G034082P03LogK_exact : logRed q11EdgeS000G034082P03LogArgument = q11EdgeS000G034082P03LogK := by
  have hBridge1 : q11EdgeS000G034082P03LogArgument = N3.frac (310070810435619343050184402486863867500401) (97793118314199633771573238576442251562500) := rfl
  have hInt2 : (97793118314199633771573238576442251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-38937925560646127211555096400301970402899 : Int) * 310070810435619343050184402486863867500401 + (123459752009137835992868310153404272986729 : Int) * 97793118314199633771573238576442251562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082P03LogArgument.num = (310070810435619343050184402486863867500401 : Int) ∧ q11EdgeS000G034082P03LogArgument.den = (97793118314199633771573238576442251562500 : Nat) := N3.canonical hInt2 (-38937925560646127211555096400301970402899) (123459752009137835992868310153404272986729) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 310070810435619343050184402486863867500401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (310070810435619343050184402486863867500401 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 310070810435619343050184402486863867500401 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97793118314199633771573238576442251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97793118314199633771573238576442251562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97793118314199633771573238576442251562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97793118314199633771573238576442251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195586236628399267543146477152884503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310070810435619343050184402486863867500401 : Int) * 1 * (195586236628399267543146477152884503125000 : Int) = (310070810435619343050184402486863867500401 : Int) * 97793118314199633771573238576442251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G034082P03LogArgument / pow2z (1 : Int)) = N3.frac (310070810435619343050184402486863867500401) (195586236628399267543146477152884503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195586236628399267543146477152884503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195586236628399267543146477152884503124999 rfl
  have hInt41 : (4 : Int) * 195586236628399267543146477152884503125000 < (310070810435619343050184402486863867500401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147867484793260958977967298849053590001202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G034082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G034082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 310070810435619343050184402486863867500401 : Int) - (Nat.log2 97793118314199633771573238576442251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G034082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G034082P03LogDown_exact : rdn (q11EdgeS000G034082P03LogArgument / pow2z q11EdgeS000G034082P03LogK) = q11EdgeS000G034082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G034082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P03LogArgument = N3.frac (310070810435619343050184402486863867500401) (97793118314199633771573238576442251562500) := rfl
  have hInt10 : (97793118314199633771573238576442251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310070810435619343050184402486863867500401 : Int) * 1 * (391172473256798535086292954305769006250000 : Int) = (310070810435619343050184402486863867500401 : Int) * 97793118314199633771573238576442251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P03LogArgument / pow2z q11EdgeS000G034082P03LogK) = N3.frac (310070810435619343050184402486863867500401) (391172473256798535086292954305769006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391172473256798535086292954305769006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871550236317 : Int) * 391172473256798535086292954305769006250000 ≤ (310070810435619343050184402486863867500401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223225646501964922612573339082937861488176 rfl
  have hInt18 : (310070810435619343050184402486863867500401 : Int) * 1099511627776 < ((871550236317 : Int)+1) * 391172473256798535086292954305769006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167946826754833612473719615222831144761823 rfl
  have hBridge19 : (rdn (q11EdgeS000G034082P03LogArgument / pow2z q11EdgeS000G034082P03LogK)) = N3.frac (871550236317) 1099511627776 := root129_rdn_cert (871550236317 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P03LogDown = N3.frac (871550236317) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871550236317 : Int) * 1099511627776 = (871550236317 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G034082P03LogArgument / pow2z q11EdgeS000G034082P03LogK)) = q11EdgeS000G034082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P03LogUp_exact : rup (q11EdgeS000G034082P03LogArgument / pow2z q11EdgeS000G034082P03LogK) = q11EdgeS000G034082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G034082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P03LogArgument = N3.frac (310070810435619343050184402486863867500401) (97793118314199633771573238576442251562500) := rfl
  have hInt10 : (97793118314199633771573238576442251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310070810435619343050184402486863867500401 : Int) * 1 * (391172473256798535086292954305769006250000 : Int) = (310070810435619343050184402486863867500401 : Int) * 97793118314199633771573238576442251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P03LogArgument / pow2z q11EdgeS000G034082P03LogK) = N3.frac (310070810435619343050184402486863867500401) (391172473256798535086292954305769006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391172473256798535086292954305769006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871550236318 : Int)-1) * 391172473256798535086292954305769006250000 < (310070810435619343050184402486863867500401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223225646501964922612573339082937861488175 rfl
  have hInt18 : (310070810435619343050184402486863867500401 : Int) * 1099511627776 ≤ (871550236318 : Int) * 391172473256798535086292954305769006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167946826754833612473719615222831144761824 rfl
  have hBridge19 : (rup (q11EdgeS000G034082P03LogArgument / pow2z q11EdgeS000G034082P03LogK)) = N3.frac (871550236318) 1099511627776 := root129_rup_cert (871550236318 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P03LogUp = N3.frac (435775118159) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871550236318 : Int) * 549755813888 = (435775118159 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G034082P03LogArgument / pow2z q11EdgeS000G034082P03LogK)) = q11EdgeS000G034082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P03LogY_exact : logCoordinate q11EdgeS000G034082P03LogDown = q11EdgeS000G034082P03LogY := by
  have hBridge1 : q11EdgeS000G034082P03LogDown = N3.frac (871550236317) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((871550236317 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227961391459 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082P03LogDown - (1 : Rat)) = N3.frac (-227961391459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((871550236317 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971061864093 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082P03LogDown + (1 : Rat)) = N3.frac (1971061864093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227961391459 : Int) * 1099511627776 * (1971061864093 : Int) = (-227961391459 : Int) * 1099511627776 * (1971061864093 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082P03LogDown - (1 : Rat)) / (q11EdgeS000G034082P03LogDown + (1 : Rat))) = N3.frac (-227961391459) (1971061864093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082P03LogDown = ((q11EdgeS000G034082P03LogDown - (1 : Rat)) / (q11EdgeS000G034082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082P03LogDown = N3.frac (-227961391459) (1971061864093) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082P03LogY = N3.frac (-227961391459) (1971061864093) := rfl
  have hInt23 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227961391459 : Int) * 1971061864093 = (-227961391459 : Int) * 1971061864093 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082P03LogDown = q11EdgeS000G034082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082P03LogH0 : Rat := ((440104110118605097373579356382790386129969982719921027822318350795214516745976162557773455620634452363805158387268377713251156 : Rat) / 438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255)
def q11EdgeS000G034082P03LogH1 : Rat := ((37895784056216942883816425101893969623466762081604849471451995577707904230405841871970097212135627621 : Rat) / 112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495)
def q11EdgeS000G034082P03LogH2 : Rat := ((5861511057224971403764610020198158475992273859061188231672441038024030575776 : Rat) / 29027305983670798317052167308803383493852063670308461459957426612830684247255)
def q11EdgeS000G034082P03LogH3 : Rat := ((215715788700100095950031438684395684091152638401065 : Rat) / 1494294561864585233813688986785629854066031995122899)
def q11EdgeS000G034082P03LogH4 : Rat := ((43203631156862802973177268 : Rat) / 384623402336095428268552251)
def q11EdgeS000G034082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P03LogP1 : Rat := ((51966395995923438148681 : Rat) / 3885084872081772002712649)
def q11EdgeS000G034082P03LogP2 : Rat := ((2700506312805127545048345803879629392662039761 : Rat) / 15093884463278638725390797846319493475414464597201)
def q11EdgeS000G034082P03LogP3 : Rat := ((140335580440722347822462659928228951210693005098289383598203051705241 : Rat) / 58641022189233935994044782442027037361317300344057497898903892147132695449)
def q11EdgeS000G034082P03LogP4 : Rat := ((7292734345500345379384474740866882627988782008351368627367678598161935095334807269144937121 : Rat) / 227825348190804279825010213970758737057591661504270019340077579941941229952112226429282987177034401)
def q11EdgeS000G034082P03LogP5 : Rat := ((378977120891342483497193306898748324165271037570772300082236449422178591574639954329270803143740372423880394087401 : Rat) / 885120813732856012051270640057565593784126172227822318206348960148179898359879020754216967756408944487290194921367190838249)
def q11EdgeS000G034082P03LogP6 : Rat := ((19694075137634452795490256688885293765197266982890605325659412364199058236287625757009038719814259320391908157907362582069237277946868081 : Rat) / 3438769483398226843356226444134479928572060329678009841735786082996624152281834862328066452027277466930341908139004563356431486761605086088185311601)
theorem q11EdgeS000G034082P03LogH6_exact : hsum (q11EdgeS000G034082P03LogY ^ 2) 6 0 = q11EdgeS000G034082P03LogH6 := by
  have hBridge1 : q11EdgeS000G034082P03LogY = N3.frac (-227961391459) (1971061864093) := rfl
  have hInt2 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227961391459 : Int) * (-227961391459 : Int) * (3885084872081772002712649 : Int) = (51966395995923438148681 : Int) * 1971061864093 * 1971061864093 := rfl
  have hBridge6 : (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) = N3.frac (51966395995923438148681) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P03LogY ^ 2) = (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) := pow_two q11EdgeS000G034082P03LogY
  have hBridge8 : (q11EdgeS000G034082P03LogY ^ 2) = N3.frac (51966395995923438148681) (3885084872081772002712649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082P03LogH5_exact : hsum (q11EdgeS000G034082P03LogY ^ 2) 5 1 = q11EdgeS000G034082P03LogH5 := by
  have hBridge1 : q11EdgeS000G034082P03LogY = N3.frac (-227961391459) (1971061864093) := rfl
  have hInt2 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227961391459 : Int) * (-227961391459 : Int) * (3885084872081772002712649 : Int) = (51966395995923438148681 : Int) * 1971061864093 * 1971061864093 := rfl
  have hBridge6 : (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) = N3.frac (51966395995923438148681) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P03LogY ^ 2) = (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) := pow_two q11EdgeS000G034082P03LogY
  have hBridge8 : (q11EdgeS000G034082P03LogY ^ 2) = N3.frac (51966395995923438148681) (3885084872081772002712649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51966395995923438148681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3885084872081772002712649 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH6)) = q11EdgeS000G034082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P03LogY ^ 2) 5 0 q11EdgeS000G034082P03LogH6 q11EdgeS000G034082P03LogH5 q11EdgeS000G034082P03LogH6_exact hBridge32
theorem q11EdgeS000G034082P03LogH4_exact : hsum (q11EdgeS000G034082P03LogY ^ 2) 4 2 = q11EdgeS000G034082P03LogH4 := by
  have hBridge1 : q11EdgeS000G034082P03LogY = N3.frac (-227961391459) (1971061864093) := rfl
  have hInt2 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227961391459 : Int) * (-227961391459 : Int) * (3885084872081772002712649 : Int) = (51966395995923438148681 : Int) * 1971061864093 * 1971061864093 := rfl
  have hBridge6 : (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) = N3.frac (51966395995923438148681) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P03LogY ^ 2) = (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) := pow_two q11EdgeS000G034082P03LogY
  have hBridge8 : (q11EdgeS000G034082P03LogY ^ 2) = N3.frac (51966395995923438148681) (3885084872081772002712649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P03LogH4 = N3.frac (43203631156862802973177268) (384623402336095428268552251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42735933592899492029839139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51966395995923438148681 : Int) * (1 : Int) * (42735933592899492029839139 : Int) = (51966395995923438148681 : Int) * 3885084872081772002712649 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH5) = N3.frac (51966395995923438148681) (42735933592899492029839139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42735933592899492029839139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384623402336095428268552251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42735933592899492029839139 + (51966395995923438148681 : Int) * 9) * (384623402336095428268552251 : Int) = (43203631156862802973177268 : Int) * 9 * 42735933592899492029839139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH5)) = N3.frac (43203631156862802973177268) (384623402336095428268552251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384623402336095428268552251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384623402336095428268552251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43203631156862802973177268 : Int) * 384623402336095428268552251 = (43203631156862802973177268 : Int) * 384623402336095428268552251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH5)) = q11EdgeS000G034082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P03LogY ^ 2) 4 1 q11EdgeS000G034082P03LogH5 q11EdgeS000G034082P03LogH4 q11EdgeS000G034082P03LogH5_exact hBridge32
theorem q11EdgeS000G034082P03LogH3_exact : hsum (q11EdgeS000G034082P03LogY ^ 2) 3 3 = q11EdgeS000G034082P03LogH3 := by
  have hBridge1 : q11EdgeS000G034082P03LogY = N3.frac (-227961391459) (1971061864093) := rfl
  have hInt2 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227961391459 : Int) * (-227961391459 : Int) * (3885084872081772002712649 : Int) = (51966395995923438148681 : Int) * 1971061864093 * 1971061864093 := rfl
  have hBridge6 : (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) = N3.frac (51966395995923438148681) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P03LogY ^ 2) = (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) := pow_two q11EdgeS000G034082P03LogY
  have hBridge8 : (q11EdgeS000G034082P03LogY ^ 2) = N3.frac (51966395995923438148681) (3885084872081772002712649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P03LogH3 = N3.frac (215715788700100095950031438684395684091152638401065) (1494294561864585233813688986785629854066031995122899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P03LogH4 = N3.frac (43203631156862802973177268) (384623402336095428268552251) := rfl
  have hInt19 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384623402336095428268552251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1494294561864585233813688986785629854066031995122899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51966395995923438148681 : Int) * (43203631156862802973177268 : Int) * (1494294561864585233813688986785629854066031995122899 : Int) = (2245137005159348262361583429305704938862353383508 : Int) * 3885084872081772002712649 * 384623402336095428268552251 := rfl
  have hBridge23 : ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH4) = N3.frac (2245137005159348262361583429305704938862353383508) (1494294561864585233813688986785629854066031995122899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1494294561864585233813688986785629854066031995122899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1494294561864585233813688986785629854066031995122899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1494294561864585233813688986785629854066031995122899 + (2245137005159348262361583429305704938862353383508 : Int) * 7) * (1494294561864585233813688986785629854066031995122899 : Int) = (215715788700100095950031438684395684091152638401065 : Int) * 7 * 1494294561864585233813688986785629854066031995122899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH4)) = N3.frac (215715788700100095950031438684395684091152638401065) (1494294561864585233813688986785629854066031995122899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1494294561864585233813688986785629854066031995122899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1494294561864585233813688986785629854066031995122899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (215715788700100095950031438684395684091152638401065 : Int) * 1494294561864585233813688986785629854066031995122899 = (215715788700100095950031438684395684091152638401065 : Int) * 1494294561864585233813688986785629854066031995122899 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH4)) = q11EdgeS000G034082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P03LogY ^ 2) 3 2 q11EdgeS000G034082P03LogH4 q11EdgeS000G034082P03LogH3 q11EdgeS000G034082P03LogH4_exact hBridge32
theorem q11EdgeS000G034082P03LogH2_exact : hsum (q11EdgeS000G034082P03LogY ^ 2) 2 4 = q11EdgeS000G034082P03LogH2 := by
  have hBridge1 : q11EdgeS000G034082P03LogY = N3.frac (-227961391459) (1971061864093) := rfl
  have hInt2 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227961391459 : Int) * (-227961391459 : Int) * (3885084872081772002712649 : Int) = (51966395995923438148681 : Int) * 1971061864093 * 1971061864093 := rfl
  have hBridge6 : (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) = N3.frac (51966395995923438148681) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P03LogY ^ 2) = (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) := pow_two q11EdgeS000G034082P03LogY
  have hBridge8 : (q11EdgeS000G034082P03LogY ^ 2) = N3.frac (51966395995923438148681) (3885084872081772002712649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P03LogH2 = N3.frac (5861511057224971403764610020198158475992273859061188231672441038024030575776) (29027305983670798317052167308803383493852063670308461459957426612830684247255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P03LogH3 = N3.frac (215715788700100095950031438684395684091152638401065) (1494294561864585233813688986785629854066031995122899) := rfl
  have hInt19 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1494294561864585233813688986785629854066031995122899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5805461196734159663410433461760676698770412734061692291991485322566136849451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51966395995923438148681 : Int) * (215715788700100095950031438684395684091152638401065 : Int) * (5805461196734159663410433461760676698770412734061692291991485322566136849451 : Int) = (11209972098162348070835311687496355444372224999899187936191143091578745265 : Int) * 3885084872081772002712649 * 1494294561864585233813688986785629854066031995122899 := rfl
  have hBridge23 : ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH3) = N3.frac (11209972098162348070835311687496355444372224999899187936191143091578745265) (5805461196734159663410433461760676698770412734061692291991485322566136849451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5805461196734159663410433461760676698770412734061692291991485322566136849451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29027305983670798317052167308803383493852063670308461459957426612830684247255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5805461196734159663410433461760676698770412734061692291991485322566136849451 + (11209972098162348070835311687496355444372224999899187936191143091578745265 : Int) * 5) * (29027305983670798317052167308803383493852063670308461459957426612830684247255 : Int) = (5861511057224971403764610020198158475992273859061188231672441038024030575776 : Int) * 5 * 5805461196734159663410433461760676698770412734061692291991485322566136849451 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH3)) = N3.frac (5861511057224971403764610020198158475992273859061188231672441038024030575776) (29027305983670798317052167308803383493852063670308461459957426612830684247255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29027305983670798317052167308803383493852063670308461459957426612830684247255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29027305983670798317052167308803383493852063670308461459957426612830684247255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5861511057224971403764610020198158475992273859061188231672441038024030575776 : Int) * 29027305983670798317052167308803383493852063670308461459957426612830684247255 = (5861511057224971403764610020198158475992273859061188231672441038024030575776 : Int) * 29027305983670798317052167308803383493852063670308461459957426612830684247255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH3)) = q11EdgeS000G034082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P03LogY ^ 2) 2 3 q11EdgeS000G034082P03LogH3 q11EdgeS000G034082P03LogH2 q11EdgeS000G034082P03LogH3_exact hBridge32
theorem q11EdgeS000G034082P03LogH1_exact : hsum (q11EdgeS000G034082P03LogY ^ 2) 1 5 = q11EdgeS000G034082P03LogH1 := by
  have hBridge1 : q11EdgeS000G034082P03LogY = N3.frac (-227961391459) (1971061864093) := rfl
  have hInt2 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227961391459 : Int) * (-227961391459 : Int) * (3885084872081772002712649 : Int) = (51966395995923438148681 : Int) * 1971061864093 * 1971061864093 := rfl
  have hBridge6 : (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) = N3.frac (51966395995923438148681) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P03LogY ^ 2) = (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) := pow_two q11EdgeS000G034082P03LogY
  have hBridge8 : (q11EdgeS000G034082P03LogY ^ 2) = N3.frac (51966395995923438148681) (3885084872081772002712649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P03LogH1 = N3.frac (37895784056216942883816425101893969623466762081604849471451995577707904230405841871970097212135627621) (112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P03LogH2 = N3.frac (5861511057224971403764610020198158475992273859061188231672441038024030575776) (29027305983670798317052167308803383493852063670308461459957426612830684247255) := rfl
  have hInt19 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29027305983670798317052167308803383493852063670308461459957426612830684247255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51966395995923438148681 : Int) * (5861511057224971403764610020198158475992273859061188231672441038024030575776 : Int) * (112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495 : Int) = (304601604734236712689739796718778008964137933400296280339194887287601288307324511138404327924951456 : Int) * 3885084872081772002712649 * 29027305983670798317052167308803383493852063670308461459957426612830684247255 := rfl
  have hBridge23 : ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH2) = N3.frac (304601604734236712689739796718778008964137933400296280339194887287601288307324511138404327924951456) (112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495 + (304601604734236712689739796718778008964137933400296280339194887287601288307324511138404327924951456 : Int) * 3) * (112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495 : Int) = (37895784056216942883816425101893969623466762081604849471451995577707904230405841871970097212135627621 : Int) * 3 * 112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH2)) = N3.frac (37895784056216942883816425101893969623466762081604849471451995577707904230405841871970097212135627621) (112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37895784056216942883816425101893969623466762081604849471451995577707904230405841871970097212135627621 : Int) * 112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495 = (37895784056216942883816425101893969623466762081604849471451995577707904230405841871970097212135627621 : Int) * 112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH2)) = q11EdgeS000G034082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P03LogY ^ 2) 1 4 q11EdgeS000G034082P03LogH2 q11EdgeS000G034082P03LogH1 q11EdgeS000G034082P03LogH2_exact hBridge32
theorem q11EdgeS000G034082P03LogH0_exact : hsum (q11EdgeS000G034082P03LogY ^ 2) 0 6 = q11EdgeS000G034082P03LogH0 := by
  have hBridge1 : q11EdgeS000G034082P03LogY = N3.frac (-227961391459) (1971061864093) := rfl
  have hInt2 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227961391459 : Int) * (-227961391459 : Int) * (3885084872081772002712649 : Int) = (51966395995923438148681 : Int) * 1971061864093 * 1971061864093 := rfl
  have hBridge6 : (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) = N3.frac (51966395995923438148681) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P03LogY ^ 2) = (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) := pow_two q11EdgeS000G034082P03LogY
  have hBridge8 : (q11EdgeS000G034082P03LogY ^ 2) = N3.frac (51966395995923438148681) (3885084872081772002712649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P03LogH0 = N3.frac (440104110118605097373579356382790386129969982719921027822318350795214516745976162557773455620634452363805158387268377713251156) (438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P03LogH1 = N3.frac (37895784056216942883816425101893969623466762081604849471451995577707904230405841871970097212135627621) (112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495) := rfl
  have hInt19 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51966395995923438148681 : Int) * (37895784056216942883816425101893969623466762081604849471451995577707904230405841871970097212135627621 : Int) * (438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255 : Int) = (1969307320841371408200389554295417206827527467148980310175615521865467057836047284436056581212024842596511901191618248317901 : Int) * 3885084872081772002712649 * 112773547354448118513380055915525574843507872444613659573338402071260908826295552082495078652632028495 := rfl
  have hBridge23 : ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH1) = N3.frac (1969307320841371408200389554295417206827527467148980310175615521865467057836047284436056581212024842596511901191618248317901) (438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255 + (1969307320841371408200389554295417206827527467148980310175615521865467057836047284436056581212024842596511901191618248317901 : Int) * 1) * (438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255 : Int) = (440104110118605097373579356382790386129969982719921027822318350795214516745976162557773455620634452363805158387268377713251156 : Int) * 1 * 438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH1)) = N3.frac (440104110118605097373579356382790386129969982719921027822318350795214516745976162557773455620634452363805158387268377713251156) (438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (440104110118605097373579356382790386129969982719921027822318350795214516745976162557773455620634452363805158387268377713251156 : Int) * 438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255 = (440104110118605097373579356382790386129969982719921027822318350795214516745976162557773455620634452363805158387268377713251156 : Int) * 438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P03LogY ^ 2) * q11EdgeS000G034082P03LogH1)) = q11EdgeS000G034082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P03LogY ^ 2) 0 5 q11EdgeS000G034082P03LogH1 q11EdgeS000G034082P03LogH0 q11EdgeS000G034082P03LogH1_exact hBridge32
theorem q11EdgeS000G034082P03LogP0_exact : (q11EdgeS000G034082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P03LogP0 := by
  have hBridge1 : q11EdgeS000G034082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082P03LogP1_exact : (q11EdgeS000G034082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P03LogP1 := by
  have hBridge1 : q11EdgeS000G034082P03LogP1 = N3.frac (51966395995923438148681) (3885084872081772002712649) := rfl
  have hBridge2 : q11EdgeS000G034082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P03LogY = N3.frac (-227961391459) (1971061864093) := rfl
  have hInt4 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227961391459 : Int) * (-227961391459 : Int) * (3885084872081772002712649 : Int) = (51966395995923438148681 : Int) * 1971061864093 * 1971061864093 := rfl
  have hBridge8 : (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) = N3.frac (51966395995923438148681) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P03LogY ^ 2) = (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) := pow_two q11EdgeS000G034082P03LogY
  have hBridge10 : (q11EdgeS000G034082P03LogY ^ 2) = N3.frac (51966395995923438148681) (3885084872081772002712649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51966395995923438148681 : Int) * (3885084872081772002712649 : Int) = (51966395995923438148681 : Int) * 1 * 3885084872081772002712649 := rfl
  have hBridge15 : (q11EdgeS000G034082P03LogP0 * (q11EdgeS000G034082P03LogY ^ 2)) = N3.frac (51966395995923438148681) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51966395995923438148681 : Int) * 3885084872081772002712649 = (51966395995923438148681 : Int) * 3885084872081772002712649 := rfl
  have hBridge19 : (q11EdgeS000G034082P03LogP0 * (q11EdgeS000G034082P03LogY ^ 2)) = q11EdgeS000G034082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P03LogY ^ 2) 0 q11EdgeS000G034082P03LogP0 q11EdgeS000G034082P03LogP1 q11EdgeS000G034082P03LogP0_exact hBridge19
theorem q11EdgeS000G034082P03LogP2_exact : (q11EdgeS000G034082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P03LogP2 := by
  have hBridge1 : q11EdgeS000G034082P03LogP2 = N3.frac (2700506312805127545048345803879629392662039761) (15093884463278638725390797846319493475414464597201) := rfl
  have hBridge2 : q11EdgeS000G034082P03LogP1 = N3.frac (51966395995923438148681) (3885084872081772002712649) := rfl
  have hBridge3 : q11EdgeS000G034082P03LogY = N3.frac (-227961391459) (1971061864093) := rfl
  have hInt4 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227961391459 : Int) * (-227961391459 : Int) * (3885084872081772002712649 : Int) = (51966395995923438148681 : Int) * 1971061864093 * 1971061864093 := rfl
  have hBridge8 : (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) = N3.frac (51966395995923438148681) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P03LogY ^ 2) = (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) := pow_two q11EdgeS000G034082P03LogY
  have hBridge10 : (q11EdgeS000G034082P03LogY ^ 2) = N3.frac (51966395995923438148681) (3885084872081772002712649) := hBridge9.trans hBridge8
  have hInt11 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15093884463278638725390797846319493475414464597201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51966395995923438148681 : Int) * (51966395995923438148681 : Int) * (15093884463278638725390797846319493475414464597201 : Int) = (2700506312805127545048345803879629392662039761 : Int) * 3885084872081772002712649 * 3885084872081772002712649 := rfl
  have hBridge15 : (q11EdgeS000G034082P03LogP1 * (q11EdgeS000G034082P03LogY ^ 2)) = N3.frac (2700506312805127545048345803879629392662039761) (15093884463278638725390797846319493475414464597201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15093884463278638725390797846319493475414464597201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15093884463278638725390797846319493475414464597201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2700506312805127545048345803879629392662039761 : Int) * 15093884463278638725390797846319493475414464597201 = (2700506312805127545048345803879629392662039761 : Int) * 15093884463278638725390797846319493475414464597201 := rfl
  have hBridge19 : (q11EdgeS000G034082P03LogP1 * (q11EdgeS000G034082P03LogY ^ 2)) = q11EdgeS000G034082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P03LogY ^ 2) 1 q11EdgeS000G034082P03LogP1 q11EdgeS000G034082P03LogP2 q11EdgeS000G034082P03LogP1_exact hBridge19
theorem q11EdgeS000G034082P03LogP3_exact : (q11EdgeS000G034082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P03LogP3 := by
  have hBridge1 : q11EdgeS000G034082P03LogP3 = N3.frac (140335580440722347822462659928228951210693005098289383598203051705241) (58641022189233935994044782442027037361317300344057497898903892147132695449) := rfl
  have hBridge2 : q11EdgeS000G034082P03LogP2 = N3.frac (2700506312805127545048345803879629392662039761) (15093884463278638725390797846319493475414464597201) := rfl
  have hBridge3 : q11EdgeS000G034082P03LogY = N3.frac (-227961391459) (1971061864093) := rfl
  have hInt4 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227961391459 : Int) * (-227961391459 : Int) * (3885084872081772002712649 : Int) = (51966395995923438148681 : Int) * 1971061864093 * 1971061864093 := rfl
  have hBridge8 : (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) = N3.frac (51966395995923438148681) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P03LogY ^ 2) = (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) := pow_two q11EdgeS000G034082P03LogY
  have hBridge10 : (q11EdgeS000G034082P03LogY ^ 2) = N3.frac (51966395995923438148681) (3885084872081772002712649) := hBridge9.trans hBridge8
  have hInt11 : (15093884463278638725390797846319493475414464597201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58641022189233935994044782442027037361317300344057497898903892147132695449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2700506312805127545048345803879629392662039761 : Int) * (51966395995923438148681 : Int) * (58641022189233935994044782442027037361317300344057497898903892147132695449 : Int) = (140335580440722347822462659928228951210693005098289383598203051705241 : Int) * 15093884463278638725390797846319493475414464597201 * 3885084872081772002712649 := rfl
  have hBridge15 : (q11EdgeS000G034082P03LogP2 * (q11EdgeS000G034082P03LogY ^ 2)) = N3.frac (140335580440722347822462659928228951210693005098289383598203051705241) (58641022189233935994044782442027037361317300344057497898903892147132695449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58641022189233935994044782442027037361317300344057497898903892147132695449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58641022189233935994044782442027037361317300344057497898903892147132695449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140335580440722347822462659928228951210693005098289383598203051705241 : Int) * 58641022189233935994044782442027037361317300344057497898903892147132695449 = (140335580440722347822462659928228951210693005098289383598203051705241 : Int) * 58641022189233935994044782442027037361317300344057497898903892147132695449 := rfl
  have hBridge19 : (q11EdgeS000G034082P03LogP2 * (q11EdgeS000G034082P03LogY ^ 2)) = q11EdgeS000G034082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P03LogY ^ 2) 2 q11EdgeS000G034082P03LogP2 q11EdgeS000G034082P03LogP3 q11EdgeS000G034082P03LogP2_exact hBridge19
theorem q11EdgeS000G034082P03LogP4_exact : (q11EdgeS000G034082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P03LogP4 := by
  have hBridge1 : q11EdgeS000G034082P03LogP4 = N3.frac (7292734345500345379384474740866882627988782008351368627367678598161935095334807269144937121) (227825348190804279825010213970758737057591661504270019340077579941941229952112226429282987177034401) := rfl
  have hBridge2 : q11EdgeS000G034082P03LogP3 = N3.frac (140335580440722347822462659928228951210693005098289383598203051705241) (58641022189233935994044782442027037361317300344057497898903892147132695449) := rfl
  have hBridge3 : q11EdgeS000G034082P03LogY = N3.frac (-227961391459) (1971061864093) := rfl
  have hInt4 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227961391459 : Int) * (-227961391459 : Int) * (3885084872081772002712649 : Int) = (51966395995923438148681 : Int) * 1971061864093 * 1971061864093 := rfl
  have hBridge8 : (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) = N3.frac (51966395995923438148681) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P03LogY ^ 2) = (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) := pow_two q11EdgeS000G034082P03LogY
  have hBridge10 : (q11EdgeS000G034082P03LogY ^ 2) = N3.frac (51966395995923438148681) (3885084872081772002712649) := hBridge9.trans hBridge8
  have hInt11 : (58641022189233935994044782442027037361317300344057497898903892147132695449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (227825348190804279825010213970758737057591661504270019340077579941941229952112226429282987177034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140335580440722347822462659928228951210693005098289383598203051705241 : Int) * (51966395995923438148681 : Int) * (227825348190804279825010213970758737057591661504270019340077579941941229952112226429282987177034401 : Int) = (7292734345500345379384474740866882627988782008351368627367678598161935095334807269144937121 : Int) * 58641022189233935994044782442027037361317300344057497898903892147132695449 * 3885084872081772002712649 := rfl
  have hBridge15 : (q11EdgeS000G034082P03LogP3 * (q11EdgeS000G034082P03LogY ^ 2)) = N3.frac (7292734345500345379384474740866882627988782008351368627367678598161935095334807269144937121) (227825348190804279825010213970758737057591661504270019340077579941941229952112226429282987177034401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227825348190804279825010213970758737057591661504270019340077579941941229952112226429282987177034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (227825348190804279825010213970758737057591661504270019340077579941941229952112226429282987177034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7292734345500345379384474740866882627988782008351368627367678598161935095334807269144937121 : Int) * 227825348190804279825010213970758737057591661504270019340077579941941229952112226429282987177034401 = (7292734345500345379384474740866882627988782008351368627367678598161935095334807269144937121 : Int) * 227825348190804279825010213970758737057591661504270019340077579941941229952112226429282987177034401 := rfl
  have hBridge19 : (q11EdgeS000G034082P03LogP3 * (q11EdgeS000G034082P03LogY ^ 2)) = q11EdgeS000G034082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P03LogY ^ 2) 3 q11EdgeS000G034082P03LogP3 q11EdgeS000G034082P03LogP4 q11EdgeS000G034082P03LogP3_exact hBridge19
theorem q11EdgeS000G034082P03LogP5_exact : (q11EdgeS000G034082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P03LogP5 := by
  have hBridge1 : q11EdgeS000G034082P03LogP5 = N3.frac (378977120891342483497193306898748324165271037570772300082236449422178591574639954329270803143740372423880394087401) (885120813732856012051270640057565593784126172227822318206348960148179898359879020754216967756408944487290194921367190838249) := rfl
  have hBridge2 : q11EdgeS000G034082P03LogP4 = N3.frac (7292734345500345379384474740866882627988782008351368627367678598161935095334807269144937121) (227825348190804279825010213970758737057591661504270019340077579941941229952112226429282987177034401) := rfl
  have hBridge3 : q11EdgeS000G034082P03LogY = N3.frac (-227961391459) (1971061864093) := rfl
  have hInt4 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227961391459 : Int) * (-227961391459 : Int) * (3885084872081772002712649 : Int) = (51966395995923438148681 : Int) * 1971061864093 * 1971061864093 := rfl
  have hBridge8 : (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) = N3.frac (51966395995923438148681) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P03LogY ^ 2) = (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) := pow_two q11EdgeS000G034082P03LogY
  have hBridge10 : (q11EdgeS000G034082P03LogY ^ 2) = N3.frac (51966395995923438148681) (3885084872081772002712649) := hBridge9.trans hBridge8
  have hInt11 : (227825348190804279825010213970758737057591661504270019340077579941941229952112226429282987177034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (885120813732856012051270640057565593784126172227822318206348960148179898359879020754216967756408944487290194921367190838249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7292734345500345379384474740866882627988782008351368627367678598161935095334807269144937121 : Int) * (51966395995923438148681 : Int) * (885120813732856012051270640057565593784126172227822318206348960148179898359879020754216967756408944487290194921367190838249 : Int) = (378977120891342483497193306898748324165271037570772300082236449422178591574639954329270803143740372423880394087401 : Int) * 227825348190804279825010213970758737057591661504270019340077579941941229952112226429282987177034401 * 3885084872081772002712649 := rfl
  have hBridge15 : (q11EdgeS000G034082P03LogP4 * (q11EdgeS000G034082P03LogY ^ 2)) = N3.frac (378977120891342483497193306898748324165271037570772300082236449422178591574639954329270803143740372423880394087401) (885120813732856012051270640057565593784126172227822318206348960148179898359879020754216967756408944487290194921367190838249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (885120813732856012051270640057565593784126172227822318206348960148179898359879020754216967756408944487290194921367190838249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (885120813732856012051270640057565593784126172227822318206348960148179898359879020754216967756408944487290194921367190838249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (378977120891342483497193306898748324165271037570772300082236449422178591574639954329270803143740372423880394087401 : Int) * 885120813732856012051270640057565593784126172227822318206348960148179898359879020754216967756408944487290194921367190838249 = (378977120891342483497193306898748324165271037570772300082236449422178591574639954329270803143740372423880394087401 : Int) * 885120813732856012051270640057565593784126172227822318206348960148179898359879020754216967756408944487290194921367190838249 := rfl
  have hBridge19 : (q11EdgeS000G034082P03LogP4 * (q11EdgeS000G034082P03LogY ^ 2)) = q11EdgeS000G034082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P03LogY ^ 2) 4 q11EdgeS000G034082P03LogP4 q11EdgeS000G034082P03LogP5 q11EdgeS000G034082P03LogP4_exact hBridge19
theorem q11EdgeS000G034082P03LogP6_exact : (q11EdgeS000G034082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P03LogP6 := by
  have hBridge1 : q11EdgeS000G034082P03LogP6 = N3.frac (19694075137634452795490256688885293765197266982890605325659412364199058236287625757009038719814259320391908157907362582069237277946868081) (3438769483398226843356226444134479928572060329678009841735786082996624152281834862328066452027277466930341908139004563356431486761605086088185311601) := rfl
  have hBridge2 : q11EdgeS000G034082P03LogP5 = N3.frac (378977120891342483497193306898748324165271037570772300082236449422178591574639954329270803143740372423880394087401) (885120813732856012051270640057565593784126172227822318206348960148179898359879020754216967756408944487290194921367190838249) := rfl
  have hBridge3 : q11EdgeS000G034082P03LogY = N3.frac (-227961391459) (1971061864093) := rfl
  have hInt4 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227961391459 : Int) * (-227961391459 : Int) * (3885084872081772002712649 : Int) = (51966395995923438148681 : Int) * 1971061864093 * 1971061864093 := rfl
  have hBridge8 : (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) = N3.frac (51966395995923438148681) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P03LogY ^ 2) = (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) := pow_two q11EdgeS000G034082P03LogY
  have hBridge10 : (q11EdgeS000G034082P03LogY ^ 2) = N3.frac (51966395995923438148681) (3885084872081772002712649) := hBridge9.trans hBridge8
  have hInt11 : (885120813732856012051270640057565593784126172227822318206348960148179898359879020754216967756408944487290194921367190838249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3438769483398226843356226444134479928572060329678009841735786082996624152281834862328066452027277466930341908139004563356431486761605086088185311601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (378977120891342483497193306898748324165271037570772300082236449422178591574639954329270803143740372423880394087401 : Int) * (51966395995923438148681 : Int) * (3438769483398226843356226444134479928572060329678009841735786082996624152281834862328066452027277466930341908139004563356431486761605086088185311601 : Int) = (19694075137634452795490256688885293765197266982890605325659412364199058236287625757009038719814259320391908157907362582069237277946868081 : Int) * 885120813732856012051270640057565593784126172227822318206348960148179898359879020754216967756408944487290194921367190838249 * 3885084872081772002712649 := rfl
  have hBridge15 : (q11EdgeS000G034082P03LogP5 * (q11EdgeS000G034082P03LogY ^ 2)) = N3.frac (19694075137634452795490256688885293765197266982890605325659412364199058236287625757009038719814259320391908157907362582069237277946868081) (3438769483398226843356226444134479928572060329678009841735786082996624152281834862328066452027277466930341908139004563356431486761605086088185311601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3438769483398226843356226444134479928572060329678009841735786082996624152281834862328066452027277466930341908139004563356431486761605086088185311601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3438769483398226843356226444134479928572060329678009841735786082996624152281834862328066452027277466930341908139004563356431486761605086088185311601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19694075137634452795490256688885293765197266982890605325659412364199058236287625757009038719814259320391908157907362582069237277946868081 : Int) * 3438769483398226843356226444134479928572060329678009841735786082996624152281834862328066452027277466930341908139004563356431486761605086088185311601 = (19694075137634452795490256688885293765197266982890605325659412364199058236287625757009038719814259320391908157907362582069237277946868081 : Int) * 3438769483398226843356226444134479928572060329678009841735786082996624152281834862328066452027277466930341908139004563356431486761605086088185311601 := rfl
  have hBridge19 : (q11EdgeS000G034082P03LogP5 * (q11EdgeS000G034082P03LogY ^ 2)) = q11EdgeS000G034082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P03LogY ^ 2) 5 q11EdgeS000G034082P03LogP5 q11EdgeS000G034082P03LogP6 q11EdgeS000G034082P03LogP5_exact hBridge19
def q11EdgeS000G034082P03LogPositive : QI := ⟨((1268777575311 : Rat) / 1099511627776), ((317194393829 : Rat) / 274877906944)⟩
theorem q11EdgeS000G034082P03LogPositive_exact : logPos q11EdgeS000G034082P03LogArgument q11EdgeS000G034082P03LogK = q11EdgeS000G034082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082P03LogArgument q11EdgeS000G034082P03LogK q11EdgeS000G034082P03LogDown q11EdgeS000G034082P03LogUp q11EdgeS000G034082P03LogY q11EdgeS000G034082P03LogH0 q11EdgeS000G034082P03LogP6 q11EdgeS000G034082P03LogPositive
    q11EdgeS000G034082P03LogDown_exact q11EdgeS000G034082P03LogUp_exact q11EdgeS000G034082P03LogY_exact q11EdgeS000G034082P03LogH0_exact q11EdgeS000G034082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P03LogDown = N3.frac (871550236317) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G034082P03LogUp = N3.frac (435775118159) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G034082P03LogY = N3.frac (-227961391459) (1971061864093) := rfl
  have hBridge7 : q11EdgeS000G034082P03LogH0 = N3.frac (440104110118605097373579356382790386129969982719921027822318350795214516745976162557773455620634452363805158387268377713251156) (438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255) := rfl
  have hBridge8 : q11EdgeS000G034082P03LogP6 = N3.frac (19694075137634452795490256688885293765197266982890605325659412364199058236287625757009038719814259320391908157907362582069237277946868081) (3438769483398226843356226444134479928572060329678009841735786082996624152281834862328066452027277466930341908139004563356431486761605086088185311601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (871550236317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871550236316 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971061864093 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971061864092 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227961391459 : Int) * 1 < (0 : Int) * 1971061864093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227961391458 rfl
  have hBridge16 : q11EdgeS000G034082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G034082P03LogY) = N3.frac (227961391459) (1971061864093) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227961391459) (1971061864093))
  have hInt18 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (863590801126579121393097092338147705675321272697917711474888422840575201781355535924836313971976157584024700035235911681236122866126112715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227961391459 : Int) * (440104110118605097373579356382790386129969982719921027822318350795214516745976162557773455620634452363805158387268377713251156 : Int) * (863590801126579121393097092338147705675321272697917711474888422840575201781355535924836313971976157584024700035235911681236122866126112715 : Int) = (-100326745329462179521411336424378549463315851282735382980969143862547180395808982855915213420174614193247475593923583773582318024500276604 : Int) * 1971061864093 * 438134802797763725965378966828494968923142455252772047512142735273349049688140115273337399039422427521208646486076759464933255 := rfl
  have hBridge22 : (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogH0) = N3.frac (-100326745329462179521411336424378549463315851282735382980969143862547180395808982855915213420174614193247475593923583773582318024500276604) (863590801126579121393097092338147705675321272697917711474888422840575201781355535924836313971976157584024700035235911681236122866126112715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (863590801126579121393097092338147705675321272697917711474888422840575201781355535924836313971976157584024700035235911681236122866126112715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (863590801126579121393097092338147705675321272697917711474888422840575201781355535924836313971976157584024700035235911681236122866126112715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-100326745329462179521411336424378549463315851282735382980969143862547180395808982855915213420174614193247475593923583773582318024500276604 : Int) * (863590801126579121393097092338147705675321272697917711474888422840575201781355535924836313971976157584024700035235911681236122866126112715 : Int) = (-200653490658924359042822672848757098926631702565470765961938287725094360791617965711830426840349228386494951187847167547164636049000553208 : Int) * 1 * 863590801126579121393097092338147705675321272697917711474888422840575201781355535924836313971976157584024700035235911681236122866126112715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogH0)) = N3.frac (-200653490658924359042822672848757098926631702565470765961938287725094360791617965711830426840349228386494951187847167547164636049000553208) (863590801126579121393097092338147705675321272697917711474888422840575201781355535924836313971976157584024700035235911681236122866126112715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3438769483398226843356226444134479928572060329678009841735786082996624152281834862328066452027277466930341908139004563356431486761605086088185311601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6778027388133031618116594807413928933986338725092794209122138427538012813022739323242752682645262282851454884038304903210761367076768772885688281667889118242893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227961391459 : Int) * (19694075137634452795490256688885293765197266982890605325659412364199058236287625757009038719814259320391908157907362582069237277946868081 : Int) * (6778027388133031618116594807413928933986338725092794209122138427538012813022739323242752682645262282851454884038304903210761367076768772885688281667889118242893 : Int) = (4489488771873246796958011274875373626356346209043661136016115479263086191601501574111228688608866588705999076880695867829334413359601582415873120179 : Int) * 1971061864093 * 3438769483398226843356226444134479928572060329678009841735786082996624152281834862328066452027277466930341908139004563356431486761605086088185311601 := rfl
  have hBridge32 : ((-q11EdgeS000G034082P03LogY) * q11EdgeS000G034082P03LogP6) = N3.frac (4489488771873246796958011274875373626356346209043661136016115479263086191601501574111228688608866588705999076880695867829334413359601582415873120179) (6778027388133031618116594807413928933986338725092794209122138427538012813022739323242752682645262282851454884038304903210761367076768772885688281667889118242893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971061864093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227961391459 : Int) * (-227961391459 : Int) * (3885084872081772002712649 : Int) = (51966395995923438148681 : Int) * 1971061864093 * 1971061864093 := rfl
  have hBridge37 : (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) = N3.frac (51966395995923438148681) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G034082P03LogY ^ 2) = (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogY) := pow_two q11EdgeS000G034082P03LogY
  have hBridge39 : (q11EdgeS000G034082P03LogY ^ 2) = N3.frac (51966395995923438148681) (3885084872081772002712649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3885084872081772002712649 - (51966395995923438148681 : Int) * 1) * (3885084872081772002712649 : Int) = (3833118476085848564563968 : Int) * 1 * 3885084872081772002712649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G034082P03LogY ^ 2)) = N3.frac (3833118476085848564563968) (3885084872081772002712649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6778027388133031618116594807413928933986338725092794209122138427538012813022739323242752682645262282851454884038304903210761367076768772885688281667889118242893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3885084872081772002712649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6687365364800141566737558182296900301140831498056776188598182328222007994912525400278515055540492695435995910776554148612027069748062526719096741616259197566976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3833118476085848564563968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4489488771873246796958011274875373626356346209043661136016115479263086191601501574111228688608866588705999076880695867829334413359601582415873120179 : Int) * 3885084872081772002712649 * (6687365364800141566737558182296900301140831498056776188598182328222007994912525400278515055540492695435995910776554148612027069748062526719096741616259197566976 : Int) = (4489488771873246796958011274875373626356346209043661136016115479263086191601501574111228688608866588705999076880695867829334413359601582415873120179 : Int) * 6778027388133031618116594807413928933986338725092794209122138427538012813022739323242752682645262282851454884038304903210761367076768772885688281667889118242893 * (3833118476085848564563968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G034082P03LogY) * q11EdgeS000G034082P03LogP6) / ((1 : Rat) - (q11EdgeS000G034082P03LogY ^ 2))) = N3.frac (4489488771873246796958011274875373626356346209043661136016115479263086191601501574111228688608866588705999076880695867829334413359601582415873120179) (6687365364800141566737558182296900301140831498056776188598182328222007994912525400278515055540492695435995910776554148612027069748062526719096741616259197566976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6687365364800141566737558182296900301140831498056776188598182328222007994912525400278515055540492695435995910776554148612027069748062526719096741616259197566976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3343682682400070783368779091148450150570415749028388094299091164111003997456262700139257527770246347717997955388277074306013534874031263359548370808129598783488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4489488771873246796958011274875373626356346209043661136016115479263086191601501574111228688608866588705999076880695867829334413359601582415873120179 : Int) * (3343682682400070783368779091148450150570415749028388094299091164111003997456262700139257527770246347717997955388277074306013534874031263359548370808129598783488 : Int) = (4489488771873246796958011274875373626356346209043661136016115479263086191601501574111228688608866588705999076880695867829334413359601582415873120179 : Int) * 1 * 6687365364800141566737558182296900301140831498056776188598182328222007994912525400278515055540492695435995910776554148612027069748062526719096741616259197566976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G034082P03LogY) * q11EdgeS000G034082P03LogP6) / ((1 : Rat) - (q11EdgeS000G034082P03LogY ^ 2)))) = N3.frac (4489488771873246796958011274875373626356346209043661136016115479263086191601501574111228688608866588705999076880695867829334413359601582415873120179) (3343682682400070783368779091148450150570415749028388094299091164111003997456262700139257527770246347717997955388277074306013534874031263359548370808129598783488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G034082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G034082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G034082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G034082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((435775118159 : Int) * 1099511627776 - (871550236317 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G034082P03LogUp - q11EdgeS000G034082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871550236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (871550236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (871550236317 : Int) = (1 : Int) * 1099511627776 * (871550236317 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G034082P03LogUp - q11EdgeS000G034082P03LogDown) / q11EdgeS000G034082P03LogDown) = N3.frac (1) (871550236317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (863590801126579121393097092338147705675321272697917711474888422840575201781355535924836313971976157584024700035235911681236122866126112715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3343682682400070783368779091148450150570415749028388094299091164111003997456262700139257527770246347717997955388277074306013534874031263359548370808129598783488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-200653490658924359042822672848757098926631702565470765961938287725094360791617965711830426840349228386494951187847167547164636049000553208 : Int) * 3343682682400070783368779091148450150570415749028388094299091164111003997456262700139257527770246347717997955388277074306013534874031263359548370808129598783488 - (4489488771873246796958011274875373626356346209043661136016115479263086191601501574111228688608866588705999076880695867829334413359601582415873120179 : Int) * 863590801126579121393097092338147705675321272697917711474888422840575201781355535924836313971976157584024700035235911681236122866126112715) * (551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520 : Int) = (-128188100390047797160912332440940302430888095121660081997184366208295842519011975920573584919828021144110144146910127643802969163214996761443425527664475282097759 : Int) * 863590801126579121393097092338147705675321272697917711474888422840575201781355535924836313971976157584024700035235911681236122866126112715 * 3343682682400070783368779091148450150570415749028388094299091164111003997456262700139257527770246347717997955388277074306013534874031263359548370808129598783488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P03LogY) * q11EdgeS000G034082P03LogP6) / ((1 : Rat) - (q11EdgeS000G034082P03LogY ^ 2))))) = N3.frac (-128188100390047797160912332440940302430888095121660081997184366208295842519011975920573584919828021144110144146910127643802969163214996761443425527664475282097759) (551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G034082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (52614940890885513234696249965619494900142536028831866794524196822959485967663130333230733116349282014224020255953380323456977200910106511528537863096369152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-128188100390047797160912332440940302430888095121660081997184366208295842519011975920573584919828021144110144146910127643802969163214996761443425527664475282097759 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520) * (52614940890885513234696249965619494900142536028831866794524196822959485967663130333230733116349282014224020255953380323456977200910106511528537863096369152000000000000000000000 : Int) = (60714825966601482922353203509818281302958894335737505621020520841763192616913190525018478325205803612951802541378785044704492598281349745636748703144620998373057496730781949393 : Int) * 551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P03LogY) * q11EdgeS000G034082P03LogP6) / ((1 : Rat) - (q11EdgeS000G034082P03LogY ^ 2))))) + ((q11EdgeS000G034082P03LogK : Rat) * L2.lo)) = N3.frac (60714825966601482922353203509818281302958894335737505621020520841763192616913190525018478325205803612951802541378785044704492598281349745636748703144620998373057496730781949393) (52614940890885513234696249965619494900142536028831866794524196822959485967663130333230733116349282014224020255953380323456977200910106511528537863096369152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (863590801126579121393097092338147705675321272697917711474888422840575201781355535924836313971976157584024700035235911681236122866126112715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3343682682400070783368779091148450150570415749028388094299091164111003997456262700139257527770246347717997955388277074306013534874031263359548370808129598783488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-200653490658924359042822672848757098926631702565470765961938287725094360791617965711830426840349228386494951187847167547164636049000553208 : Int) * 3343682682400070783368779091148450150570415749028388094299091164111003997456262700139257527770246347717997955388277074306013534874031263359548370808129598783488 + (4489488771873246796958011274875373626356346209043661136016115479263086191601501574111228688608866588705999076880695867829334413359601582415873120179 : Int) * 863590801126579121393097092338147705675321272697917711474888422840575201781355535924836313971976157584024700035235911681236122866126112715) * (551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520 : Int) = (-128188100388566265866194160997944158710179221824962487748199958033410524410855157477345089400371315676869218172637147948432339526831316405034757005467237152438689 : Int) * 863590801126579121393097092338147705675321272697917711474888422840575201781355535924836313971976157584024700035235911681236122866126112715 * 3343682682400070783368779091148450150570415749028388094299091164111003997456262700139257527770246347717997955388277074306013534874031263359548370808129598783488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P03LogY) * q11EdgeS000G034082P03LogP6) / ((1 : Rat) - (q11EdgeS000G034082P03LogY ^ 2))))) = N3.frac (-128188100388566265866194160997944158710179221824962487748199958033410524410855157477345089400371315676869218172637147948432339526831316405034757005467237152438689) (551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871550236317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-128188100388566265866194160997944158710179221824962487748199958033410524410855157477345089400371315676869218172637147948432339526831316405034757005467237152438689 : Int) * 871550236317 + (1 : Int) * 551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520) * (551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520 : Int) = (-128188100387933247114541451061689905317668068917170626250936059706697554221824878665444584146936311929428095961255366024812917952292111536842526700985524551924129 : Int) * 551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520 * 871550236317 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P03LogY) * q11EdgeS000G034082P03LogP6) / ((1 : Rat) - (q11EdgeS000G034082P03LogY ^ 2))))) + ((q11EdgeS000G034082P03LogUp - q11EdgeS000G034082P03LogDown) / q11EdgeS000G034082P03LogDown)) = N3.frac (-128188100387933247114541451061689905317668068917170626250936059706697554221824878665444584146936311929428095961255366024812917952292111536842526700985524551924129) (551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G034082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (52614940890885513234696249965619494900142536028831866794524196822959485967663130333230733116349282014224020255953380323456977200910106511528537863096369152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-128188100387933247114541451061689905317668068917170626250936059706697554221824878665444584146936311929428095961255366024812917952292111536842526700985524551924129 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520) * (52614940890885513234696249965619494900142536028831866794524196822959485967663130333230733116349282014224020255953380323456977200910106511528537863096369152000000000000000000000 : Int) = (60714825966803142129456388845401245291428182523200163959179752380419203851988740350618685853515842742755269640551276396188504299502912766259181725947677815149550661018986406447 : Int) * 551707642596011679255848550039494274844118598589684035559350042078315659580283345522977492082090647373469662639065717260492233254215158454325481183341383799275520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P03LogY) * q11EdgeS000G034082P03LogP6) / ((1 : Rat) - (q11EdgeS000G034082P03LogY ^ 2))))) + ((q11EdgeS000G034082P03LogUp - q11EdgeS000G034082P03LogDown) / q11EdgeS000G034082P03LogDown)) + ((q11EdgeS000G034082P03LogK : Rat) * L2.hi)) = N3.frac (60714825966803142129456388845401245291428182523200163959179752380419203851988740350618685853515842742755269640551276396188504299502912766259181725947677815149550661018986406447) (52614940890885513234696249965619494900142536028831866794524196822959485967663130333230733116349282014224020255953380323456977200910106511528537863096369152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52614940890885513234696249965619494900142536028831866794524196822959485967663130333230733116349282014224020255953380323456977200910106511528537863096369152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268777575311 : Int) * 52614940890885513234696249965619494900142536028831866794524196822959485967663130333230733116349282014224020255953380323456977200910106511528537863096369152000000000000000000000 ≤ (60714825966601482922353203509818281302958894335737505621020520841763192616913190525018478325205803612951802541378785044704492598281349745636748703144620998373057496730781949393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5241397038327698525425021943623185348176315576078336072115494906292245600022143357014534495923654981642040446281155240337876675494181878330724457413489660501859622415885139968 rfl
  have hInt115 : (60714825966601482922353203509818281302958894335737505621020520841763192616913190525018478325205803612951802541378785044704492598281349745636748703144620998373057496730781949393 : Int) * 1099511627776 < ((1268777575311 : Int)+1) * 52614940890885513234696249965619494900142536028831866794524196822959485967663130333230733116349282014224020255953380323456977200910106511528537863096369152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47373543852557814709271228021996309551966220452753530722408701916667240367640986976216198620425627032581979809672225083119100525415924633197813405682879491498140377584114860031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P03LogY) * q11EdgeS000G034082P03LogP6) / ((1 : Rat) - (q11EdgeS000G034082P03LogY ^ 2))))) + ((q11EdgeS000G034082P03LogK : Rat) * L2.lo))) = N3.frac (1268777575311) 1099511627776 := root129_rdn_cert (1268777575311 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (52614940890885513234696249965619494900142536028831866794524196822959485967663130333230733116349282014224020255953380323456977200910106511528537863096369152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268777575316 : Int)-1) * 52614940890885513234696249965619494900142536028831866794524196822959485967663130333230733116349282014224020255953380323456977200910106511528537863096369152000000000000000000000 < (60714825966803142129456388845401245291428182523200163959179752380419203851988740350618685853515842742755269640551276396188504299502912766259181725947677815149550661018986406447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16508276532826455508077570937801555328722276066346593442966688019716276813246717679672328042991192104352747893935492795261692307392545435941699887562997291962534594157710671871 rfl
  have hInt119 : (60714825966803142129456388845401245291428182523200163959179752380419203851988740350618685853515842742755269640551276396188504299502912766259181725947677815149550661018986406447 : Int) * 1099511627776 ≤ (1268777575316 : Int) * 52614940890885513234696249965619494900142536028831866794524196822959485967663130333230733116349282014224020255953380323456977200910106511528537863096369152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36106664358059057726618679027817939571420259962485273351557508803243209154416412653558405073358089909871272362017887528195284893517561075586837975533371860037465405842289328128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P03LogY) * q11EdgeS000G034082P03LogP6) / ((1 : Rat) - (q11EdgeS000G034082P03LogY ^ 2))))) + ((q11EdgeS000G034082P03LogUp - q11EdgeS000G034082P03LogDown) / q11EdgeS000G034082P03LogDown)) + ((q11EdgeS000G034082P03LogK : Rat) * L2.hi))) = N3.frac (1268777575316) 1099511627776 := root129_rup_cert (1268777575316 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G034082P03LogPositive.lo = N3.frac (1268777575311) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G034082P03LogPositive.hi = N3.frac (317194393829) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268777575311 : Int) * 1099511627776 = (1268777575311 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P03LogY) * q11EdgeS000G034082P03LogP6) / ((1 : Rat) - (q11EdgeS000G034082P03LogY ^ 2))))) + ((q11EdgeS000G034082P03LogK : Rat) * L2.lo))) = q11EdgeS000G034082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268777575316 : Int) * 274877906944 = (317194393829 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G034082P03LogY * q11EdgeS000G034082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P03LogY) * q11EdgeS000G034082P03LogP6) / ((1 : Rat) - (q11EdgeS000G034082P03LogY ^ 2))))) + ((q11EdgeS000G034082P03LogUp - q11EdgeS000G034082P03LogDown) / q11EdgeS000G034082P03LogDown)) + ((q11EdgeS000G034082P03LogK : Rat) * L2.hi))) = q11EdgeS000G034082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G034082P03LogValue : QI := ⟨((1268777575311 : Rat) / 1099511627776), ((317194393829 : Rat) / 274877906944)⟩
theorem q11EdgeS000G034082P03LogValue_exact : logI q11EdgeS000G034082P03LogArgument = q11EdgeS000G034082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082P03LogArgument q11EdgeS000G034082P03LogK q11EdgeS000G034082P03LogPositive q11EdgeS000G034082P03LogValue q11EdgeS000G034082P03LogK_exact q11EdgeS000G034082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P03LogArgument = N3.frac (310070810435619343050184402486863867500401) (97793118314199633771573238576442251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97793118314199633771573238576442251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97793118314199633771573238576442251562499 rfl
  have hInt7 : (0 : Int) * 97793118314199633771573238576442251562500 < (310070810435619343050184402486863867500401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310070810435619343050184402486863867500400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P03LogPositive.lo = N3.frac (1268777575311) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G034082P03LogPositive.hi = N3.frac (317194393829) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G034082P03LogValue.lo = N3.frac (1268777575311) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G034082P03LogValue.hi = N3.frac (317194393829) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1268777575311 : Int) * 1099511627776 = (1268777575311 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G034082P03LogPositive.lo = q11EdgeS000G034082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317194393829 : Int) * 274877906944 = (317194393829 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G034082P03LogPositive.hi = q11EdgeS000G034082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082P03AtanMagnitude : Rat := ((556517798932062269799 : Rat) / 18940694481250000000)
def q11EdgeS000G034082P03AtanReduced : Rat := ((18940694481250000000 : Rat) / 556517798932062269799)
def q11EdgeS000G034082P03AtanRatio : Rat := ((18940694481250000000 : Rat) / 556517798932062269799)
def q11EdgeS000G034082P03AtanDown : Rat := ((4677638761 : Rat) / 137438953472)
def q11EdgeS000G034082P03AtanUp : Rat := ((37421110089 : Rat) / 1099511627776)
def q11EdgeS000G034082P03AtanIndex : Nat := 0
theorem q11EdgeS000G034082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082P03AtanArgument = q11EdgeS000G034082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082P03AtanArgument = N3.frac (556517798932062269799) (18940694481250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18940694481250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18940694481249999999 rfl
  have hInt5 : (0 : Int) * 18940694481250000000 ≤ (556517798932062269799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556517798932062269799 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082P03AtanMagnitude = N3.frac (556517798932062269799) (18940694481250000000) := rfl
  have hInt8 : (18940694481250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18940694481250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556517798932062269799 : Int) * 18940694481250000000 = (556517798932062269799 : Int) * 18940694481250000000 := rfl
  have hBridge11 : q11EdgeS000G034082P03AtanArgument = q11EdgeS000G034082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082P03AtanMagnitude = q11EdgeS000G034082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G034082P03AtanMagnitude = N3.frac (556517798932062269799) (18940694481250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18940694481250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18940694481249999999 rfl
  have hInt5 : (1 : Int) * 18940694481250000000 < (556517798932062269799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537577104450812269798 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (18940694481250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (556517798932062269799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556517798932062269799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 18940694481250000000 * (556517798932062269799 : Int) = (18940694481250000000 : Int) * 1 * (556517798932062269799 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082P03AtanMagnitude) = N3.frac (18940694481250000000) (556517798932062269799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082P03AtanReduced = N3.frac (18940694481250000000) (556517798932062269799) := rfl
  have hInt14 : (556517798932062269799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (556517798932062269799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (18940694481250000000 : Int) * 556517798932062269799 = (18940694481250000000 : Int) * 556517798932062269799 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082P03AtanMagnitude) = q11EdgeS000G034082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082P03AtanIndex_exact : atIdx q11EdgeS000G034082P03AtanReduced = q11EdgeS000G034082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G034082P03AtanReduced = N3.frac (18940694481250000000) (556517798932062269799) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (556517798932062269799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556517798932062269798 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (18940694481250000000 : Int) * 8 < (1 : Int) * 556517798932062269799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404992243082062269798 rfl
  have hBridge13 : q11EdgeS000G034082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G034082P03AtanIndex]
theorem q11EdgeS000G034082P03AtanRatio_exact : (q11EdgeS000G034082P03AtanReduced - (q11EdgeS000G034082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082P03AtanReduced * ((q11EdgeS000G034082P03AtanIndex : Rat) / 4)) = q11EdgeS000G034082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G034082P03AtanReduced = N3.frac (18940694481250000000) (556517798932062269799) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G034082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G034082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G034082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (556517798932062269799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556517798932062269799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((18940694481250000000 : Int) * 1 - (0 : Int) * 556517798932062269799) * (556517798932062269799 : Int) = (18940694481250000000 : Int) * 556517798932062269799 * 1 := rfl
  have hBridge16 : (q11EdgeS000G034082P03AtanReduced - ((q11EdgeS000G034082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (18940694481250000000) (556517798932062269799) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (556517798932062269799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18940694481250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 556517798932062269799 * 1 := rfl
  have hBridge22 : (q11EdgeS000G034082P03AtanReduced * ((q11EdgeS000G034082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082P03AtanReduced * ((q11EdgeS000G034082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (556517798932062269799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556517798932062269799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (18940694481250000000 : Int) * 1 * (556517798932062269799 : Int) = (18940694481250000000 : Int) * 556517798932062269799 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P03AtanReduced - ((q11EdgeS000G034082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P03AtanReduced * ((q11EdgeS000G034082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (18940694481250000000) (556517798932062269799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082P03AtanRatio = N3.frac (18940694481250000000) (556517798932062269799) := rfl
  have hInt35 : (556517798932062269799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (556517798932062269799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (18940694481250000000 : Int) * 556517798932062269799 = (18940694481250000000 : Int) * 556517798932062269799 := rfl
  have hBridge38 : ((q11EdgeS000G034082P03AtanReduced - ((q11EdgeS000G034082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P03AtanReduced * ((q11EdgeS000G034082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082P03AtanDown_exact : rdn q11EdgeS000G034082P03AtanRatio = q11EdgeS000G034082P03AtanDown := by
  have hBridge1 : q11EdgeS000G034082P03AtanRatio = N3.frac (18940694481250000000) (556517798932062269799) := rfl
  have hInt2 : 0 < (556517798932062269799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37421110088 : Int) * 556517798932062269799 ≤ (18940694481250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518936380180463367688 rfl
  have hInt4 : (18940694481250000000 : Int) * 1099511627776 < ((37421110088 : Int)+1) * 556517798932062269799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37581418751598902110 rfl
  have hBridge5 : (rdn q11EdgeS000G034082P03AtanRatio) = N3.frac (37421110088) 1099511627776 := root129_rdn_cert (37421110088 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P03AtanDown = N3.frac (4677638761) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37421110088 : Int) * 137438953472 = (4677638761 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082P03AtanRatio) = q11EdgeS000G034082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082P03AtanUp_exact : rup q11EdgeS000G034082P03AtanRatio = q11EdgeS000G034082P03AtanUp := by
  have hBridge1 : q11EdgeS000G034082P03AtanRatio = N3.frac (18940694481250000000) (556517798932062269799) := rfl
  have hInt2 : 0 < (556517798932062269799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37421110089 : Int)-1) * 556517798932062269799 < (18940694481250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518936380180463367687 rfl
  have hInt4 : (18940694481250000000 : Int) * 1099511627776 ≤ (37421110089 : Int) * 556517798932062269799 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37581418751598902111 rfl
  have hBridge5 : (rup q11EdgeS000G034082P03AtanRatio) = N3.frac (37421110089) 1099511627776 := root129_rup_cert (37421110089 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P03AtanUp = N3.frac (37421110089) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37421110089 : Int) * 1099511627776 = (37421110089 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082P03AtanRatio) = q11EdgeS000G034082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082P03AtanH0 : Rat := ((8329789618092159400488626070030362337553427448988690882583895192669699597363307388248786478126639082107601730590037 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G034082P03AtanH1 : Rat := ((146946420261746228254291986099081773441819075558935287028627251475787322123904068975183021563 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G034082P03AtanH2 : Rat := ((4666949697475293734526894392393620446713905147191790764031012320228277 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G034082P03AtanH3 : Rat := ((35292585896241118688833561126487340964006848799 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G034082P03AtanH4 : Rat := ((207587202506858702866535 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G034082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P03AtanP1 : Rat := ((21880304378409615121 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G034082P03AtanP2 : Rat := ((478747719691850973934790384023351844641 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G034082P03AtanP3 : Rat := ((10475145827327225981039009545460713629794209870966196416561 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G034082P03AtanP4 : Rat := ((229199379110147112797076472323145480061674566692966987024682772936137400418881 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G034082P03AtanP5 : Rat := ((5014952178272517147765259944909091005781268118539444463104197912974867940817632424706223391499601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G034082P03AtanP6 : Rat := ((109728680103770993668640600771358864577726694770803535491655617952469672073175035643431370381454290829515317435066721 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G034082P03AtanH6_exact : hsum (-q11EdgeS000G034082P03AtanDown ^ 2) 6 0 = q11EdgeS000G034082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G034082P03AtanDown = N3.frac (4677638761) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4677638761 : Int) * (4677638761 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21880304378409615121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P03AtanDown ^ 2) = (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) := pow_two q11EdgeS000G034082P03AtanDown
  have hBridge8 : (q11EdgeS000G034082P03AtanDown ^ 2) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P03AtanDown ^ 2)) = N3.frac (-21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082P03AtanH5_exact : hsum (-q11EdgeS000G034082P03AtanDown ^ 2) 5 1 = q11EdgeS000G034082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G034082P03AtanDown = N3.frac (4677638761) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4677638761 : Int) * (4677638761 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21880304378409615121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P03AtanDown ^ 2) = (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) := pow_two q11EdgeS000G034082P03AtanDown
  have hBridge8 : (q11EdgeS000G034082P03AtanDown ^ 2) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P03AtanDown ^ 2)) = N3.frac (-21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-21880304378409615121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH6)) = q11EdgeS000G034082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P03AtanDown ^ 2) 5 0 q11EdgeS000G034082P03AtanH6 q11EdgeS000G034082P03AtanH5 q11EdgeS000G034082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d18fe355655bc3d3 : q11EdgeS000G034082P03AtanH4 = N3.frac (207587202506858702866535) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P03AtanH4_exact : hsum (-q11EdgeS000G034082P03AtanDown ^ 2) 4 2 = q11EdgeS000G034082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G034082P03AtanDown = N3.frac (4677638761) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4677638761 : Int) * (4677638761 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21880304378409615121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P03AtanDown ^ 2) = (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) := pow_two q11EdgeS000G034082P03AtanDown
  have hBridge8 : (q11EdgeS000G034082P03AtanDown ^ 2) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P03AtanDown ^ 2)) = N3.frac (-21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P03AtanH4 = N3.frac (207587202506858702866535) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d18fe355655bc3d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21880304378409615121 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-21880304378409615121 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH5) = N3.frac (-21880304378409615121) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-21880304378409615121 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207587202506858702866535 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH5)) = N3.frac (207587202506858702866535) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207587202506858702866535 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207587202506858702866535 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH5)) = q11EdgeS000G034082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P03AtanDown ^ 2) 4 1 q11EdgeS000G034082P03AtanH5 q11EdgeS000G034082P03AtanH4 q11EdgeS000G034082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d36a20db33a92052 : q11EdgeS000G034082P03AtanH3 = N3.frac (35292585896241118688833561126487340964006848799) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P03AtanH3_exact : hsum (-q11EdgeS000G034082P03AtanDown ^ 2) 3 3 = q11EdgeS000G034082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G034082P03AtanDown = N3.frac (4677638761) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4677638761 : Int) * (4677638761 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21880304378409615121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P03AtanDown ^ 2) = (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) := pow_two q11EdgeS000G034082P03AtanDown
  have hBridge8 : (q11EdgeS000G034082P03AtanDown ^ 2) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P03AtanDown ^ 2)) = N3.frac (-21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P03AtanH3 = N3.frac (35292585896241118688833561126487340964006848799) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d36a20db33a92052
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P03AtanH4 = N3.frac (207587202506858702866535) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d18fe355655bc3d3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-21880304378409615121 : Int) * (207587202506858702866535 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-4542071175912623908430945341094808780875735 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH4) = N3.frac (-4542071175912623908430945341094808780875735) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-4542071175912623908430945341094808780875735 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35292585896241118688833561126487340964006848799 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH4)) = N3.frac (35292585896241118688833561126487340964006848799) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35292585896241118688833561126487340964006848799 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35292585896241118688833561126487340964006848799 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH4)) = q11EdgeS000G034082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P03AtanDown ^ 2) 3 2 q11EdgeS000G034082P03AtanH4 q11EdgeS000G034082P03AtanH3 q11EdgeS000G034082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e8537623dd2edbe : q11EdgeS000G034082P03AtanH2 = N3.frac (4666949697475293734526894392393620446713905147191790764031012320228277) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P03AtanH2_exact : hsum (-q11EdgeS000G034082P03AtanDown ^ 2) 2 4 = q11EdgeS000G034082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G034082P03AtanDown = N3.frac (4677638761) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4677638761 : Int) * (4677638761 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21880304378409615121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P03AtanDown ^ 2) = (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) := pow_two q11EdgeS000G034082P03AtanDown
  have hBridge8 : (q11EdgeS000G034082P03AtanDown ^ 2) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P03AtanDown ^ 2)) = N3.frac (-21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P03AtanH2 = N3.frac (4666949697475293734526894392393620446713905147191790764031012320228277) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7e8537623dd2edbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P03AtanH3 = N3.frac (35292585896241118688833561126487340964006848799) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d36a20db33a92052
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-21880304378409615121 : Int) * (35292585896241118688833561126487340964006848799 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-772212521710921979833194286506113498746024802672683664037631089679 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH3) = N3.frac (-772212521710921979833194286506113498746024802672683664037631089679) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-772212521710921979833194286506113498746024802672683664037631089679 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4666949697475293734526894392393620446713905147191790764031012320228277 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH3)) = N3.frac (4666949697475293734526894392393620446713905147191790764031012320228277) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4666949697475293734526894392393620446713905147191790764031012320228277 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4666949697475293734526894392393620446713905147191790764031012320228277 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH3)) = q11EdgeS000G034082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P03AtanDown ^ 2) 2 3 q11EdgeS000G034082P03AtanH3 q11EdgeS000G034082P03AtanH2 q11EdgeS000G034082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_74b035bb50875f5f : q11EdgeS000G034082P03AtanH1 = N3.frac (146946420261746228254291986099081773441819075558935287028627251475787322123904068975183021563) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P03AtanH1_exact : hsum (-q11EdgeS000G034082P03AtanDown ^ 2) 1 5 = q11EdgeS000G034082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G034082P03AtanDown = N3.frac (4677638761) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4677638761 : Int) * (4677638761 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21880304378409615121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P03AtanDown ^ 2) = (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) := pow_two q11EdgeS000G034082P03AtanDown
  have hBridge8 : (q11EdgeS000G034082P03AtanDown ^ 2) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P03AtanDown ^ 2)) = N3.frac (-21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P03AtanH1 = N3.frac (146946420261746228254291986099081773441819075558935287028627251475787322123904068975183021563) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_74b035bb50875f5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P03AtanH2 = N3.frac (4666949697475293734526894392393620446713905147191790764031012320228277) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7e8537623dd2edbe
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-21880304378409615121 : Int) * (4666949697475293734526894392393620446713905147191790764031012320228277 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-102114279899486098211437032970212559083799108824486064169137211982077952761799502430976517 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH2) = N3.frac (-102114279899486098211437032970212559083799108824486064169137211982077952761799502430976517) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-102114279899486098211437032970212559083799108824486064169137211982077952761799502430976517 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146946420261746228254291986099081773441819075558935287028627251475787322123904068975183021563 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH2)) = N3.frac (146946420261746228254291986099081773441819075558935287028627251475787322123904068975183021563) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146946420261746228254291986099081773441819075558935287028627251475787322123904068975183021563 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146946420261746228254291986099081773441819075558935287028627251475787322123904068975183021563 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH2)) = q11EdgeS000G034082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P03AtanDown ^ 2) 1 4 q11EdgeS000G034082P03AtanH2 q11EdgeS000G034082P03AtanH1 q11EdgeS000G034082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4477a3a0c287fc91 : q11EdgeS000G034082P03AtanH0 = N3.frac (8329789618092159400488626070030362337553427448988690882583895192669699597363307388248786478126639082107601730590037) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P03AtanH0_exact : hsum (-q11EdgeS000G034082P03AtanDown ^ 2) 0 6 = q11EdgeS000G034082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G034082P03AtanDown = N3.frac (4677638761) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4677638761 : Int) * (4677638761 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21880304378409615121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P03AtanDown ^ 2) = (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) := pow_two q11EdgeS000G034082P03AtanDown
  have hBridge8 : (q11EdgeS000G034082P03AtanDown ^ 2) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P03AtanDown ^ 2)) = N3.frac (-21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P03AtanH0 = N3.frac (8329789618092159400488626070030362337553427448988690882583895192669699597363307388248786478126639082107601730590037) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4477a3a0c287fc91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P03AtanH1 = N3.frac (146946420261746228254291986099081773441819075558935287028627251475787322123904068975183021563) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_74b035bb50875f5f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-21880304378409615121 : Int) * (146946420261746228254291986099081773441819075558935287028627251475787322123904068975183021563 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-3215232402644705379713404273691729499874343745853349864886340882023177187341706511371759982261839242188673854123 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH1) = N3.frac (-3215232402644705379713404273691729499874343745853349864886340882023177187341706511371759982261839242188673854123) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-3215232402644705379713404273691729499874343745853349864886340882023177187341706511371759982261839242188673854123 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8329789618092159400488626070030362337553427448988690882583895192669699597363307388248786478126639082107601730590037 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH1)) = N3.frac (8329789618092159400488626070030362337553427448988690882583895192669699597363307388248786478126639082107601730590037) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8329789618092159400488626070030362337553427448988690882583895192669699597363307388248786478126639082107601730590037 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8329789618092159400488626070030362337553427448988690882583895192669699597363307388248786478126639082107601730590037 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P03AtanDown ^ 2)) * q11EdgeS000G034082P03AtanH1)) = q11EdgeS000G034082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P03AtanDown ^ 2) 0 5 q11EdgeS000G034082P03AtanH1 q11EdgeS000G034082P03AtanH0 q11EdgeS000G034082P03AtanH1_exact hBridge33
theorem q11EdgeS000G034082P03AtanP0_exact : (q11EdgeS000G034082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G034082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9548df77113b9d8f : q11EdgeS000G034082P03AtanP1 = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P03AtanP1_exact : (q11EdgeS000G034082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G034082P03AtanP1 = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9548df77113b9d8f
  have hBridge2 : q11EdgeS000G034082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P03AtanDown = N3.frac (4677638761) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4677638761 : Int) * (4677638761 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21880304378409615121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P03AtanDown ^ 2) = (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) := pow_two q11EdgeS000G034082P03AtanDown
  have hBridge10 : (q11EdgeS000G034082P03AtanDown ^ 2) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (21880304378409615121 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21880304378409615121 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P03AtanP0 * (q11EdgeS000G034082P03AtanDown ^ 2)) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21880304378409615121 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (21880304378409615121 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P03AtanP0 * (q11EdgeS000G034082P03AtanDown ^ 2)) = q11EdgeS000G034082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P03AtanDown ^ 2) 0 q11EdgeS000G034082P03AtanP0 q11EdgeS000G034082P03AtanP1 q11EdgeS000G034082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bf2228b507387866 : q11EdgeS000G034082P03AtanP2 = N3.frac (478747719691850973934790384023351844641) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P03AtanP2_exact : (q11EdgeS000G034082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G034082P03AtanP2 = N3.frac (478747719691850973934790384023351844641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_bf2228b507387866
  have hBridge2 : q11EdgeS000G034082P03AtanP1 = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9548df77113b9d8f
  have hBridge3 : q11EdgeS000G034082P03AtanDown = N3.frac (4677638761) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4677638761 : Int) * (4677638761 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21880304378409615121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P03AtanDown ^ 2) = (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) := pow_two q11EdgeS000G034082P03AtanDown
  have hBridge10 : (q11EdgeS000G034082P03AtanDown ^ 2) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21880304378409615121 : Int) * (21880304378409615121 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (478747719691850973934790384023351844641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P03AtanP1 * (q11EdgeS000G034082P03AtanDown ^ 2)) = N3.frac (478747719691850973934790384023351844641) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (478747719691850973934790384023351844641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (478747719691850973934790384023351844641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P03AtanP1 * (q11EdgeS000G034082P03AtanDown ^ 2)) = q11EdgeS000G034082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P03AtanDown ^ 2) 1 q11EdgeS000G034082P03AtanP1 q11EdgeS000G034082P03AtanP2 q11EdgeS000G034082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_425cb6e31806e3b4 : q11EdgeS000G034082P03AtanP3 = N3.frac (10475145827327225981039009545460713629794209870966196416561) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P03AtanP3_exact : (q11EdgeS000G034082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G034082P03AtanP3 = N3.frac (10475145827327225981039009545460713629794209870966196416561) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_425cb6e31806e3b4
  have hBridge2 : q11EdgeS000G034082P03AtanP2 = N3.frac (478747719691850973934790384023351844641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_bf2228b507387866
  have hBridge3 : q11EdgeS000G034082P03AtanDown = N3.frac (4677638761) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4677638761 : Int) * (4677638761 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21880304378409615121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P03AtanDown ^ 2) = (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) := pow_two q11EdgeS000G034082P03AtanDown
  have hBridge10 : (q11EdgeS000G034082P03AtanDown ^ 2) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (478747719691850973934790384023351844641 : Int) * (21880304378409615121 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (10475145827327225981039009545460713629794209870966196416561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P03AtanP2 * (q11EdgeS000G034082P03AtanDown ^ 2)) = N3.frac (10475145827327225981039009545460713629794209870966196416561) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10475145827327225981039009545460713629794209870966196416561 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (10475145827327225981039009545460713629794209870966196416561 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P03AtanP2 * (q11EdgeS000G034082P03AtanDown ^ 2)) = q11EdgeS000G034082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P03AtanDown ^ 2) 2 q11EdgeS000G034082P03AtanP2 q11EdgeS000G034082P03AtanP3 q11EdgeS000G034082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_74576fac7413f6b8 : q11EdgeS000G034082P03AtanP4 = N3.frac (229199379110147112797076472323145480061674566692966987024682772936137400418881) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P03AtanP4_exact : (q11EdgeS000G034082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G034082P03AtanP4 = N3.frac (229199379110147112797076472323145480061674566692966987024682772936137400418881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_74576fac7413f6b8
  have hBridge2 : q11EdgeS000G034082P03AtanP3 = N3.frac (10475145827327225981039009545460713629794209870966196416561) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_425cb6e31806e3b4
  have hBridge3 : q11EdgeS000G034082P03AtanDown = N3.frac (4677638761) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4677638761 : Int) * (4677638761 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21880304378409615121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P03AtanDown ^ 2) = (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) := pow_two q11EdgeS000G034082P03AtanDown
  have hBridge10 : (q11EdgeS000G034082P03AtanDown ^ 2) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10475145827327225981039009545460713629794209870966196416561 : Int) * (21880304378409615121 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (229199379110147112797076472323145480061674566692966987024682772936137400418881 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P03AtanP3 * (q11EdgeS000G034082P03AtanDown ^ 2)) = N3.frac (229199379110147112797076472323145480061674566692966987024682772936137400418881) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (229199379110147112797076472323145480061674566692966987024682772936137400418881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (229199379110147112797076472323145480061674566692966987024682772936137400418881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P03AtanP3 * (q11EdgeS000G034082P03AtanDown ^ 2)) = q11EdgeS000G034082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P03AtanDown ^ 2) 3 q11EdgeS000G034082P03AtanP3 q11EdgeS000G034082P03AtanP4 q11EdgeS000G034082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b83097cc09850671 : q11EdgeS000G034082P03AtanP5 = N3.frac (5014952178272517147765259944909091005781268118539444463104197912974867940817632424706223391499601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P03AtanP5_exact : (q11EdgeS000G034082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G034082P03AtanP5 = N3.frac (5014952178272517147765259944909091005781268118539444463104197912974867940817632424706223391499601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b83097cc09850671
  have hBridge2 : q11EdgeS000G034082P03AtanP4 = N3.frac (229199379110147112797076472323145480061674566692966987024682772936137400418881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_74576fac7413f6b8
  have hBridge3 : q11EdgeS000G034082P03AtanDown = N3.frac (4677638761) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4677638761 : Int) * (4677638761 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21880304378409615121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P03AtanDown ^ 2) = (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) := pow_two q11EdgeS000G034082P03AtanDown
  have hBridge10 : (q11EdgeS000G034082P03AtanDown ^ 2) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (229199379110147112797076472323145480061674566692966987024682772936137400418881 : Int) * (21880304378409615121 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (5014952178272517147765259944909091005781268118539444463104197912974867940817632424706223391499601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P03AtanP4 * (q11EdgeS000G034082P03AtanDown ^ 2)) = N3.frac (5014952178272517147765259944909091005781268118539444463104197912974867940817632424706223391499601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5014952178272517147765259944909091005781268118539444463104197912974867940817632424706223391499601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (5014952178272517147765259944909091005781268118539444463104197912974867940817632424706223391499601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P03AtanP4 * (q11EdgeS000G034082P03AtanDown ^ 2)) = q11EdgeS000G034082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P03AtanDown ^ 2) 4 q11EdgeS000G034082P03AtanP4 q11EdgeS000G034082P03AtanP5 q11EdgeS000G034082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e7d66275949adcc3 : q11EdgeS000G034082P03AtanP6 = N3.frac (109728680103770993668640600771358864577726694770803535491655617952469672073175035643431370381454290829515317435066721) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P03AtanP6_exact : (q11EdgeS000G034082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G034082P03AtanP6 = N3.frac (109728680103770993668640600771358864577726694770803535491655617952469672073175035643431370381454290829515317435066721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e7d66275949adcc3
  have hBridge2 : q11EdgeS000G034082P03AtanP5 = N3.frac (5014952178272517147765259944909091005781268118539444463104197912974867940817632424706223391499601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b83097cc09850671
  have hBridge3 : q11EdgeS000G034082P03AtanDown = N3.frac (4677638761) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4677638761 : Int) * (4677638761 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21880304378409615121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P03AtanDown ^ 2) = (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanDown) := pow_two q11EdgeS000G034082P03AtanDown
  have hBridge10 : (q11EdgeS000G034082P03AtanDown ^ 2) = N3.frac (21880304378409615121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5014952178272517147765259944909091005781268118539444463104197912974867940817632424706223391499601 : Int) * (21880304378409615121 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (109728680103770993668640600771358864577726694770803535491655617952469672073175035643431370381454290829515317435066721 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P03AtanP5 * (q11EdgeS000G034082P03AtanDown ^ 2)) = N3.frac (109728680103770993668640600771358864577726694770803535491655617952469672073175035643431370381454290829515317435066721) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109728680103770993668640600771358864577726694770803535491655617952469672073175035643431370381454290829515317435066721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (109728680103770993668640600771358864577726694770803535491655617952469672073175035643431370381454290829515317435066721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P03AtanP5 * (q11EdgeS000G034082P03AtanDown ^ 2)) = q11EdgeS000G034082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P03AtanDown ^ 2) 5 q11EdgeS000G034082P03AtanP5 q11EdgeS000G034082P03AtanP6 q11EdgeS000G034082P03AtanP5_exact hBridge19
def q11EdgeS000G034082P03AtanSeries : QI := ⟨((9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479 : Rat) / (45045 * 2 ^ 481)), ((9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G034082P03AtanShifted : QI := ⟨((9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479 : Rat) / (45045 * 2 ^ 481)), ((9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G034082P03AtanPositive : QI := ⟨((8243562203735067425550133886141798574458562129015048277635374244286177181191099485854652869204064020619655817993973321971449098900226783791857056411518661823169139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8243562203739946132924942102581353765595751525354158368650403144763134481407052173006249856135475673376909179436608170682064819660220563731282603435572910787788173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G034082P03AtanValue : QI := ⟨((844851077383 : Rat) / 549755813888), ((105606384673 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_fc84743997dc06c3 : q11EdgeS000G034082P03AtanSeries.lo = N3.frac (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d8b72aeaa24b9e0 : q11EdgeS000G034082P03AtanSeries.hi = N3.frac (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P03AtanSeries_exact : atser q11EdgeS000G034082P03AtanRatio = q11EdgeS000G034082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082P03AtanRatio q11EdgeS000G034082P03AtanDown q11EdgeS000G034082P03AtanUp q11EdgeS000G034082P03AtanH0 q11EdgeS000G034082P03AtanP6 q11EdgeS000G034082P03AtanSeries
    q11EdgeS000G034082P03AtanDown_exact q11EdgeS000G034082P03AtanUp_exact q11EdgeS000G034082P03AtanH0_exact q11EdgeS000G034082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P03AtanDown = N3.frac (4677638761) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G034082P03AtanUp = N3.frac (37421110089) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082P03AtanH0 = N3.frac (8329789618092159400488626070030362337553427448988690882583895192669699597363307388248786478126639082107601730590037) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4477a3a0c287fc91
  have hBridge7 : q11EdgeS000G034082P03AtanP6 = N3.frac (109728680103770993668640600771358864577726694770803535491655617952469672073175035643431370381454290829515317435066721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e7d66275949adcc3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4677638761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4677638761 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G034082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4677638761 : Int) * (8329789618092159400488626070030362337553427448988690882583895192669699597363307388248786478126639082107601730590037 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (38963746788563271681916119644809123317014478143790850723021727987593349906852700038430199541297845637123979427758636471624157 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanH0) = N3.frac (38963746788563271681916119644809123317014478143790850723021727987593349906852700038430199541297845637123979427758636471624157) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4677638761 : Int) * (109728680103770993668640600771358864577726694770803535491655617952469672073175035643431370381454290829515317435066721 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (513271127246768702251918864346434723589724284724326628731607510597879593766442775063271153139637946333907691677487194770772681 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanP6) = N3.frac (513271127246768702251918864346434723589724284724326628731607510597879593766442775063271153139637946333907691677487194770772681) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (513271127246768702251918864346434723589724284724326628731607510597879593766442775063271153139637946333907691677487194770772681 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (513271127246768702251918864346434723589724284724326628731607510597879593766442775063271153139637946333907691677487194770772681 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanP6) / (13 : Rat)) = N3.frac (513271127246768702251918864346434723589724284724326628731607510597879593766442775063271153139637946333907691677487194770772681) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((38963746788563271681916119644809123317014478143790850723021727987593349906852700038430199541297845637123979427758636471624157 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (513271127246768702251918864346434723589724284724326628731607510597879593766442775063271153139637946333907691677487194770772681 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanH0) - ((q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanP6) / (13 : Rat))) = N3.frac (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((38963746788563271681916119644809123317014478143790850723021727987593349906852700038430199541297845637123979427758636471624157 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (513271127246768702251918864346434723589724284724326628731607510597879593766442775063271153139637946333907691677487194770772681 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9568056777829210495300908687902883872564109074034374344917196516111760506374742434858820612366545059612111822296919024282816128665496989512691761809 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanH0) + ((q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanP6) / (13 : Rat))) = N3.frac (9568056777829210495300908687902883872564109074034374344917196516111760506374742434858820612366545059612111822296919024282816128665496989512691761809) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37421110089 : Int) * 137438953472 - (4677638761 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G034082P03AtanUp - q11EdgeS000G034082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9568056777829210495300908687902883872564109074034374344917196516111760506374742434858820612366545059612111822296919024282816128665496989512691761809 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanH0) + ((q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P03AtanUp - q11EdgeS000G034082P03AtanDown)) = N3.frac (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G034082P03AtanSeries.lo = N3.frac (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fc84743997dc06c3
  have hBridge52 : q11EdgeS000G034082P03AtanSeries.hi = N3.frac (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9d8b72aeaa24b9e0
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanH0) - ((q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanP6) / (13 : Rat))) = q11EdgeS000G034082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanH0) + ((q11EdgeS000G034082P03AtanDown * q11EdgeS000G034082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P03AtanUp - q11EdgeS000G034082P03AtanDown)) = q11EdgeS000G034082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7fddd5708329456a : q11EdgeS000G034082P03AtanShifted.lo = N3.frac (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dbc66875a299fcba : q11EdgeS000G034082P03AtanShifted.hi = N3.frac (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P03AtanShifted_exact : atanS q11EdgeS000G034082P03AtanReduced = q11EdgeS000G034082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082P03AtanReduced q11EdgeS000G034082P03AtanRatio q11EdgeS000G034082P03AtanIndex q11EdgeS000G034082P03AtanSeries q11EdgeS000G034082P03AtanShifted
    q11EdgeS000G034082P03AtanIndex_exact q11EdgeS000G034082P03AtanRatio_exact q11EdgeS000G034082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P03AtanSeries.lo = N3.frac (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fc84743997dc06c3
  have hBridge5 : q11EdgeS000G034082P03AtanSeries.hi = N3.frac (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9d8b72aeaa24b9e0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G034082P03AtanSeries.lo) = N3.frac (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G034082P03AtanSeries.hi) = N3.frac (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G034082P03AtanShifted.lo = N3.frac (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7fddd5708329456a
  have hBridge17 : q11EdgeS000G034082P03AtanShifted.hi = N3.frac (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dbc66875a299fcba
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G034082P03AtanSeries.lo) = q11EdgeS000G034082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G034082P03AtanSeries.hi) = q11EdgeS000G034082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G034082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_031bbc884a403afb : q11EdgeS000G034082P03AtanPositive.lo = N3.frac (8243562203735067425550133886141798574458562129015048277635374244286177181191099485854652869204064020619655817993973321971449098900226783791857056411518661823169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d4c74c9c20f8b3a : q11EdgeS000G034082P03AtanPositive.hi = N3.frac (8243562203739946132924942102581353765595751525354158368650403144763134481407052173006249856135475673376909179436608170682064819660220563731282603435572910787788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G034082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P03AtanPositive_exact : atanP q11EdgeS000G034082P03AtanMagnitude = q11EdgeS000G034082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082P03AtanMagnitude q11EdgeS000G034082P03AtanReduced q11EdgeS000G034082P03AtanShifted q11EdgeS000G034082P03AtanPositive
    q11EdgeS000G034082P03AtanReduced_exact q11EdgeS000G034082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P03AtanMagnitude = N3.frac (556517798932062269799) (18940694481250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18940694481250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18940694481249999999 rfl
  have hInt7 : (1 : Int) * 18940694481250000000 < (556517798932062269799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537577104450812269798 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082P03AtanShifted.lo = N3.frac (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7fddd5708329456a
  have hBridge24 : q11EdgeS000G034082P03AtanShifted.hi = N3.frac (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dbc66875a299fcba
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (9568056778084995263550093159659089270425946294737185087824698406935039615922335378085914436243328464919935883317892053859021284798435006156136661649 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8243562203735067425550133886141798574458562129015048277635374244286177181191099485854652869204064020619655817993973321971449098900226783791857056411518661823169139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P03AtanShifted.hi) = N3.frac (8243562203735067425550133886141798574458562129015048277635374244286177181191099485854652869204064020619655817993973321971449098900226783791857056411518661823169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (9568056777829210491743939776082776765958311344113581710440407222972176969264702386415515027565096628423642731039228056188835825340510729751237082479 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8243562203739946132924942102581353765595751525354158368650403144763134481407052173006249856135475673376909179436608170682064819660220563731282603435572910787788173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P03AtanShifted.lo) = N3.frac (8243562203739946132924942102581353765595751525354158368650403144763134481407052173006249856135475673376909179436608170682064819660220563731282603435572910787788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082P03AtanPositive.lo = N3.frac (8243562203735067425550133886141798574458562129015048277635374244286177181191099485854652869204064020619655817993973321971449098900226783791857056411518661823169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_031bbc884a403afb
  have hBridge46 : q11EdgeS000G034082P03AtanPositive.hi = N3.frac (8243562203739946132924942102581353765595751525354158368650403144763134481407052173006249856135475673376909179436608170682064819660220563731282603435572910787788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3d4c74c9c20f8b3a
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8243562203735067425550133886141798574458562129015048277635374244286177181191099485854652869204064020619655817993973321971449098900226783791857056411518661823169139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8243562203735067425550133886141798574458562129015048277635374244286177181191099485854652869204064020619655817993973321971449098900226783791857056411518661823169139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P03AtanShifted.hi) = q11EdgeS000G034082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8243562203739946132924942102581353765595751525354158368650403144763134481407052173006249856135475673376909179436608170682064819660220563731282603435572910787788173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8243562203739946132924942102581353765595751525354158368650403144763134481407052173006249856135475673376909179436608170682064819660220563731282603435572910787788173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P03AtanShifted.lo) = q11EdgeS000G034082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082P03AtanValue_exact : atanI q11EdgeS000G034082P03AtanArgument = q11EdgeS000G034082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082P03AtanArgument q11EdgeS000G034082P03AtanMagnitude q11EdgeS000G034082P03AtanPositive q11EdgeS000G034082P03AtanValue
    q11EdgeS000G034082P03AtanMagnitude_exact q11EdgeS000G034082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P03AtanArgument = N3.frac (556517798932062269799) (18940694481250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18940694481250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18940694481249999999 rfl
  have hInt7 : (0 : Int) * 18940694481250000000 ≤ (556517798932062269799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556517798932062269799 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P03AtanPositive.lo = N3.frac (8243562203735067425550133886141798574458562129015048277635374244286177181191099485854652869204064020619655817993973321971449098900226783791857056411518661823169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_031bbc884a403afb
  have hBridge10 : q11EdgeS000G034082P03AtanPositive.hi = N3.frac (8243562203739946132924942102581353765595751525354158368650403144763134481407052173006249856135475673376909179436608170682064819660220563731282603435572910787788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3d4c74c9c20f8b3a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1689702154766 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8243562203735067425550133886141798574458562129015048277635374244286177181191099485854652869204064020619655817993973321971449098900226783791857056411518661823169139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4533201498173718993031882226910781950236376708950598613562904496163034965213282969312963818789545339676857652936889549151105465198137347895032377393967892858404864 rfl
  have hInt13 : (8243562203735067425550133886141798574458562129015048277635374244286177181191099485854652869204064020619655817993973321971449098900226783791857056411518661823169139 : Int) * 1099511627776 < ((1689702154766 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 830993884859418140092814398456694560477032842148935439875309815296501395532579699995476901291593112505698656281088406793926809600200237997524422606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G034082P03AtanPositive.lo) = N3.frac (1689702154766) 1099511627776 := root129_rdn_cert (1689702154766 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1689702154768 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8243562203739946132924942102581353765595751525354158368650403144763134481407052173006249856135475673376909179436608170682064819660220563731282603435572910787788173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4533201602258739653181836922185227137944718621053003003227514124791953977121104278897948687370528918133419495911497497242309991232717648779595483411404597911093247 rfl
  have hInt17 : (8243562203739946132924942102581353765595751525354158368650403144763134481407052173006249856135475673376909179436608170682064819660220563731282603435572910787788173 : Int) * 1099511627776 ≤ (1689702154768 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 830993780774397479942859703182249372768690930046531050210700186667582383624758390410492032710609534049136813306480458702722283565619937112961316588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G034082P03AtanPositive.hi) = N3.frac (1689702154768) 1099511627776 := root129_rup_cert (1689702154768 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082P03AtanValue.lo = N3.frac (844851077383) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G034082P03AtanValue.hi = N3.frac (105606384673) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689702154766 : Int) * 549755813888 = (844851077383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082P03AtanPositive.lo) = q11EdgeS000G034082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689702154768 : Int) * 68719476736 = (105606384673 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082P03AtanPositive.hi) = q11EdgeS000G034082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082P03 : EV := ⟨⟨((-725395867599 : Rat) / 1099511627776), ((-362697933797 : Rat) / 549755813888)⟩, ⟨((1268777575311 : Rat) / 2199023255552), ((317194393829 : Rat) / 549755813888)⟩, ⟨((844851077383 : Rat) / 549755813888), ((105606384673 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G034082P03AtU_exact : edge q11EdgeS000G034082P03U q11EdgeS000G034082Y = q11EdgeS000G034082P03 := by
  refine q11Edge082_exact q11EdgeS000G034082P03U q11EdgeS000G034082Y q11EdgeS000G034082P03LogArgument q11EdgeS000G034082P03AtanArgument q11EdgeS000G034082P03LogValue q11EdgeS000G034082P03AtanValue q11EdgeS000G034082P03
    q11EdgeS000G034082P03LogArgument_exact q11EdgeS000G034082P03AtanArgument_exact q11EdgeS000G034082P03LogValue_exact q11EdgeS000G034082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P03U = N3.frac (556517798932062269799) (312718912626338661250) := rfl
  have hBridge5 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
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
  have hInt17 : 0 < (312718912626338661250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312718912626338661249 rfl
  have hInt18 : (0 : Int) * 312718912626338661250 ≤ (556517798932062269799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556517798932062269799 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082P03LogValue.lo = N3.frac (1268777575311) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G034082P03LogValue.hi = N3.frac (317194393829) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1268777575311 : Int) * (2199023255552 : Int) = (1268777575311 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P03LogValue.lo) = N3.frac (1268777575311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317194393829 : Int) * (549755813888 : Int) = (317194393829 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P03LogValue.hi) = N3.frac (317194393829) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082P03AtanValue.lo = N3.frac (844851077383) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G034082P03AtanValue.hi = N3.frac (105606384673) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1268777575311 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-930245680241 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P03LogValue.lo) - (1 : Rat)) = N3.frac (-930245680241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312718912626338661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687676161316252681364056309760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (556517798932062269799 : Int) * (-930245680241 : Int) * (687676161316252681364056309760000 : Int) = (-517698278433780329514141225341559 : Int) * 312718912626338661250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P03LogValue.lo) - (1 : Rat))) = N3.frac (-517698278433780329514141225341559) (687676161316252681364056309760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (844851077383 : Int) * (2148988004113289629262675968 : Int) = (200025826735828809907109375 : Int) * 250175130101070929 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082P03AtanValue.lo) = N3.frac (200025826735828809907109375) (2148988004113289629262675968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687676161316252681364056309760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687676161316252681364056309760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-517698278433780329514141225341559 : Int) * 2148988004113289629262675968 + (200025826735828809907109375 : Int) * 687676161316252681364056309760000) * (687676161316252681364056309760000 : Int) = (-453690013878315110343866225341559 : Int) * 687676161316252681364056309760000 * 2148988004113289629262675968 := rfl
  have hBridge57 : ((q11EdgeS000G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P03AtanValue.lo)) = N3.frac (-453690013878315110343866225341559) (687676161316252681364056309760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317194393829 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-232561420059 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P03LogValue.hi) - (1 : Rat)) = N3.frac (-232561420059) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312718912626338661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171919040329063170341014077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (556517798932062269799 : Int) * (-232561420059 : Int) * (171919040329063170341014077440000 : Int) = (-129424569607749435129870228498141 : Int) * 312718912626338661250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P03LogValue.hi) - (1 : Rat))) = N3.frac (-129424569607749435129870228498141) (171919040329063170341014077440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268623500514161203657834496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (105606384673 : Int) * (268623500514161203657834496 : Int) = (25003228342008196073515625 : Int) * 250175130101070929 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082P03AtanValue.hi) = N3.frac (25003228342008196073515625) (268623500514161203657834496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171919040329063170341014077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268623500514161203657834496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171919040329063170341014077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-129424569607749435129870228498141 : Int) * 268623500514161203657834496 + (25003228342008196073515625 : Int) * 171919040329063170341014077440000) * (171919040329063170341014077440000 : Int) = (-113422503468864189642820228498141 : Int) * 171919040329063170341014077440000 * 268623500514161203657834496 := rfl
  have hBridge77 : ((q11EdgeS000G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P03AtanValue.hi)) = N3.frac (-113422503468864189642820228498141) (171919040329063170341014077440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687676161316252681364056309760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-725395867599 : Int) * 687676161316252681364056309760000 ≤ (-453690013878315110343866225341559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90717855148317069759133794697216 rfl
  have hInt80 : (-453690013878315110343866225341559 : Int) * 1099511627776 < ((-725395867599 : Int)+1) * 687676161316252681364056309760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596958306167935611604922515062783 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P03AtanValue.lo))) = N3.frac (-725395867599) 1099511627776 := root129_rdn_cert (-725395867599 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171919040329063170341014077440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-725395867594 : Int)-1) * 171919040329063170341014077440000 < (-113422503468864189642820228498141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120701055028749249366041856835583 rfl
  have hInt84 : (-113422503468864189642820228498141 : Int) * 1099511627776 ≤ (-725395867594 : Int) * 171919040329063170341014077440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51217985300313920974972220604416 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P03AtanValue.hi))) = N3.frac (-725395867594) 1099511627776 := root129_rup_cert (-725395867594 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082P03.g.lo = N3.frac (-725395867599) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-725395867599 : Int) * 1099511627776 = (-725395867599 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P03AtanValue.lo))) = q11EdgeS000G034082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082P03.g.hi = N3.frac (-362697933797) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-725395867594 : Int) * 549755813888 = (-362697933797 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P03AtanValue.hi))) = q11EdgeS000G034082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082P03.l.lo = N3.frac (1268777575311) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1268777575311 : Int) * 2199023255552 = (1268777575311 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P03LogValue.lo) = q11EdgeS000G034082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082P03.l.hi = N3.frac (317194393829) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317194393829 : Int) * 549755813888 = (317194393829 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P03LogValue.hi) = q11EdgeS000G034082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082P03.a.lo = N3.frac (844851077383) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (844851077383 : Int) * 549755813888 = (844851077383 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G034082P03AtanValue.lo = q11EdgeS000G034082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082P03.a.hi = N3.frac (105606384673) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (105606384673 : Int) * 68719476736 = (105606384673 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G034082P03AtanValue.hi = q11EdgeS000G034082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082P03_exact : edge (q11EdgeS000G034082X - pinnedEdge 3) q11EdgeS000G034082Y = q11EdgeS000G034082P03 := by
  rw [q11EdgeS000G034082P03U_exact]
  exact q11EdgeS000G034082P03AtU_exact

end Li2Lean.P0.Q11Data
end
