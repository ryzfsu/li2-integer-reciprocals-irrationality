/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G026.Coordinates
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
def q11EdgeS003G026082F00U : Rat := ((911191873331768440509 : Rat) / 320910158181156205000)
def q11EdgeS003G026082F00LogArgument : Rat := ((844053039562670434604596114831773872179081 : Rat) / 102983329623854696771278350610002025000000)
def q11EdgeS003G026082F00AtanArgument : Rat := ((911191873331768440509 : Rat) / 117398507387500000000)
theorem q11EdgeS003G026082F00U_exact : q11EdgeS003G026082X + frequencyEdge 0 = q11EdgeS003G026082F00U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750736794241190338009 : Int) * 2 + (1 : Int) * 320910158181156205000) * (320910158181156205000 : Int) = (911191873331768440509 : Int) * 320910158181156205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G026082X + frequencyEdge 0) = N3.frac (911191873331768440509) (320910158181156205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082F00U = N3.frac (911191873331768440509) (320910158181156205000) := rfl
  have hInt9 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (911191873331768440509 : Int) * 320910158181156205000 = (911191873331768440509 : Int) * 320910158181156205000 := rfl
  have hBridge12 : (q11EdgeS003G026082X + frequencyEdge 0) = q11EdgeS003G026082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G026082F00LogArgument_exact : q11EdgeS003G026082F00U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082F00LogArgument := by
  have hBridge1 : q11EdgeS003G026082F00U = N3.frac (911191873331768440509) (320910158181156205000) := rfl
  have hInt2 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (911191873331768440509 : Int) * (911191873331768440509 : Int) * (102983329623854696771278350610002025000000 : Int) = (830270630025857542529439864831773872179081 : Int) * 320910158181156205000 * 320910158181156205000 := rfl
  have hBridge6 : (q11EdgeS003G026082F00U * q11EdgeS003G026082F00U) = N3.frac (830270630025857542529439864831773872179081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F00U ^ 2) = (q11EdgeS003G026082F00U * q11EdgeS003G026082F00U) := pow_two q11EdgeS003G026082F00U
  have hBridge8 : (q11EdgeS003G026082F00U ^ 2) = N3.frac (830270630025857542529439864831773872179081) (102983329623854696771278350610002025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt10 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23479701477500000 : Int) * (23479701477500000 : Int) * (4119333184954187870851134024400081 : Int) = (551296381472515683006250000000000 : Int) * 64182031636231241 * 64182031636231241 := rfl
  have hBridge14 : (q11EdgeS003G026082Y * q11EdgeS003G026082Y) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G026082Y ^ 2) = (q11EdgeS003G026082Y * q11EdgeS003G026082Y) := pow_two q11EdgeS003G026082Y
  have hBridge16 : (q11EdgeS003G026082Y ^ 2) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := hBridge15.trans hBridge14
  have hInt17 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((830270630025857542529439864831773872179081 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 102983329623854696771278350610002025000000) * (102983329623854696771278350610002025000000 : Int) = (844053039562670434604596114831773872179081 : Int) * 102983329623854696771278350610002025000000 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082F00U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (844053039562670434604596114831773872179081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082F00LogArgument = N3.frac (844053039562670434604596114831773872179081) (102983329623854696771278350610002025000000) := rfl
  have hInt23 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (844053039562670434604596114831773872179081 : Int) * 102983329623854696771278350610002025000000 = (844053039562670434604596114831773872179081 : Int) * 102983329623854696771278350610002025000000 := rfl
  have hBridge26 : ((q11EdgeS003G026082F00U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082F00AtanArgument_exact : q11EdgeS003G026082F00U / q11EdgeS003G026082Y = q11EdgeS003G026082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G026082F00U = N3.frac (911191873331768440509) (320910158181156205000) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (911191873331768440509 : Int) * 64182031636231241 * (117398507387500000000 : Int) = (911191873331768440509 : Int) * 320910158181156205000 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082F00U / q11EdgeS003G026082Y) = N3.frac (911191873331768440509) (117398507387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082F00AtanArgument = N3.frac (911191873331768440509) (117398507387500000000) := rfl
  have hInt10 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (911191873331768440509 : Int) * 117398507387500000000 = (911191873331768440509 : Int) * 117398507387500000000 := rfl
  have hBridge13 : (q11EdgeS003G026082F00U / q11EdgeS003G026082Y) = q11EdgeS003G026082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082F00LogK : Int := 3
def q11EdgeS003G026082F00LogDown : Rat := ((563225945675 : Rat) / 549755813888)
def q11EdgeS003G026082F00LogUp : Rat := ((1126451891351 : Rat) / 1099511627776)
def q11EdgeS003G026082F00LogY : Rat := ((13470131787 : Rat) / 1112981759563)
theorem q11EdgeS003G026082F00LogK_exact : logRed q11EdgeS003G026082F00LogArgument = q11EdgeS003G026082F00LogK := by
  have hBridge1 : q11EdgeS003G026082F00LogArgument = N3.frac (844053039562670434604596114831773872179081) (102983329623854696771278350610002025000000) := rfl
  have hInt2 : (102983329623854696771278350610002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-48391428309353092684480381195944929684679 : Int) * 844053039562670434604596114831773872179081 + (396616931133166230195459964465567633493758 : Int) * 102983329623854696771278350610002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082F00LogArgument.num = (844053039562670434604596114831773872179081 : Int) ∧ q11EdgeS003G026082F00LogArgument.den = (102983329623854696771278350610002025000000 : Nat) := N3.canonical hInt2 (-48391428309353092684480381195944929684679) (396616931133166230195459964465567633493758) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 844053039562670434604596114831773872179081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (844053039562670434604596114831773872179081 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 844053039562670434604596114831773872179081 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 102983329623854696771278350610002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (102983329623854696771278350610002025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 102983329623854696771278350610002025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (823866636990837574170226804880016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (844053039562670434604596114831773872179081 : Int) * 1 * (823866636990837574170226804880016200000000 : Int) = (844053039562670434604596114831773872179081 : Int) * 102983329623854696771278350610002025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G026082F00LogArgument / pow2z (3 : Int)) = N3.frac (844053039562670434604596114831773872179081) (823866636990837574170226804880016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (823866636990837574170226804880016200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823866636990837574170226804880016199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (844053039562670434604596114831773872179081 : Int) * 3 ≤ (4 : Int) * 823866636990837574170226804880016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 763307429275338992867118875024743183462757 rfl
  have hBridge42 : (q11EdgeS003G026082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (823866636990837574170226804880016200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823866636990837574170226804880016199999999 rfl
  have hInt45 : (2 : Int) * 823866636990837574170226804880016200000000 ≤ (844053039562670434604596114831773872179081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 884425844706336155473334734735289216537243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G026082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G026082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 844053039562670434604596114831773872179081 : Int) - (Nat.log2 102983329623854696771278350610002025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G026082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G026082F00LogDown_exact : rdn (q11EdgeS003G026082F00LogArgument / pow2z q11EdgeS003G026082F00LogK) = q11EdgeS003G026082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G026082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G026082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F00LogArgument = N3.frac (844053039562670434604596114831773872179081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (823866636990837574170226804880016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (844053039562670434604596114831773872179081 : Int) * 1 * (823866636990837574170226804880016200000000 : Int) = (844053039562670434604596114831773872179081 : Int) * 102983329623854696771278350610002025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F00LogArgument / pow2z q11EdgeS003G026082F00LogK) = N3.frac (844053039562670434604596114831773872179081) (823866636990837574170226804880016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (823866636990837574170226804880016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1126451891350 : Int) * 823866636990837574170226804880016200000000 ≤ (844053039562670434604596114831773872179081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 339438672830941934167448296528040485753856 rfl
  have hInt18 : (844053039562670434604596114831773872179081 : Int) * 1099511627776 < ((1126451891350 : Int)+1) * 823866636990837574170226804880016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 484427964159895640002778508351975714246143 rfl
  have hBridge19 : (rdn (q11EdgeS003G026082F00LogArgument / pow2z q11EdgeS003G026082F00LogK)) = N3.frac (1126451891350) 1099511627776 := root129_rdn_cert (1126451891350 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082F00LogDown = N3.frac (563225945675) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126451891350 : Int) * 549755813888 = (563225945675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G026082F00LogArgument / pow2z q11EdgeS003G026082F00LogK)) = q11EdgeS003G026082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082F00LogUp_exact : rup (q11EdgeS003G026082F00LogArgument / pow2z q11EdgeS003G026082F00LogK) = q11EdgeS003G026082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G026082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G026082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F00LogArgument = N3.frac (844053039562670434604596114831773872179081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (823866636990837574170226804880016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (844053039562670434604596114831773872179081 : Int) * 1 * (823866636990837574170226804880016200000000 : Int) = (844053039562670434604596114831773872179081 : Int) * 102983329623854696771278350610002025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F00LogArgument / pow2z q11EdgeS003G026082F00LogK) = N3.frac (844053039562670434604596114831773872179081) (823866636990837574170226804880016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (823866636990837574170226804880016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1126451891351 : Int)-1) * 823866636990837574170226804880016200000000 < (844053039562670434604596114831773872179081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339438672830941934167448296528040485753855 rfl
  have hInt18 : (844053039562670434604596114831773872179081 : Int) * 1099511627776 ≤ (1126451891351 : Int) * 823866636990837574170226804880016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 484427964159895640002778508351975714246144 rfl
  have hBridge19 : (rup (q11EdgeS003G026082F00LogArgument / pow2z q11EdgeS003G026082F00LogK)) = N3.frac (1126451891351) 1099511627776 := root129_rup_cert (1126451891351 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082F00LogUp = N3.frac (1126451891351) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126451891351 : Int) * 1099511627776 = (1126451891351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G026082F00LogArgument / pow2z q11EdgeS003G026082F00LogK)) = q11EdgeS003G026082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082F00LogY_exact : logCoordinate q11EdgeS003G026082F00LogDown = q11EdgeS003G026082F00LogY := by
  have hBridge1 : q11EdgeS003G026082F00LogDown = N3.frac (563225945675) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((563225945675 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (13470131787 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082F00LogDown - (1 : Rat)) = N3.frac (13470131787) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((563225945675 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1112981759563 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082F00LogDown + (1 : Rat)) = N3.frac (1112981759563) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13470131787 : Int) * 549755813888 * (1112981759563 : Int) = (13470131787 : Int) * 549755813888 * (1112981759563 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082F00LogDown - (1 : Rat)) / (q11EdgeS003G026082F00LogDown + (1 : Rat))) = N3.frac (13470131787) (1112981759563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082F00LogDown = ((q11EdgeS003G026082F00LogDown - (1 : Rat)) / (q11EdgeS003G026082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082F00LogDown = N3.frac (13470131787) (1112981759563) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082F00LogY = N3.frac (13470131787) (1112981759563) := rfl
  have hInt23 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13470131787 : Int) * 1112981759563 = (13470131787 : Int) * 1112981759563 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082F00LogDown = q11EdgeS003G026082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082F00LogH0 : Rat := ((160422161532249575695532312146211986761278225724877064795864307657200616223181271024520955486621254094596144158774175712884 : Rat) / 160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695)
def q11EdgeS003G026082F00LogH1 : Rat := ((129510575954095475717755707712358338136508610470857927523998783104698989320164784043887745913852343 : Rat) / 388497580858217909813067173877791053778964035411819539879227107711543148346349472467881654463320965)
def q11EdgeS003G026082F00LogH2 : Rat := ((20910595808571706627887558730903406339494167865576909859365922639521057184 : Rat) / 104542039982688788753960958242652624879947495885845975698861661613343676495)
def q11EdgeS003G026082F00LogH3 : Rat := ((16880851640629994353506853763656620967817094589831 : Rat) / 118152499221015056611012625298934682843591602999997)
def q11EdgeS003G026082F00LogH4 : Rat := ((13627645368372699291780980 : Rat) / 122634111314875202653145931)
def q11EdgeS003G026082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082F00LogP1 : Rat := ((181444450359147813369 : Rat) / 1238728397119951541950969)
def q11EdgeS003G026082F00LogP2 : Rat := ((32922088566133255059868855947734055130161 : Rat) / 1534448041831364371571592536349801075890800038961)
def q11EdgeS003G026082F00LogP3 : Rat := ((5973530264557233211114936741792089176894077106782619830922409 : Rat) / 1900764363321614340981108331684593179635409016106290467252030211151703209)
def q11EdgeS003G026082F00LogP4 : Rat := ((1083863915556322006121757972623773512401884715201522556609069324769049682651885921 : Rat) / 2354530793080108544321619235622976083508872941889815393207437016433594838462724075562919117959521)
def q11EdgeS003G026082F00LogP5 : Rat := ((196661092422230645685274520038520449724398971797784598065576589030269364036383486851136651751186677849 : Rat) / 2916624155281691148894519798290857229507488313688025112365009345142018448641139335499450745490282201289435950258708725849)
def q11EdgeS003G026082F00LogP6 : Rat := ((35683063821581208597712460470650660248321816186922927023405845363191637329850176007524098713161095298289728050391778363281 : Rat) / 3612905164873421925036678130541629562096742187262272608489529564652260828739491906022173977716323004596629654255830199193189310570308061620897681)
theorem q11EdgeS003G026082F00LogH6_exact : hsum (q11EdgeS003G026082F00LogY ^ 2) 6 0 = q11EdgeS003G026082F00LogH6 := by
  have hBridge1 : q11EdgeS003G026082F00LogY = N3.frac (13470131787) (1112981759563) := rfl
  have hInt2 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13470131787 : Int) * (13470131787 : Int) * (1238728397119951541950969 : Int) = (181444450359147813369 : Int) * 1112981759563 * 1112981759563 := rfl
  have hBridge6 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) = N3.frac (181444450359147813369) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F00LogY ^ 2) = (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) := pow_two q11EdgeS003G026082F00LogY
  have hBridge8 : (q11EdgeS003G026082F00LogY ^ 2) = N3.frac (181444450359147813369) (1238728397119951541950969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082F00LogH5_exact : hsum (q11EdgeS003G026082F00LogY ^ 2) 5 1 = q11EdgeS003G026082F00LogH5 := by
  have hBridge1 : q11EdgeS003G026082F00LogY = N3.frac (13470131787) (1112981759563) := rfl
  have hInt2 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13470131787 : Int) * (13470131787 : Int) * (1238728397119951541950969 : Int) = (181444450359147813369 : Int) * 1112981759563 * 1112981759563 := rfl
  have hBridge6 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) = N3.frac (181444450359147813369) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F00LogY ^ 2) = (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) := pow_two q11EdgeS003G026082F00LogY
  have hBridge8 : (q11EdgeS003G026082F00LogY ^ 2) = N3.frac (181444450359147813369) (1238728397119951541950969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (181444450359147813369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1238728397119951541950969 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH6)) = q11EdgeS003G026082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F00LogY ^ 2) 5 0 q11EdgeS003G026082F00LogH6 q11EdgeS003G026082F00LogH5 q11EdgeS003G026082F00LogH6_exact hBridge32
theorem q11EdgeS003G026082F00LogH4_exact : hsum (q11EdgeS003G026082F00LogY ^ 2) 4 2 = q11EdgeS003G026082F00LogH4 := by
  have hBridge1 : q11EdgeS003G026082F00LogY = N3.frac (13470131787) (1112981759563) := rfl
  have hInt2 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13470131787 : Int) * (13470131787 : Int) * (1238728397119951541950969 : Int) = (181444450359147813369 : Int) * 1112981759563 * 1112981759563 := rfl
  have hBridge6 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) = N3.frac (181444450359147813369) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F00LogY ^ 2) = (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) := pow_two q11EdgeS003G026082F00LogY
  have hBridge8 : (q11EdgeS003G026082F00LogY ^ 2) = N3.frac (181444450359147813369) (1238728397119951541950969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F00LogH4 = N3.frac (13627645368372699291780980) (122634111314875202653145931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13626012368319466961460659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (181444450359147813369 : Int) * (1 : Int) * (13626012368319466961460659 : Int) = (181444450359147813369 : Int) * 1238728397119951541950969 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH5) = N3.frac (181444450359147813369) (13626012368319466961460659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13626012368319466961460659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122634111314875202653145931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13626012368319466961460659 + (181444450359147813369 : Int) * 9) * (122634111314875202653145931 : Int) = (13627645368372699291780980 : Int) * 9 * 13626012368319466961460659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH5)) = N3.frac (13627645368372699291780980) (122634111314875202653145931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122634111314875202653145931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122634111314875202653145931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13627645368372699291780980 : Int) * 122634111314875202653145931 = (13627645368372699291780980 : Int) * 122634111314875202653145931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH5)) = q11EdgeS003G026082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F00LogY ^ 2) 4 1 q11EdgeS003G026082F00LogH5 q11EdgeS003G026082F00LogH4 q11EdgeS003G026082F00LogH5_exact hBridge32
theorem q11EdgeS003G026082F00LogH3_exact : hsum (q11EdgeS003G026082F00LogY ^ 2) 3 3 = q11EdgeS003G026082F00LogH3 := by
  have hBridge1 : q11EdgeS003G026082F00LogY = N3.frac (13470131787) (1112981759563) := rfl
  have hInt2 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13470131787 : Int) * (13470131787 : Int) * (1238728397119951541950969 : Int) = (181444450359147813369 : Int) * 1112981759563 * 1112981759563 := rfl
  have hBridge6 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) = N3.frac (181444450359147813369) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F00LogY ^ 2) = (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) := pow_two q11EdgeS003G026082F00LogY
  have hBridge8 : (q11EdgeS003G026082F00LogY ^ 2) = N3.frac (181444450359147813369) (1238728397119951541950969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F00LogH3 = N3.frac (16880851640629994353506853763656620967817094589831) (118152499221015056611012625298934682843591602999997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F00LogH4 = N3.frac (13627645368372699291780980) (122634111314875202653145931) := rfl
  have hInt19 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122634111314875202653145931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16878928460145008087287517899847811834798800428571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (181444450359147813369 : Int) * (13627645368372699291780980 : Int) * (16878928460145008087287517899847811834798800428571 : Int) = (274740069283752317047980544115590431184880180 : Int) * 1238728397119951541950969 * 122634111314875202653145931 := rfl
  have hBridge23 : ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH4) = N3.frac (274740069283752317047980544115590431184880180) (16878928460145008087287517899847811834798800428571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16878928460145008087287517899847811834798800428571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118152499221015056611012625298934682843591602999997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16878928460145008087287517899847811834798800428571 + (274740069283752317047980544115590431184880180 : Int) * 7) * (118152499221015056611012625298934682843591602999997 : Int) = (16880851640629994353506853763656620967817094589831 : Int) * 7 * 16878928460145008087287517899847811834798800428571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH4)) = N3.frac (16880851640629994353506853763656620967817094589831) (118152499221015056611012625298934682843591602999997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118152499221015056611012625298934682843591602999997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118152499221015056611012625298934682843591602999997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16880851640629994353506853763656620967817094589831 : Int) * 118152499221015056611012625298934682843591602999997 = (16880851640629994353506853763656620967817094589831 : Int) * 118152499221015056611012625298934682843591602999997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH4)) = q11EdgeS003G026082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F00LogY ^ 2) 3 2 q11EdgeS003G026082F00LogH4 q11EdgeS003G026082F00LogH3 q11EdgeS003G026082F00LogH4_exact hBridge32
theorem q11EdgeS003G026082F00LogH2_exact : hsum (q11EdgeS003G026082F00LogY ^ 2) 2 4 = q11EdgeS003G026082F00LogH2 := by
  have hBridge1 : q11EdgeS003G026082F00LogY = N3.frac (13470131787) (1112981759563) := rfl
  have hInt2 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13470131787 : Int) * (13470131787 : Int) * (1238728397119951541950969 : Int) = (181444450359147813369 : Int) * 1112981759563 * 1112981759563 := rfl
  have hBridge6 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) = N3.frac (181444450359147813369) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F00LogY ^ 2) = (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) := pow_two q11EdgeS003G026082F00LogY
  have hBridge8 : (q11EdgeS003G026082F00LogY ^ 2) = N3.frac (181444450359147813369) (1238728397119951541950969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F00LogH2 = N3.frac (20910595808571706627887558730903406339494167865576909859365922639521057184) (104542039982688788753960958242652624879947495885845975698861661613343676495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F00LogH3 = N3.frac (16880851640629994353506853763656620967817094589831) (118152499221015056611012625298934682843591602999997) := rfl
  have hInt19 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118152499221015056611012625298934682843591602999997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20908407996537757750792191648530524975989499177169195139772332322668735299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (181444450359147813369 : Int) * (16880851640629994353506853763656620967817094589831 : Int) * (20908407996537757750792191648530524975989499177169195139772332322668735299 : Int) = (437562406789775419073416474576272700933737681542943918718063370464377 : Int) * 1238728397119951541950969 * 118152499221015056611012625298934682843591602999997 := rfl
  have hBridge23 : ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH3) = N3.frac (437562406789775419073416474576272700933737681542943918718063370464377) (20908407996537757750792191648530524975989499177169195139772332322668735299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20908407996537757750792191648530524975989499177169195139772332322668735299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104542039982688788753960958242652624879947495885845975698861661613343676495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20908407996537757750792191648530524975989499177169195139772332322668735299 + (437562406789775419073416474576272700933737681542943918718063370464377 : Int) * 5) * (104542039982688788753960958242652624879947495885845975698861661613343676495 : Int) = (20910595808571706627887558730903406339494167865576909859365922639521057184 : Int) * 5 * 20908407996537757750792191648530524975989499177169195139772332322668735299 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH3)) = N3.frac (20910595808571706627887558730903406339494167865576909859365922639521057184) (104542039982688788753960958242652624879947495885845975698861661613343676495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104542039982688788753960958242652624879947495885845975698861661613343676495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104542039982688788753960958242652624879947495885845975698861661613343676495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20910595808571706627887558730903406339494167865576909859365922639521057184 : Int) * 104542039982688788753960958242652624879947495885845975698861661613343676495 = (20910595808571706627887558730903406339494167865576909859365922639521057184 : Int) * 104542039982688788753960958242652624879947495885845975698861661613343676495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH3)) = q11EdgeS003G026082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F00LogY ^ 2) 2 3 q11EdgeS003G026082F00LogH3 q11EdgeS003G026082F00LogH2 q11EdgeS003G026082F00LogH3_exact hBridge32
theorem q11EdgeS003G026082F00LogH1_exact : hsum (q11EdgeS003G026082F00LogY ^ 2) 1 5 = q11EdgeS003G026082F00LogH1 := by
  have hBridge1 : q11EdgeS003G026082F00LogY = N3.frac (13470131787) (1112981759563) := rfl
  have hInt2 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13470131787 : Int) * (13470131787 : Int) * (1238728397119951541950969 : Int) = (181444450359147813369 : Int) * 1112981759563 * 1112981759563 := rfl
  have hBridge6 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) = N3.frac (181444450359147813369) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F00LogY ^ 2) = (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) := pow_two q11EdgeS003G026082F00LogY
  have hBridge8 : (q11EdgeS003G026082F00LogY ^ 2) = N3.frac (181444450359147813369) (1238728397119951541950969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F00LogH1 = N3.frac (129510575954095475717755707712358338136508610470857927523998783104698989320164784043887745913852343) (388497580858217909813067173877791053778964035411819539879227107711543148346349472467881654463320965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F00LogH2 = N3.frac (20910595808571706627887558730903406339494167865576909859365922639521057184) (104542039982688788753960958242652624879947495885845975698861661613343676495) := rfl
  have hInt19 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104542039982688788753960958242652624879947495885845975698861661613343676495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129499193619405969937689057959263684592988011803939846626409035903847716115449824155960551487773655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (181444450359147813369 : Int) * (20910595808571706627887558730903406339494167865576909859365922639521057184 : Int) * (129499193619405969937689057959263684592988011803939846626409035903847716115449824155960551487773655 : Int) = (3794111563168593355549917698217847840199555639360299196582400283757734904986629309064808692896 : Int) * 1238728397119951541950969 * 104542039982688788753960958242652624879947495885845975698861661613343676495 := rfl
  have hBridge23 : ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH2) = N3.frac (3794111563168593355549917698217847840199555639360299196582400283757734904986629309064808692896) (129499193619405969937689057959263684592988011803939846626409035903847716115449824155960551487773655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129499193619405969937689057959263684592988011803939846626409035903847716115449824155960551487773655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (388497580858217909813067173877791053778964035411819539879227107711543148346349472467881654463320965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129499193619405969937689057959263684592988011803939846626409035903847716115449824155960551487773655 + (3794111563168593355549917698217847840199555639360299196582400283757734904986629309064808692896 : Int) * 3) * (388497580858217909813067173877791053778964035411819539879227107711543148346349472467881654463320965 : Int) = (129510575954095475717755707712358338136508610470857927523998783104698989320164784043887745913852343 : Int) * 3 * 129499193619405969937689057959263684592988011803939846626409035903847716115449824155960551487773655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH2)) = N3.frac (129510575954095475717755707712358338136508610470857927523998783104698989320164784043887745913852343) (388497580858217909813067173877791053778964035411819539879227107711543148346349472467881654463320965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (388497580858217909813067173877791053778964035411819539879227107711543148346349472467881654463320965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (388497580858217909813067173877791053778964035411819539879227107711543148346349472467881654463320965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129510575954095475717755707712358338136508610470857927523998783104698989320164784043887745913852343 : Int) * 388497580858217909813067173877791053778964035411819539879227107711543148346349472467881654463320965 = (129510575954095475717755707712358338136508610470857927523998783104698989320164784043887745913852343 : Int) * 388497580858217909813067173877791053778964035411819539879227107711543148346349472467881654463320965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH2)) = q11EdgeS003G026082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F00LogY ^ 2) 1 4 q11EdgeS003G026082F00LogH2 q11EdgeS003G026082F00LogH1 q11EdgeS003G026082F00LogH2_exact hBridge32
theorem q11EdgeS003G026082F00LogH0_exact : hsum (q11EdgeS003G026082F00LogY ^ 2) 0 6 = q11EdgeS003G026082F00LogH0 := by
  have hBridge1 : q11EdgeS003G026082F00LogY = N3.frac (13470131787) (1112981759563) := rfl
  have hInt2 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13470131787 : Int) * (13470131787 : Int) * (1238728397119951541950969 : Int) = (181444450359147813369 : Int) * 1112981759563 * 1112981759563 := rfl
  have hBridge6 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) = N3.frac (181444450359147813369) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F00LogY ^ 2) = (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) := pow_two q11EdgeS003G026082F00LogY
  have hBridge8 : (q11EdgeS003G026082F00LogY ^ 2) = N3.frac (181444450359147813369) (1238728397119951541950969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F00LogH0 = N3.frac (160422161532249575695532312146211986761278225724877064795864307657200616223181271024520955486621254094596144158774175712884) (160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F00LogH1 = N3.frac (129510575954095475717755707712358338136508610470857927523998783104698989320164784043887745913852343) (388497580858217909813067173877791053778964035411819539879227107711543148346349472467881654463320965) := rfl
  have hInt19 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (388497580858217909813067173877791053778964035411819539879227107711543148346349472467881654463320965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (181444450359147813369 : Int) * (129510575954095475717755707712358338136508610470857927523998783104698989320164784043887745913852343 : Int) * (160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695 : Int) = (7832991756562506333723240214839138366368472035683615788793674389601547918607572051164484655733023677166894545195791189 : Int) * 1238728397119951541950969 * 388497580858217909813067173877791053778964035411819539879227107711543148346349472467881654463320965 := rfl
  have hBridge23 : ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH1) = N3.frac (7832991756562506333723240214839138366368472035683615788793674389601547918607572051164484655733023677166894545195791189) (160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695 + (7832991756562506333723240214839138366368472035683615788793674389601547918607572051164484655733023677166894545195791189 : Int) * 1) * (160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695 : Int) = (160422161532249575695532312146211986761278225724877064795864307657200616223181271024520955486621254094596144158774175712884 : Int) * 1 * 160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH1)) = N3.frac (160422161532249575695532312146211986761278225724877064795864307657200616223181271024520955486621254094596144158774175712884) (160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160422161532249575695532312146211986761278225724877064795864307657200616223181271024520955486621254094596144158774175712884 : Int) * 160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695 = (160422161532249575695532312146211986761278225724877064795864307657200616223181271024520955486621254094596144158774175712884 : Int) * 160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082F00LogY ^ 2) * q11EdgeS003G026082F00LogH1)) = q11EdgeS003G026082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F00LogY ^ 2) 0 5 q11EdgeS003G026082F00LogH1 q11EdgeS003G026082F00LogH0 q11EdgeS003G026082F00LogH1_exact hBridge32
theorem q11EdgeS003G026082F00LogP0_exact : (q11EdgeS003G026082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082F00LogP0 := by
  have hBridge1 : q11EdgeS003G026082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082F00LogP1_exact : (q11EdgeS003G026082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082F00LogP1 := by
  have hBridge1 : q11EdgeS003G026082F00LogP1 = N3.frac (181444450359147813369) (1238728397119951541950969) := rfl
  have hBridge2 : q11EdgeS003G026082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082F00LogY = N3.frac (13470131787) (1112981759563) := rfl
  have hInt4 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13470131787 : Int) * (13470131787 : Int) * (1238728397119951541950969 : Int) = (181444450359147813369 : Int) * 1112981759563 * 1112981759563 := rfl
  have hBridge8 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) = N3.frac (181444450359147813369) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F00LogY ^ 2) = (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) := pow_two q11EdgeS003G026082F00LogY
  have hBridge10 : (q11EdgeS003G026082F00LogY ^ 2) = N3.frac (181444450359147813369) (1238728397119951541950969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (181444450359147813369 : Int) * (1238728397119951541950969 : Int) = (181444450359147813369 : Int) * 1 * 1238728397119951541950969 := rfl
  have hBridge15 : (q11EdgeS003G026082F00LogP0 * (q11EdgeS003G026082F00LogY ^ 2)) = N3.frac (181444450359147813369) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (181444450359147813369 : Int) * 1238728397119951541950969 = (181444450359147813369 : Int) * 1238728397119951541950969 := rfl
  have hBridge19 : (q11EdgeS003G026082F00LogP0 * (q11EdgeS003G026082F00LogY ^ 2)) = q11EdgeS003G026082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F00LogY ^ 2) 0 q11EdgeS003G026082F00LogP0 q11EdgeS003G026082F00LogP1 q11EdgeS003G026082F00LogP0_exact hBridge19
theorem q11EdgeS003G026082F00LogP2_exact : (q11EdgeS003G026082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082F00LogP2 := by
  have hBridge1 : q11EdgeS003G026082F00LogP2 = N3.frac (32922088566133255059868855947734055130161) (1534448041831364371571592536349801075890800038961) := rfl
  have hBridge2 : q11EdgeS003G026082F00LogP1 = N3.frac (181444450359147813369) (1238728397119951541950969) := rfl
  have hBridge3 : q11EdgeS003G026082F00LogY = N3.frac (13470131787) (1112981759563) := rfl
  have hInt4 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13470131787 : Int) * (13470131787 : Int) * (1238728397119951541950969 : Int) = (181444450359147813369 : Int) * 1112981759563 * 1112981759563 := rfl
  have hBridge8 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) = N3.frac (181444450359147813369) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F00LogY ^ 2) = (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) := pow_two q11EdgeS003G026082F00LogY
  have hBridge10 : (q11EdgeS003G026082F00LogY ^ 2) = N3.frac (181444450359147813369) (1238728397119951541950969) := hBridge9.trans hBridge8
  have hInt11 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1534448041831364371571592536349801075890800038961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (181444450359147813369 : Int) * (181444450359147813369 : Int) * (1534448041831364371571592536349801075890800038961 : Int) = (32922088566133255059868855947734055130161 : Int) * 1238728397119951541950969 * 1238728397119951541950969 := rfl
  have hBridge15 : (q11EdgeS003G026082F00LogP1 * (q11EdgeS003G026082F00LogY ^ 2)) = N3.frac (32922088566133255059868855947734055130161) (1534448041831364371571592536349801075890800038961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1534448041831364371571592536349801075890800038961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1534448041831364371571592536349801075890800038961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32922088566133255059868855947734055130161 : Int) * 1534448041831364371571592536349801075890800038961 = (32922088566133255059868855947734055130161 : Int) * 1534448041831364371571592536349801075890800038961 := rfl
  have hBridge19 : (q11EdgeS003G026082F00LogP1 * (q11EdgeS003G026082F00LogY ^ 2)) = q11EdgeS003G026082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F00LogY ^ 2) 1 q11EdgeS003G026082F00LogP1 q11EdgeS003G026082F00LogP2 q11EdgeS003G026082F00LogP1_exact hBridge19
theorem q11EdgeS003G026082F00LogP3_exact : (q11EdgeS003G026082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082F00LogP3 := by
  have hBridge1 : q11EdgeS003G026082F00LogP3 = N3.frac (5973530264557233211114936741792089176894077106782619830922409) (1900764363321614340981108331684593179635409016106290467252030211151703209) := rfl
  have hBridge2 : q11EdgeS003G026082F00LogP2 = N3.frac (32922088566133255059868855947734055130161) (1534448041831364371571592536349801075890800038961) := rfl
  have hBridge3 : q11EdgeS003G026082F00LogY = N3.frac (13470131787) (1112981759563) := rfl
  have hInt4 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13470131787 : Int) * (13470131787 : Int) * (1238728397119951541950969 : Int) = (181444450359147813369 : Int) * 1112981759563 * 1112981759563 := rfl
  have hBridge8 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) = N3.frac (181444450359147813369) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F00LogY ^ 2) = (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) := pow_two q11EdgeS003G026082F00LogY
  have hBridge10 : (q11EdgeS003G026082F00LogY ^ 2) = N3.frac (181444450359147813369) (1238728397119951541950969) := hBridge9.trans hBridge8
  have hInt11 : (1534448041831364371571592536349801075890800038961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1900764363321614340981108331684593179635409016106290467252030211151703209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32922088566133255059868855947734055130161 : Int) * (181444450359147813369 : Int) * (1900764363321614340981108331684593179635409016106290467252030211151703209 : Int) = (5973530264557233211114936741792089176894077106782619830922409 : Int) * 1534448041831364371571592536349801075890800038961 * 1238728397119951541950969 := rfl
  have hBridge15 : (q11EdgeS003G026082F00LogP2 * (q11EdgeS003G026082F00LogY ^ 2)) = N3.frac (5973530264557233211114936741792089176894077106782619830922409) (1900764363321614340981108331684593179635409016106290467252030211151703209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1900764363321614340981108331684593179635409016106290467252030211151703209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1900764363321614340981108331684593179635409016106290467252030211151703209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5973530264557233211114936741792089176894077106782619830922409 : Int) * 1900764363321614340981108331684593179635409016106290467252030211151703209 = (5973530264557233211114936741792089176894077106782619830922409 : Int) * 1900764363321614340981108331684593179635409016106290467252030211151703209 := rfl
  have hBridge19 : (q11EdgeS003G026082F00LogP2 * (q11EdgeS003G026082F00LogY ^ 2)) = q11EdgeS003G026082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F00LogY ^ 2) 2 q11EdgeS003G026082F00LogP2 q11EdgeS003G026082F00LogP3 q11EdgeS003G026082F00LogP2_exact hBridge19
theorem q11EdgeS003G026082F00LogP4_exact : (q11EdgeS003G026082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082F00LogP4 := by
  have hBridge1 : q11EdgeS003G026082F00LogP4 = N3.frac (1083863915556322006121757972623773512401884715201522556609069324769049682651885921) (2354530793080108544321619235622976083508872941889815393207437016433594838462724075562919117959521) := rfl
  have hBridge2 : q11EdgeS003G026082F00LogP3 = N3.frac (5973530264557233211114936741792089176894077106782619830922409) (1900764363321614340981108331684593179635409016106290467252030211151703209) := rfl
  have hBridge3 : q11EdgeS003G026082F00LogY = N3.frac (13470131787) (1112981759563) := rfl
  have hInt4 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13470131787 : Int) * (13470131787 : Int) * (1238728397119951541950969 : Int) = (181444450359147813369 : Int) * 1112981759563 * 1112981759563 := rfl
  have hBridge8 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) = N3.frac (181444450359147813369) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F00LogY ^ 2) = (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) := pow_two q11EdgeS003G026082F00LogY
  have hBridge10 : (q11EdgeS003G026082F00LogY ^ 2) = N3.frac (181444450359147813369) (1238728397119951541950969) := hBridge9.trans hBridge8
  have hInt11 : (1900764363321614340981108331684593179635409016106290467252030211151703209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2354530793080108544321619235622976083508872941889815393207437016433594838462724075562919117959521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5973530264557233211114936741792089176894077106782619830922409 : Int) * (181444450359147813369 : Int) * (2354530793080108544321619235622976083508872941889815393207437016433594838462724075562919117959521 : Int) = (1083863915556322006121757972623773512401884715201522556609069324769049682651885921 : Int) * 1900764363321614340981108331684593179635409016106290467252030211151703209 * 1238728397119951541950969 := rfl
  have hBridge15 : (q11EdgeS003G026082F00LogP3 * (q11EdgeS003G026082F00LogY ^ 2)) = N3.frac (1083863915556322006121757972623773512401884715201522556609069324769049682651885921) (2354530793080108544321619235622976083508872941889815393207437016433594838462724075562919117959521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2354530793080108544321619235622976083508872941889815393207437016433594838462724075562919117959521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2354530793080108544321619235622976083508872941889815393207437016433594838462724075562919117959521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1083863915556322006121757972623773512401884715201522556609069324769049682651885921 : Int) * 2354530793080108544321619235622976083508872941889815393207437016433594838462724075562919117959521 = (1083863915556322006121757972623773512401884715201522556609069324769049682651885921 : Int) * 2354530793080108544321619235622976083508872941889815393207437016433594838462724075562919117959521 := rfl
  have hBridge19 : (q11EdgeS003G026082F00LogP3 * (q11EdgeS003G026082F00LogY ^ 2)) = q11EdgeS003G026082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F00LogY ^ 2) 3 q11EdgeS003G026082F00LogP3 q11EdgeS003G026082F00LogP4 q11EdgeS003G026082F00LogP3_exact hBridge19
theorem q11EdgeS003G026082F00LogP5_exact : (q11EdgeS003G026082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082F00LogP5 := by
  have hBridge1 : q11EdgeS003G026082F00LogP5 = N3.frac (196661092422230645685274520038520449724398971797784598065576589030269364036383486851136651751186677849) (2916624155281691148894519798290857229507488313688025112365009345142018448641139335499450745490282201289435950258708725849) := rfl
  have hBridge2 : q11EdgeS003G026082F00LogP4 = N3.frac (1083863915556322006121757972623773512401884715201522556609069324769049682651885921) (2354530793080108544321619235622976083508872941889815393207437016433594838462724075562919117959521) := rfl
  have hBridge3 : q11EdgeS003G026082F00LogY = N3.frac (13470131787) (1112981759563) := rfl
  have hInt4 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13470131787 : Int) * (13470131787 : Int) * (1238728397119951541950969 : Int) = (181444450359147813369 : Int) * 1112981759563 * 1112981759563 := rfl
  have hBridge8 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) = N3.frac (181444450359147813369) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F00LogY ^ 2) = (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) := pow_two q11EdgeS003G026082F00LogY
  have hBridge10 : (q11EdgeS003G026082F00LogY ^ 2) = N3.frac (181444450359147813369) (1238728397119951541950969) := hBridge9.trans hBridge8
  have hInt11 : (2354530793080108544321619235622976083508872941889815393207437016433594838462724075562919117959521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2916624155281691148894519798290857229507488313688025112365009345142018448641139335499450745490282201289435950258708725849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1083863915556322006121757972623773512401884715201522556609069324769049682651885921 : Int) * (181444450359147813369 : Int) * (2916624155281691148894519798290857229507488313688025112365009345142018448641139335499450745490282201289435950258708725849 : Int) = (196661092422230645685274520038520449724398971797784598065576589030269364036383486851136651751186677849 : Int) * 2354530793080108544321619235622976083508872941889815393207437016433594838462724075562919117959521 * 1238728397119951541950969 := rfl
  have hBridge15 : (q11EdgeS003G026082F00LogP4 * (q11EdgeS003G026082F00LogY ^ 2)) = N3.frac (196661092422230645685274520038520449724398971797784598065576589030269364036383486851136651751186677849) (2916624155281691148894519798290857229507488313688025112365009345142018448641139335499450745490282201289435950258708725849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2916624155281691148894519798290857229507488313688025112365009345142018448641139335499450745490282201289435950258708725849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2916624155281691148894519798290857229507488313688025112365009345142018448641139335499450745490282201289435950258708725849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (196661092422230645685274520038520449724398971797784598065576589030269364036383486851136651751186677849 : Int) * 2916624155281691148894519798290857229507488313688025112365009345142018448641139335499450745490282201289435950258708725849 = (196661092422230645685274520038520449724398971797784598065576589030269364036383486851136651751186677849 : Int) * 2916624155281691148894519798290857229507488313688025112365009345142018448641139335499450745490282201289435950258708725849 := rfl
  have hBridge19 : (q11EdgeS003G026082F00LogP4 * (q11EdgeS003G026082F00LogY ^ 2)) = q11EdgeS003G026082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F00LogY ^ 2) 4 q11EdgeS003G026082F00LogP4 q11EdgeS003G026082F00LogP5 q11EdgeS003G026082F00LogP4_exact hBridge19
theorem q11EdgeS003G026082F00LogP6_exact : (q11EdgeS003G026082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082F00LogP6 := by
  have hBridge1 : q11EdgeS003G026082F00LogP6 = N3.frac (35683063821581208597712460470650660248321816186922927023405845363191637329850176007524098713161095298289728050391778363281) (3612905164873421925036678130541629562096742187262272608489529564652260828739491906022173977716323004596629654255830199193189310570308061620897681) := rfl
  have hBridge2 : q11EdgeS003G026082F00LogP5 = N3.frac (196661092422230645685274520038520449724398971797784598065576589030269364036383486851136651751186677849) (2916624155281691148894519798290857229507488313688025112365009345142018448641139335499450745490282201289435950258708725849) := rfl
  have hBridge3 : q11EdgeS003G026082F00LogY = N3.frac (13470131787) (1112981759563) := rfl
  have hInt4 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13470131787 : Int) * (13470131787 : Int) * (1238728397119951541950969 : Int) = (181444450359147813369 : Int) * 1112981759563 * 1112981759563 := rfl
  have hBridge8 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) = N3.frac (181444450359147813369) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F00LogY ^ 2) = (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) := pow_two q11EdgeS003G026082F00LogY
  have hBridge10 : (q11EdgeS003G026082F00LogY ^ 2) = N3.frac (181444450359147813369) (1238728397119951541950969) := hBridge9.trans hBridge8
  have hInt11 : (2916624155281691148894519798290857229507488313688025112365009345142018448641139335499450745490282201289435950258708725849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3612905164873421925036678130541629562096742187262272608489529564652260828739491906022173977716323004596629654255830199193189310570308061620897681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (196661092422230645685274520038520449724398971797784598065576589030269364036383486851136651751186677849 : Int) * (181444450359147813369 : Int) * (3612905164873421925036678130541629562096742187262272608489529564652260828739491906022173977716323004596629654255830199193189310570308061620897681 : Int) = (35683063821581208597712460470650660248321816186922927023405845363191637329850176007524098713161095298289728050391778363281 : Int) * 2916624155281691148894519798290857229507488313688025112365009345142018448641139335499450745490282201289435950258708725849 * 1238728397119951541950969 := rfl
  have hBridge15 : (q11EdgeS003G026082F00LogP5 * (q11EdgeS003G026082F00LogY ^ 2)) = N3.frac (35683063821581208597712460470650660248321816186922927023405845363191637329850176007524098713161095298289728050391778363281) (3612905164873421925036678130541629562096742187262272608489529564652260828739491906022173977716323004596629654255830199193189310570308061620897681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3612905164873421925036678130541629562096742187262272608489529564652260828739491906022173977716323004596629654255830199193189310570308061620897681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3612905164873421925036678130541629562096742187262272608489529564652260828739491906022173977716323004596629654255830199193189310570308061620897681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35683063821581208597712460470650660248321816186922927023405845363191637329850176007524098713161095298289728050391778363281 : Int) * 3612905164873421925036678130541629562096742187262272608489529564652260828739491906022173977716323004596629654255830199193189310570308061620897681 = (35683063821581208597712460470650660248321816186922927023405845363191637329850176007524098713161095298289728050391778363281 : Int) * 3612905164873421925036678130541629562096742187262272608489529564652260828739491906022173977716323004596629654255830199193189310570308061620897681 := rfl
  have hBridge19 : (q11EdgeS003G026082F00LogP5 * (q11EdgeS003G026082F00LogY ^ 2)) = q11EdgeS003G026082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F00LogY ^ 2) 5 q11EdgeS003G026082F00LogP5 q11EdgeS003G026082F00LogP6 q11EdgeS003G026082F00LogP5_exact hBridge19
def q11EdgeS003G026082F00LogPositive : QI := ⟨((578246416605 : Rat) / 274877906944), ((1156492833211 : Rat) / 549755813888)⟩
theorem q11EdgeS003G026082F00LogPositive_exact : logPos q11EdgeS003G026082F00LogArgument q11EdgeS003G026082F00LogK = q11EdgeS003G026082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082F00LogArgument q11EdgeS003G026082F00LogK q11EdgeS003G026082F00LogDown q11EdgeS003G026082F00LogUp q11EdgeS003G026082F00LogY q11EdgeS003G026082F00LogH0 q11EdgeS003G026082F00LogP6 q11EdgeS003G026082F00LogPositive
    q11EdgeS003G026082F00LogDown_exact q11EdgeS003G026082F00LogUp_exact q11EdgeS003G026082F00LogY_exact q11EdgeS003G026082F00LogH0_exact q11EdgeS003G026082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F00LogDown = N3.frac (563225945675) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G026082F00LogUp = N3.frac (1126451891351) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G026082F00LogY = N3.frac (13470131787) (1112981759563) := rfl
  have hBridge7 : q11EdgeS003G026082F00LogH0 = N3.frac (160422161532249575695532312146211986761278225724877064795864307657200616223181271024520955486621254094596144158774175712884) (160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695) := rfl
  have hBridge8 : q11EdgeS003G026082F00LogP6 = N3.frac (35683063821581208597712460470650660248321816186922927023405845363191637329850176007524098713161095298289728050391778363281) (3612905164873421925036678130541629562096742187262272608489529564652260828739491906022173977716323004596629654255830199193189310570308061620897681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (563225945675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 563225945674 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1112981759563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1112981759562 rfl
  have hInt15 : (0 : Int) * 1112981759563 ≤ (13470131787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13470131787 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G026082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (178538221638115083514822011706433396564407501698923683807139638909800613250171254218527720407470450432969555424949962051784699057419285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13470131787 : Int) * (160422161532249575695532312146211986761278225724877064795864307657200616223181271024520955486621254094596144158774175712884 : Int) * (178538221638115083514822011706433396564407501698923683807139638909800613250171254218527720407470450432969555424949962051784699057419285 : Int) = (2160907657394803635193652431726296274513517009087627667174030476712005520023861925090461778947949008009423426360738399224842153843708 : Int) * 1112981759563 * 160414328540493013189198588905997147622911857252841381180075513982811014675262663452469791001965521070918977264228979921695 := rfl
  have hBridge21 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogH0) = N3.frac (2160907657394803635193652431726296274513517009087627667174030476712005520023861925090461778947949008009423426360738399224842153843708) (178538221638115083514822011706433396564407501698923683807139638909800613250171254218527720407470450432969555424949962051784699057419285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (178538221638115083514822011706433396564407501698923683807139638909800613250171254218527720407470450432969555424949962051784699057419285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (178538221638115083514822011706433396564407501698923683807139638909800613250171254218527720407470450432969555424949962051784699057419285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2160907657394803635193652431726296274513517009087627667174030476712005520023861925090461778947949008009423426360738399224842153843708 : Int) * (178538221638115083514822011706433396564407501698923683807139638909800613250171254218527720407470450432969555424949962051784699057419285 : Int) = (4321815314789607270387304863452592549027034018175255334348060953424011040047723850180923557895898016018846852721476798449684307687416 : Int) * 1 * 178538221638115083514822011706433396564407501698923683807139638909800613250171254218527720407470450432969555424949962051784699057419285 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogH0)) = N3.frac (4321815314789607270387304863452592549027034018175255334348060953424011040047723850180923557895898016018846852721476798449684307687416) (178538221638115083514822011706433396564407501698923683807139638909800613250171254218527720407470450432969555424949962051784699057419285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3612905164873421925036678130541629562096742187262272608489529564652260828739491906022173977716323004596629654255830199193189310570308061620897681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4021097547535071754300224709042704280243769291209137413562854426528782625396500300911155829813223930122411809653118226449388621844304341445790530850966273403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13470131787 : Int) * (35683063821581208597712460470650660248321816186922927023405845363191637329850176007524098713161095298289728050391778363281 : Int) * (4021097547535071754300224709042704280243769291209137413562854426528782625396500300911155829813223930122411809653118226449388621844304341445790530850966273403 : Int) = (480655572240630734533924309271692439183457009625041653017060370628334233769390659786495113244677065029228712547167831534690231713147 : Int) * 1112981759563 * 3612905164873421925036678130541629562096742187262272608489529564652260828739491906022173977716323004596629654255830199193189310570308061620897681 := rfl
  have hBridge31 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogP6) = N3.frac (480655572240630734533924309271692439183457009625041653017060370628334233769390659786495113244677065029228712547167831534690231713147) (4021097547535071754300224709042704280243769291209137413562854426528782625396500300911155829813223930122411809653118226449388621844304341445790530850966273403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1112981759563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13470131787 : Int) * (13470131787 : Int) * (1238728397119951541950969 : Int) = (181444450359147813369 : Int) * 1112981759563 * 1112981759563 := rfl
  have hBridge36 : (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) = N3.frac (181444450359147813369) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G026082F00LogY ^ 2) = (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogY) := pow_two q11EdgeS003G026082F00LogY
  have hBridge38 : (q11EdgeS003G026082F00LogY ^ 2) = N3.frac (181444450359147813369) (1238728397119951541950969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1238728397119951541950969 - (181444450359147813369 : Int) * 1) * (1238728397119951541950969 : Int) = (1238546952669592394137600 : Int) * 1 * 1238728397119951541950969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G026082F00LogY ^ 2)) = N3.frac (1238546952669592394137600) (1238728397119951541950969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4021097547535071754300224709042704280243769291209137413562854426528782625396500300911155829813223930122411809653118226449388621844304341445790530850966273403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1238728397119951541950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4020508551726103981531694347947557143634553726055545088751789172865594844918214134422063735337652081041667852692821734135239062268012942100396674458530611200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1238546952669592394137600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (480655572240630734533924309271692439183457009625041653017060370628334233769390659786495113244677065029228712547167831534690231713147 : Int) * 1238728397119951541950969 * (4020508551726103981531694347947557143634553726055545088751789172865594844918214134422063735337652081041667852692821734135239062268012942100396674458530611200 : Int) = (480655572240630734533924309271692439183457009625041653017060370628334233769390659786495113244677065029228712547167831534690231713147 : Int) * 4021097547535071754300224709042704280243769291209137413562854426528782625396500300911155829813223930122411809653118226449388621844304341445790530850966273403 * (1238546952669592394137600 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogP6) / ((1 : Rat) - (q11EdgeS003G026082F00LogY ^ 2))) = N3.frac (480655572240630734533924309271692439183457009625041653017060370628334233769390659786495113244677065029228712547167831534690231713147) (4020508551726103981531694347947557143634553726055545088751789172865594844918214134422063735337652081041667852692821734135239062268012942100396674458530611200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4020508551726103981531694347947557143634553726055545088751789172865594844918214134422063735337652081041667852692821734135239062268012942100396674458530611200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2010254275863051990765847173973778571817276863027772544375894586432797422459107067211031867668826040520833926346410867067619531134006471050198337229265305600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (480655572240630734533924309271692439183457009625041653017060370628334233769390659786495113244677065029228712547167831534690231713147 : Int) * (2010254275863051990765847173973778571817276863027772544375894586432797422459107067211031867668826040520833926346410867067619531134006471050198337229265305600 : Int) = (480655572240630734533924309271692439183457009625041653017060370628334233769390659786495113244677065029228712547167831534690231713147 : Int) * 1 * 4020508551726103981531694347947557143634553726055545088751789172865594844918214134422063735337652081041667852692821734135239062268012942100396674458530611200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogP6) / ((1 : Rat) - (q11EdgeS003G026082F00LogY ^ 2)))) = N3.frac (480655572240630734533924309271692439183457009625041653017060370628334233769390659786495113244677065029228712547167831534690231713147) (2010254275863051990765847173973778571817276863027772544375894586432797422459107067211031867668826040520833926346410867067619531134006471050198337229265305600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G026082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G026082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G026082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G026082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1126451891351 : Int) * 549755813888 - (563225945675 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G026082F00LogUp - q11EdgeS003G026082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1126451891350 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (563225945675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1126451891350 : Int) = (1 : Int) * 1099511627776 * (563225945675 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G026082F00LogUp - q11EdgeS003G026082F00LogDown) / q11EdgeS003G026082F00LogDown) = N3.frac (1) (1126451891350) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (178538221638115083514822011706433396564407501698923683807139638909800613250171254218527720407470450432969555424949962051784699057419285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2010254275863051990765847173973778571817276863027772544375894586432797422459107067211031867668826040520833926346410867067619531134006471050198337229265305600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4321815314789607270387304863452592549027034018175255334348060953424011040047723850180923557895898016018846852721476798449684307687416 : Int) * 2010254275863051990765847173973778571817276863027772544375894586432797422459107067211031867668826040520833926346410867067619531134006471050198337229265305600 - (480655572240630734533924309271692439183457009625041653017060370628334233769390659786495113244677065029228712547167831534690231713147 : Int) * 178538221638115083514822011706433396564407501698923683807139638909800613250171254218527720407470450432969555424949962051784699057419285) * (22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600 : Int) = (535277118813344326966570195182452895984690251675790602370575023249076777975102566911764761061535412811782046642290665941875400111395387868988922792620399543 : Int) * 178538221638115083514822011706433396564407501698923683807139638909800613250171254218527720407470450432969555424949962051784699057419285 * 2010254275863051990765847173973778571817276863027772544375894586432797422459107067211031867668826040520833926346410867067619531134006471050198337229265305600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogP6) / ((1 : Rat) - (q11EdgeS003G026082F00LogY ^ 2))))) = N3.frac (535277118813344326966570195182452895984690251675790602370575023249076777975102566911764761061535412811782046642290665941875400111395387868988922792620399543) (22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G026082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (421768131914016187637792948030692373084832105508909187090584572806563790265086703096796999823705414690574134632311239962459847306710647231143602552832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((535277118813344326966570195182452895984690251675790602370575023249076777975102566911764761061535412811782046642290665941875400111395387868988922792620399543 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600) * (421768131914016187637792948030692373084832105508909187090584572806563790265086703096796999823705414690574134632311239962459847306710647231143602552832000000000000000000000 : Int) = (887251775266150694431137636303790651429323551324724709474204059544632961961039823938359259807714293592358223475645174056321307451457748639045332944154138377223141486903707 : Int) * 22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogP6) / ((1 : Rat) - (q11EdgeS003G026082F00LogY ^ 2))))) + ((q11EdgeS003G026082F00LogK : Rat) * L2.lo)) = N3.frac (887251775266150694431137636303790651429323551324724709474204059544632961961039823938359259807714293592358223475645174056321307451457748639045332944154138377223141486903707) (421768131914016187637792948030692373084832105508909187090584572806563790265086703096796999823705414690574134632311239962459847306710647231143602552832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (178538221638115083514822011706433396564407501698923683807139638909800613250171254218527720407470450432969555424949962051784699057419285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2010254275863051990765847173973778571817276863027772544375894586432797422459107067211031867668826040520833926346410867067619531134006471050198337229265305600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4321815314789607270387304863452592549027034018175255334348060953424011040047723850180923557895898016018846852721476798449684307687416 : Int) * 2010254275863051990765847173973778571817276863027772544375894586432797422459107067211031867668826040520833926346410867067619531134006471050198337229265305600 + (480655572240630734533924309271692439183457009625041653017060370628334233769390659786495113244677065029228712547167831534690231713147 : Int) * 178538221638115083514822011706433396564407501698923683807139638909800613250171254218527720407470450432969555424949962051784699057419285) * (22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600 : Int) = (535277118813344326966580769605042189860849998010594579604237059303288528891468942239918584414678339406297349534782048837306043143071425561282685977718088777 : Int) * 178538221638115083514822011706433396564407501698923683807139638909800613250171254218527720407470450432969555424949962051784699057419285 * 2010254275863051990765847173973778571817276863027772544375894586432797422459107067211031867668826040520833926346410867067619531134006471050198337229265305600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogP6) / ((1 : Rat) - (q11EdgeS003G026082F00LogY ^ 2))))) = N3.frac (535277118813344326966580769605042189860849998010594579604237059303288528891468942239918584414678339406297349534782048837306043143071425561282685977718088777) (22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1126451891350 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((535277118813344326966580769605042189860849998010594579604237059303288528891468942239918584414678339406297349534782048837306043143071425561282685977718088777 : Int) * 1126451891350 + (1 : Int) * 22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600) * (22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600 : Int) = (535277118832974812035936387673022203212275549141380601426033965808287172614293716071348467378336031474636994429399476823579821560962147887934023071726494793 : Int) * 22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600 * 1126451891350 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogP6) / ((1 : Rat) - (q11EdgeS003G026082F00LogY ^ 2))))) + ((q11EdgeS003G026082F00LogUp - q11EdgeS003G026082F00LogDown) / q11EdgeS003G026082F00LogDown)) = N3.frac (535277118832974812035936387673022203212275549141380601426033965808287172614293716071348467378336031474636994429399476823579821560962147887934023071726494793) (22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G026082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (421768131914016187637792948030692373084832105508909187090584572806563790265086703096796999823705414690574134632311239962459847306710647231143602552832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((535277118832974812035936387673022203212275549141380601426033965808287172614293716071348467378336031474636994429399476823579821560962147887934023071726494793 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600) * (421768131914016187637792948030692373084832105508909187090584572806563790265086703096796999823705414690574134632311239962459847306710647231143602552832000000000000000000000 : Int) = (887251775266525116220987958714260660716640031087883978653079583665710058682757575832582778584759565501706120040513720927866945364570356950358514722232757548263801298468453 : Int) * 22112797034493571898424318913711564289990045493305497988134840450760771647050177739321350544357086445729173189810519537743814842474071181552181709521918361600 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogP6) / ((1 : Rat) - (q11EdgeS003G026082F00LogY ^ 2))))) + ((q11EdgeS003G026082F00LogUp - q11EdgeS003G026082F00LogDown) / q11EdgeS003G026082F00LogDown)) + ((q11EdgeS003G026082F00LogK : Rat) * L2.hi)) = N3.frac (887251775266525116220987958714260660716640031087883978653079583665710058682757575832582778584759565501706120040513720927866945364570356950358514722232757548263801298468453) (421768131914016187637792948030692373084832105508909187090584572806563790265086703096796999823705414690574134632311239962459847306710647231143602552832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (421768131914016187637792948030692373084832105508909187090584572806563790265086703096796999823705414690574134632311239962459847306710647231143602552832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2312985666420 : Int) * 421768131914016187637792948030692373084832105508909187090584572806563790265086703096796999823705414690574134632311239962459847306710647231143602552832000000000000000000000 ≤ (887251775266150694431137636303790651429323551324724709474204059544632961961039823938359259807714293592358223475645174056321307451457748639045332944154138377223141486903707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171883765624633353130506018555300181285077119094575551545659153714509490600154433172544597835684003274986589037959753221298786168769366701058412285927419041851869738565632 rfl
  have hInt114 : (887251775266150694431137636303790651429323551324724709474204059544632961961039823938359259807714293592358223475645174056321307451457748639045332944154138377223141486903707 : Int) * 1099511627776 < ((2312985666420 : Int)+1) * 421768131914016187637792948030692373084832105508909187090584572806563790265086703096796999823705414690574134632311239962459847306710647231143602552832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249884366289382834507286929475392191799754986414333635544925419092054299664932269924252401988021411415587545594351486741161061137941280530085190266904580958148130261434367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogP6) / ((1 : Rat) - (q11EdgeS003G026082F00LogY ^ 2))))) + ((q11EdgeS003G026082F00LogK : Rat) * L2.lo))) = N3.frac (2312985666420) 1099511627776 := root129_rdn_cert (2312985666420 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (421768131914016187637792948030692373084832105508909187090584572806563790265086703096796999823705414690574134632311239962459847306710647231143602552832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2312985666422 : Int)-1) * 421768131914016187637792948030692373084832105508909187090584572806563790265086703096796999823705414690574134632311239962459847306710647231143602552832000000000000000000000 < (887251775266525116220987958714260660716640031087883978653079583665710058682757575832582778584759565501706120040513720927866945364570356950358514722232757548263801298468453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161796745343748554427005007251788143461656024793640804105704907796024376388076232207295338703611851304707200602545232177582558023121772410919368186411048336471173814550527 rfl
  have hInt118 : (887251775266525116220987958714260660716640031087883978653079583665710058682757575832582778584759565501706120040513720927866945364570356950358514722232757548263801298468453 : Int) * 1099511627776 ≤ (2312985666422 : Int) * 421768131914016187637792948030692373084832105508909187090584572806563790265086703096796999823705414690574134632311239962459847306710647231143602552832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259971386570267633210787940778904229623176080715268382984879665010539413877010470889501661120093563385866934029766007784877289283588874820224234366420951663528826185449472 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogP6) / ((1 : Rat) - (q11EdgeS003G026082F00LogY ^ 2))))) + ((q11EdgeS003G026082F00LogUp - q11EdgeS003G026082F00LogDown) / q11EdgeS003G026082F00LogDown)) + ((q11EdgeS003G026082F00LogK : Rat) * L2.hi))) = N3.frac (2312985666422) 1099511627776 := root129_rup_cert (2312985666422 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G026082F00LogPositive.lo = N3.frac (578246416605) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G026082F00LogPositive.hi = N3.frac (1156492833211) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2312985666420 : Int) * 274877906944 = (578246416605 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogP6) / ((1 : Rat) - (q11EdgeS003G026082F00LogY ^ 2))))) + ((q11EdgeS003G026082F00LogK : Rat) * L2.lo))) = q11EdgeS003G026082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2312985666422 : Int) * 549755813888 = (1156492833211 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082F00LogY * q11EdgeS003G026082F00LogP6) / ((1 : Rat) - (q11EdgeS003G026082F00LogY ^ 2))))) + ((q11EdgeS003G026082F00LogUp - q11EdgeS003G026082F00LogDown) / q11EdgeS003G026082F00LogDown)) + ((q11EdgeS003G026082F00LogK : Rat) * L2.hi))) = q11EdgeS003G026082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G026082F00LogValue : QI := ⟨((578246416605 : Rat) / 274877906944), ((1156492833211 : Rat) / 549755813888)⟩
theorem q11EdgeS003G026082F00LogValue_exact : logI q11EdgeS003G026082F00LogArgument = q11EdgeS003G026082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082F00LogArgument q11EdgeS003G026082F00LogK q11EdgeS003G026082F00LogPositive q11EdgeS003G026082F00LogValue q11EdgeS003G026082F00LogK_exact q11EdgeS003G026082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F00LogArgument = N3.frac (844053039562670434604596114831773872179081) (102983329623854696771278350610002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt7 : (0 : Int) * 102983329623854696771278350610002025000000 < (844053039562670434604596114831773872179081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844053039562670434604596114831773872179080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082F00LogPositive.lo = N3.frac (578246416605) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G026082F00LogPositive.hi = N3.frac (1156492833211) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G026082F00LogValue.lo = N3.frac (578246416605) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G026082F00LogValue.hi = N3.frac (1156492833211) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (578246416605 : Int) * 274877906944 = (578246416605 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G026082F00LogPositive.lo = q11EdgeS003G026082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1156492833211 : Int) * 549755813888 = (1156492833211 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G026082F00LogPositive.hi = q11EdgeS003G026082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082F00AtanMagnitude : Rat := ((911191873331768440509 : Rat) / 117398507387500000000)
def q11EdgeS003G026082F00AtanReduced : Rat := ((117398507387500000000 : Rat) / 911191873331768440509)
def q11EdgeS003G026082F00AtanRatio : Rat := ((-441597843781768440509 : Rat) / 3762166000714573762036)
def q11EdgeS003G026082F00AtanDown : Rat := ((-129059154739 : Rat) / 1099511627776)
def q11EdgeS003G026082F00AtanUp : Rat := ((-64529577369 : Rat) / 549755813888)
def q11EdgeS003G026082F00AtanIndex : Nat := 1
theorem q11EdgeS003G026082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082F00AtanArgument = q11EdgeS003G026082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082F00AtanArgument = N3.frac (911191873331768440509) (117398507387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (0 : Int) * 117398507387500000000 ≤ (911191873331768440509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 911191873331768440509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082F00AtanMagnitude = N3.frac (911191873331768440509) (117398507387500000000) := rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (911191873331768440509 : Int) * 117398507387500000000 = (911191873331768440509 : Int) * 117398507387500000000 := rfl
  have hBridge11 : q11EdgeS003G026082F00AtanArgument = q11EdgeS003G026082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082F00AtanMagnitude = q11EdgeS003G026082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G026082F00AtanMagnitude = N3.frac (911191873331768440509) (117398507387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (1 : Int) * 117398507387500000000 < (911191873331768440509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793793365944268440508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G026082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (911191873331768440509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (911191873331768440509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 117398507387500000000 * (911191873331768440509 : Int) = (117398507387500000000 : Int) * 1 * (911191873331768440509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G026082F00AtanMagnitude) = N3.frac (117398507387500000000) (911191873331768440509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G026082F00AtanReduced = N3.frac (117398507387500000000) (911191873331768440509) := rfl
  have hInt14 : (911191873331768440509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (911191873331768440509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (117398507387500000000 : Int) * 911191873331768440509 = (117398507387500000000 : Int) * 911191873331768440509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G026082F00AtanMagnitude) = q11EdgeS003G026082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G026082F00AtanIndex_exact : atIdx q11EdgeS003G026082F00AtanReduced = q11EdgeS003G026082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G026082F00AtanReduced = N3.frac (117398507387500000000) (911191873331768440509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (911191873331768440509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 911191873331768440508 rfl
  have hInt12 : (1 : Int) * 911191873331768440509 ≤ (117398507387500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27996185768231559491 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G026082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (911191873331768440509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 911191873331768440508 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (117398507387500000000 : Int) * 8 < (3 : Int) * 911191873331768440509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1794387560895305321526 rfl
  have hBridge25 : q11EdgeS003G026082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G026082F00AtanIndex]
theorem q11EdgeS003G026082F00AtanRatio_exact : (q11EdgeS003G026082F00AtanReduced - (q11EdgeS003G026082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082F00AtanReduced * ((q11EdgeS003G026082F00AtanIndex : Rat) / 4)) = q11EdgeS003G026082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G026082F00AtanReduced = N3.frac (117398507387500000000) (911191873331768440509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G026082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G026082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G026082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (911191873331768440509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3644767493327073762036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((117398507387500000000 : Int) * 4 - (1 : Int) * 911191873331768440509) * (3644767493327073762036 : Int) = (-441597843781768440509 : Int) * 911191873331768440509 * 4 := rfl
  have hBridge16 : (q11EdgeS003G026082F00AtanReduced - ((q11EdgeS003G026082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-441597843781768440509) (3644767493327073762036) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (911191873331768440509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (911191873331768440509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117398507387500000000 : Int) * (1 : Int) * (911191873331768440509 : Int) = (29349626846875000000 : Int) * 911191873331768440509 * 4 := rfl
  have hBridge22 : (q11EdgeS003G026082F00AtanReduced * ((q11EdgeS003G026082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (29349626846875000000) (911191873331768440509) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (911191873331768440509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (911191873331768440509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 911191873331768440509 + (29349626846875000000 : Int) * 1) * (911191873331768440509 : Int) = (940541500178643440509 : Int) * 1 * 911191873331768440509 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082F00AtanReduced * ((q11EdgeS003G026082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (940541500178643440509) (911191873331768440509) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3644767493327073762036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (911191873331768440509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3762166000714573762036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (940541500178643440509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-441597843781768440509 : Int) * 911191873331768440509 * (3762166000714573762036 : Int) = (-441597843781768440509 : Int) * 3644767493327073762036 * (940541500178643440509 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082F00AtanReduced - ((q11EdgeS003G026082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082F00AtanReduced * ((q11EdgeS003G026082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-441597843781768440509) (3762166000714573762036) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082F00AtanRatio = N3.frac (-441597843781768440509) (3762166000714573762036) := rfl
  have hInt35 : (3762166000714573762036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3762166000714573762036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-441597843781768440509 : Int) * 3762166000714573762036 = (-441597843781768440509 : Int) * 3762166000714573762036 := rfl
  have hBridge38 : ((q11EdgeS003G026082F00AtanReduced - ((q11EdgeS003G026082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082F00AtanReduced * ((q11EdgeS003G026082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082F00AtanDown_exact : rdn q11EdgeS003G026082F00AtanRatio = q11EdgeS003G026082F00AtanDown := by
  have hBridge1 : q11EdgeS003G026082F00AtanRatio = N3.frac (-441597843781768440509) (3762166000714573762036) := rfl
  have hInt2 : 0 < (3762166000714573762036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-129059154739 : Int) * 3762166000714573762036 ≤ (-441597843781768440509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1162981991077879710620 rfl
  have hInt4 : (-441597843781768440509 : Int) * 1099511627776 < ((-129059154739 : Int)+1) * 3762166000714573762036 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2599184009636694051415 rfl
  have hBridge5 : (rdn q11EdgeS003G026082F00AtanRatio) = N3.frac (-129059154739) 1099511627776 := root129_rdn_cert (-129059154739 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082F00AtanDown = N3.frac (-129059154739) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-129059154739 : Int) * 1099511627776 = (-129059154739 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082F00AtanRatio) = q11EdgeS003G026082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082F00AtanUp_exact : rup q11EdgeS003G026082F00AtanRatio = q11EdgeS003G026082F00AtanUp := by
  have hBridge1 : q11EdgeS003G026082F00AtanRatio = N3.frac (-441597843781768440509) (3762166000714573762036) := rfl
  have hInt2 : 0 < (3762166000714573762036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-129059154738 : Int)-1) * 3762166000714573762036 < (-441597843781768440509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162981991077879710619 rfl
  have hInt4 : (-441597843781768440509 : Int) * 1099511627776 ≤ (-129059154738 : Int) * 3762166000714573762036 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2599184009636694051416 rfl
  have hBridge5 : (rup q11EdgeS003G026082F00AtanRatio) = N3.frac (-129059154738) 1099511627776 := root129_rup_cert (-129059154738 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082F00AtanUp = N3.frac (-64529577369) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-129059154738 : Int) * 549755813888 = (-64529577369 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082F00AtanRatio) = q11EdgeS003G026082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082F00AtanH0 : Rat := ((8906740123763042785949650042479077054119057472180727753920481877393531459269129504696935944009747622102142316987267022672173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G026082F00AtanH1 : Rat := ((2446869257642747078185171938469668384296736687732730862256631877869677696192334898690402992356598427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G026082F00AtanH2 : Rat := ((1212502823069540865486132973333019045352567097169937994612972550896638889693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G026082F00AtanH3 : Rat := ((143155653681786508973991333032096296422809712887215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G026082F00AtanH4 : Rat := ((13148277626963414606344847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G026082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082F00AtanP1 : Rat := ((16656265421945146158121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G026082F00AtanP2 : Rat := ((277431177806285517784496922528092886334250641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G026082F00AtanP3 : Rat := ((4620967333864349118173591418485207929667437165847231797396631605561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G026082F00AtanP4 : Rat := ((76968058418982810044111163328707553188456802711384511770045872678893771417803343008910881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G026082F00AtanP5 : Rat := ((1282000410038357373643874546681967271354787225118277097397814899973469123369025132277337590856928384445623414601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G026082F00AtanP6 : Rat := ((21353339100641390968522144534306021476361828115101340093045423347810915656072890580011620980438721463587991174140199076763896686124721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G026082F00AtanH6_exact : hsum (-q11EdgeS003G026082F00AtanDown ^ 2) 6 0 = q11EdgeS003G026082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G026082F00AtanDown = N3.frac (-129059154739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129059154739 : Int) * (-129059154739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16656265421945146158121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F00AtanDown ^ 2) = (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) := pow_two q11EdgeS003G026082F00AtanDown
  have hBridge8 : (q11EdgeS003G026082F00AtanDown ^ 2) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F00AtanDown ^ 2)) = N3.frac (-16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082F00AtanH5_exact : hsum (-q11EdgeS003G026082F00AtanDown ^ 2) 5 1 = q11EdgeS003G026082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G026082F00AtanDown = N3.frac (-129059154739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129059154739 : Int) * (-129059154739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16656265421945146158121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F00AtanDown ^ 2) = (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) := pow_two q11EdgeS003G026082F00AtanDown
  have hBridge8 : (q11EdgeS003G026082F00AtanDown ^ 2) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F00AtanDown ^ 2)) = N3.frac (-16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16656265421945146158121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH6)) = q11EdgeS003G026082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F00AtanDown ^ 2) 5 0 q11EdgeS003G026082F00AtanH6 q11EdgeS003G026082F00AtanH5 q11EdgeS003G026082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_19b4d5f676df8ff1 : q11EdgeS003G026082F00AtanH4 = N3.frac (13148277626963414606344847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F00AtanH4_exact : hsum (-q11EdgeS003G026082F00AtanDown ^ 2) 4 2 = q11EdgeS003G026082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G026082F00AtanDown = N3.frac (-129059154739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129059154739 : Int) * (-129059154739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16656265421945146158121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F00AtanDown ^ 2) = (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) := pow_two q11EdgeS003G026082F00AtanDown
  have hBridge8 : (q11EdgeS003G026082F00AtanDown ^ 2) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F00AtanDown ^ 2)) = N3.frac (-16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F00AtanH4 = N3.frac (13148277626963414606344847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_19b4d5f676df8ff1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16656265421945146158121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16656265421945146158121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH5) = N3.frac (-16656265421945146158121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16656265421945146158121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13148277626963414606344847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH5)) = N3.frac (13148277626963414606344847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13148277626963414606344847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13148277626963414606344847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH5)) = q11EdgeS003G026082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F00AtanDown ^ 2) 4 1 q11EdgeS003G026082F00AtanH5 q11EdgeS003G026082F00AtanH4 q11EdgeS003G026082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9b326b0a8022c0e8 : q11EdgeS003G026082F00AtanH3 = N3.frac (143155653681786508973991333032096296422809712887215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F00AtanH3_exact : hsum (-q11EdgeS003G026082F00AtanDown ^ 2) 3 3 = q11EdgeS003G026082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G026082F00AtanDown = N3.frac (-129059154739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129059154739 : Int) * (-129059154739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16656265421945146158121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F00AtanDown ^ 2) = (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) := pow_two q11EdgeS003G026082F00AtanDown
  have hBridge8 : (q11EdgeS003G026082F00AtanDown ^ 2) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F00AtanDown ^ 2)) = N3.frac (-16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F00AtanH3 = N3.frac (143155653681786508973991333032096296422809712887215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b326b0a8022c0e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F00AtanH4 = N3.frac (13148277626963414606344847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_19b4d5f676df8ff1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16656265421945146158121 : Int) * (13148277626963414606344847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-219001201996125704024780772402246074732515552487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH4) = N3.frac (-219001201996125704024780772402246074732515552487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-219001201996125704024780772402246074732515552487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143155653681786508973991333032096296422809712887215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH4)) = N3.frac (143155653681786508973991333032096296422809712887215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143155653681786508973991333032096296422809712887215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143155653681786508973991333032096296422809712887215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH4)) = q11EdgeS003G026082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F00AtanDown ^ 2) 3 2 q11EdgeS003G026082F00AtanH4 q11EdgeS003G026082F00AtanH3 q11EdgeS003G026082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6a546545c764d233 : q11EdgeS003G026082F00AtanH2 = N3.frac (1212502823069540865486132973333019045352567097169937994612972550896638889693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F00AtanH2_exact : hsum (-q11EdgeS003G026082F00AtanDown ^ 2) 2 4 = q11EdgeS003G026082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G026082F00AtanDown = N3.frac (-129059154739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129059154739 : Int) * (-129059154739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16656265421945146158121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F00AtanDown ^ 2) = (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) := pow_two q11EdgeS003G026082F00AtanDown
  have hBridge8 : (q11EdgeS003G026082F00AtanDown ^ 2) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F00AtanDown ^ 2)) = N3.frac (-16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F00AtanH2 = N3.frac (1212502823069540865486132973333019045352567097169937994612972550896638889693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6a546545c764d233
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F00AtanH3 = N3.frac (143155653681786508973991333032096296422809712887215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b326b0a8022c0e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16656265421945146158121 : Int) * (143155653681786508973991333032096296422809712887215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2384438564375894983018438936364697223175848672973188673060109319829323015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH3) = N3.frac (-2384438564375894983018438936364697223175848672973188673060109319829323015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2384438564375894983018438936364697223175848672973188673060109319829323015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212502823069540865486132973333019045352567097169937994612972550896638889693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH3)) = N3.frac (1212502823069540865486132973333019045352567097169937994612972550896638889693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212502823069540865486132973333019045352567097169937994612972550896638889693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212502823069540865486132973333019045352567097169937994612972550896638889693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH3)) = q11EdgeS003G026082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F00AtanDown ^ 2) 2 3 q11EdgeS003G026082F00AtanH3 q11EdgeS003G026082F00AtanH2 q11EdgeS003G026082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bc10a4d9cb4c07ab : q11EdgeS003G026082F00AtanH1 = N3.frac (2446869257642747078185171938469668384296736687732730862256631877869677696192334898690402992356598427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F00AtanH1_exact : hsum (-q11EdgeS003G026082F00AtanDown ^ 2) 1 5 = q11EdgeS003G026082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G026082F00AtanDown = N3.frac (-129059154739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129059154739 : Int) * (-129059154739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16656265421945146158121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F00AtanDown ^ 2) = (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) := pow_two q11EdgeS003G026082F00AtanDown
  have hBridge8 : (q11EdgeS003G026082F00AtanDown ^ 2) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F00AtanDown ^ 2)) = N3.frac (-16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F00AtanH1 = N3.frac (2446869257642747078185171938469668384296736687732730862256631877869677696192334898690402992356598427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc10a4d9cb4c07ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F00AtanH2 = N3.frac (1212502823069540865486132973333019045352567097169937994612972550896638889693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6a546545c764d233
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16656265421945146158121 : Int) * (1212502823069540865486132973333019045352567097169937994612972550896638889693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-20195768845904066981078132156164308069387035589203087032201179164986087084304936586118218055146853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH2) = N3.frac (-20195768845904066981078132156164308069387035589203087032201179164986087084304936586118218055146853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-20195768845904066981078132156164308069387035589203087032201179164986087084304936586118218055146853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2446869257642747078185171938469668384296736687732730862256631877869677696192334898690402992356598427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH2)) = N3.frac (2446869257642747078185171938469668384296736687732730862256631877869677696192334898690402992356598427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2446869257642747078185171938469668384296736687732730862256631877869677696192334898690402992356598427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2446869257642747078185171938469668384296736687732730862256631877869677696192334898690402992356598427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH2)) = q11EdgeS003G026082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F00AtanDown ^ 2) 1 4 q11EdgeS003G026082F00AtanH2 q11EdgeS003G026082F00AtanH1 q11EdgeS003G026082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fd99ebdf49fc3856 : q11EdgeS003G026082F00AtanH0 = N3.frac (8906740123763042785949650042479077054119057472180727753920481877393531459269129504696935944009747622102142316987267022672173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F00AtanH0_exact : hsum (-q11EdgeS003G026082F00AtanDown ^ 2) 0 6 = q11EdgeS003G026082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G026082F00AtanDown = N3.frac (-129059154739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129059154739 : Int) * (-129059154739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16656265421945146158121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F00AtanDown ^ 2) = (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) := pow_two q11EdgeS003G026082F00AtanDown
  have hBridge8 : (q11EdgeS003G026082F00AtanDown ^ 2) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F00AtanDown ^ 2)) = N3.frac (-16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F00AtanH0 = N3.frac (8906740123763042785949650042479077054119057472180727753920481877393531459269129504696935944009747622102142316987267022672173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fd99ebdf49fc3856
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F00AtanH1 = N3.frac (2446869257642747078185171938469668384296736687732730862256631877869677696192334898690402992356598427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc10a4d9cb4c07ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16656265421945146158121 : Int) * (2446869257642747078185171938469668384296736687732730862256631877869677696192334898690402992356598427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-40755703808095477208109888511359090433373099972531718037752793019812551019225234694785205105929963823262173898303041875667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH1) = N3.frac (-40755703808095477208109888511359090433373099972531718037752793019812551019225234694785205105929963823262173898303041875667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-40755703808095477208109888511359090433373099972531718037752793019812551019225234694785205105929963823262173898303041875667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8906740123763042785949650042479077054119057472180727753920481877393531459269129504696935944009747622102142316987267022672173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH1)) = N3.frac (8906740123763042785949650042479077054119057472180727753920481877393531459269129504696935944009747622102142316987267022672173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8906740123763042785949650042479077054119057472180727753920481877393531459269129504696935944009747622102142316987267022672173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8906740123763042785949650042479077054119057472180727753920481877393531459269129504696935944009747622102142316987267022672173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082F00AtanDown ^ 2)) * q11EdgeS003G026082F00AtanH1)) = q11EdgeS003G026082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F00AtanDown ^ 2) 0 5 q11EdgeS003G026082F00AtanH1 q11EdgeS003G026082F00AtanH0 q11EdgeS003G026082F00AtanH1_exact hBridge33
theorem q11EdgeS003G026082F00AtanP0_exact : (q11EdgeS003G026082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G026082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0f1201881c9df115 : q11EdgeS003G026082F00AtanP1 = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F00AtanP1_exact : (q11EdgeS003G026082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G026082F00AtanP1 = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f1201881c9df115
  have hBridge2 : q11EdgeS003G026082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082F00AtanDown = N3.frac (-129059154739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129059154739 : Int) * (-129059154739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16656265421945146158121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F00AtanDown ^ 2) = (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) := pow_two q11EdgeS003G026082F00AtanDown
  have hBridge10 : (q11EdgeS003G026082F00AtanDown ^ 2) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16656265421945146158121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16656265421945146158121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F00AtanP0 * (q11EdgeS003G026082F00AtanDown ^ 2)) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16656265421945146158121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16656265421945146158121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F00AtanP0 * (q11EdgeS003G026082F00AtanDown ^ 2)) = q11EdgeS003G026082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F00AtanDown ^ 2) 0 q11EdgeS003G026082F00AtanP0 q11EdgeS003G026082F00AtanP1 q11EdgeS003G026082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d3853b913dd72404 : q11EdgeS003G026082F00AtanP2 = N3.frac (277431177806285517784496922528092886334250641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F00AtanP2_exact : (q11EdgeS003G026082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G026082F00AtanP2 = N3.frac (277431177806285517784496922528092886334250641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d3853b913dd72404
  have hBridge2 : q11EdgeS003G026082F00AtanP1 = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0f1201881c9df115
  have hBridge3 : q11EdgeS003G026082F00AtanDown = N3.frac (-129059154739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129059154739 : Int) * (-129059154739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16656265421945146158121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F00AtanDown ^ 2) = (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) := pow_two q11EdgeS003G026082F00AtanDown
  have hBridge10 : (q11EdgeS003G026082F00AtanDown ^ 2) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16656265421945146158121 : Int) * (16656265421945146158121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (277431177806285517784496922528092886334250641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F00AtanP1 * (q11EdgeS003G026082F00AtanDown ^ 2)) = N3.frac (277431177806285517784496922528092886334250641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (277431177806285517784496922528092886334250641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (277431177806285517784496922528092886334250641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F00AtanP1 * (q11EdgeS003G026082F00AtanDown ^ 2)) = q11EdgeS003G026082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F00AtanDown ^ 2) 1 q11EdgeS003G026082F00AtanP1 q11EdgeS003G026082F00AtanP2 q11EdgeS003G026082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3e1b479f63a25592 : q11EdgeS003G026082F00AtanP3 = N3.frac (4620967333864349118173591418485207929667437165847231797396631605561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F00AtanP3_exact : (q11EdgeS003G026082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G026082F00AtanP3 = N3.frac (4620967333864349118173591418485207929667437165847231797396631605561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e1b479f63a25592
  have hBridge2 : q11EdgeS003G026082F00AtanP2 = N3.frac (277431177806285517784496922528092886334250641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d3853b913dd72404
  have hBridge3 : q11EdgeS003G026082F00AtanDown = N3.frac (-129059154739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129059154739 : Int) * (-129059154739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16656265421945146158121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F00AtanDown ^ 2) = (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) := pow_two q11EdgeS003G026082F00AtanDown
  have hBridge10 : (q11EdgeS003G026082F00AtanDown ^ 2) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (277431177806285517784496922528092886334250641 : Int) * (16656265421945146158121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4620967333864349118173591418485207929667437165847231797396631605561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F00AtanP2 * (q11EdgeS003G026082F00AtanDown ^ 2)) = N3.frac (4620967333864349118173591418485207929667437165847231797396631605561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4620967333864349118173591418485207929667437165847231797396631605561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4620967333864349118173591418485207929667437165847231797396631605561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F00AtanP2 * (q11EdgeS003G026082F00AtanDown ^ 2)) = q11EdgeS003G026082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F00AtanDown ^ 2) 2 q11EdgeS003G026082F00AtanP2 q11EdgeS003G026082F00AtanP3 q11EdgeS003G026082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ea6436095d4d7afb : q11EdgeS003G026082F00AtanP4 = N3.frac (76968058418982810044111163328707553188456802711384511770045872678893771417803343008910881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F00AtanP4_exact : (q11EdgeS003G026082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G026082F00AtanP4 = N3.frac (76968058418982810044111163328707553188456802711384511770045872678893771417803343008910881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea6436095d4d7afb
  have hBridge2 : q11EdgeS003G026082F00AtanP3 = N3.frac (4620967333864349118173591418485207929667437165847231797396631605561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e1b479f63a25592
  have hBridge3 : q11EdgeS003G026082F00AtanDown = N3.frac (-129059154739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129059154739 : Int) * (-129059154739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16656265421945146158121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F00AtanDown ^ 2) = (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) := pow_two q11EdgeS003G026082F00AtanDown
  have hBridge10 : (q11EdgeS003G026082F00AtanDown ^ 2) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4620967333864349118173591418485207929667437165847231797396631605561 : Int) * (16656265421945146158121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (76968058418982810044111163328707553188456802711384511770045872678893771417803343008910881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F00AtanP3 * (q11EdgeS003G026082F00AtanDown ^ 2)) = N3.frac (76968058418982810044111163328707553188456802711384511770045872678893771417803343008910881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76968058418982810044111163328707553188456802711384511770045872678893771417803343008910881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (76968058418982810044111163328707553188456802711384511770045872678893771417803343008910881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F00AtanP3 * (q11EdgeS003G026082F00AtanDown ^ 2)) = q11EdgeS003G026082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F00AtanDown ^ 2) 3 q11EdgeS003G026082F00AtanP3 q11EdgeS003G026082F00AtanP4 q11EdgeS003G026082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7316946cb2065b78 : q11EdgeS003G026082F00AtanP5 = N3.frac (1282000410038357373643874546681967271354787225118277097397814899973469123369025132277337590856928384445623414601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F00AtanP5_exact : (q11EdgeS003G026082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G026082F00AtanP5 = N3.frac (1282000410038357373643874546681967271354787225118277097397814899973469123369025132277337590856928384445623414601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7316946cb2065b78
  have hBridge2 : q11EdgeS003G026082F00AtanP4 = N3.frac (76968058418982810044111163328707553188456802711384511770045872678893771417803343008910881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea6436095d4d7afb
  have hBridge3 : q11EdgeS003G026082F00AtanDown = N3.frac (-129059154739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129059154739 : Int) * (-129059154739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16656265421945146158121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F00AtanDown ^ 2) = (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) := pow_two q11EdgeS003G026082F00AtanDown
  have hBridge10 : (q11EdgeS003G026082F00AtanDown ^ 2) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76968058418982810044111163328707553188456802711384511770045872678893771417803343008910881 : Int) * (16656265421945146158121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1282000410038357373643874546681967271354787225118277097397814899973469123369025132277337590856928384445623414601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F00AtanP4 * (q11EdgeS003G026082F00AtanDown ^ 2)) = N3.frac (1282000410038357373643874546681967271354787225118277097397814899973469123369025132277337590856928384445623414601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1282000410038357373643874546681967271354787225118277097397814899973469123369025132277337590856928384445623414601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1282000410038357373643874546681967271354787225118277097397814899973469123369025132277337590856928384445623414601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F00AtanP4 * (q11EdgeS003G026082F00AtanDown ^ 2)) = q11EdgeS003G026082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F00AtanDown ^ 2) 4 q11EdgeS003G026082F00AtanP4 q11EdgeS003G026082F00AtanP5 q11EdgeS003G026082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aacd2f14f8183619 : q11EdgeS003G026082F00AtanP6 = N3.frac (21353339100641390968522144534306021476361828115101340093045423347810915656072890580011620980438721463587991174140199076763896686124721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F00AtanP6_exact : (q11EdgeS003G026082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G026082F00AtanP6 = N3.frac (21353339100641390968522144534306021476361828115101340093045423347810915656072890580011620980438721463587991174140199076763896686124721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aacd2f14f8183619
  have hBridge2 : q11EdgeS003G026082F00AtanP5 = N3.frac (1282000410038357373643874546681967271354787225118277097397814899973469123369025132277337590856928384445623414601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7316946cb2065b78
  have hBridge3 : q11EdgeS003G026082F00AtanDown = N3.frac (-129059154739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129059154739 : Int) * (-129059154739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16656265421945146158121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F00AtanDown ^ 2) = (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanDown) := pow_two q11EdgeS003G026082F00AtanDown
  have hBridge10 : (q11EdgeS003G026082F00AtanDown ^ 2) = N3.frac (16656265421945146158121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1282000410038357373643874546681967271354787225118277097397814899973469123369025132277337590856928384445623414601 : Int) * (16656265421945146158121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (21353339100641390968522144534306021476361828115101340093045423347810915656072890580011620980438721463587991174140199076763896686124721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F00AtanP5 * (q11EdgeS003G026082F00AtanDown ^ 2)) = N3.frac (21353339100641390968522144534306021476361828115101340093045423347810915656072890580011620980438721463587991174140199076763896686124721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21353339100641390968522144534306021476361828115101340093045423347810915656072890580011620980438721463587991174140199076763896686124721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (21353339100641390968522144534306021476361828115101340093045423347810915656072890580011620980438721463587991174140199076763896686124721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F00AtanP5 * (q11EdgeS003G026082F00AtanDown ^ 2)) = q11EdgeS003G026082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F00AtanDown ^ 2) 5 q11EdgeS003G026082F00AtanP5 q11EdgeS003G026082F00AtanP6 q11EdgeS003G026082F00AtanP5_exact hBridge19
def q11EdgeS003G026082F00AtanSeries : QI := ⟨((-18065525651009204564471046324495334658163653598054472445164903714718201474147837910047359550277815184110337606059538987630918262474084891015836471047552729047771 : Rat) / (45045 * 2 ^ 520)), ((-18065525650849487402828437220980648563997484633048524979678723782270369874230778855874870412908824860397791277489492278386451804247616063746605495041110922534181 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G026082F00AtanShifted : QI := ⟨((1889344663837922208332876113548295617038195643824674283006514706415213115074538554999435618305405551296938949862359984331926838627667337543897134976191068497839807672895472149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1889344663853154023857152266551537099656291870183142226480147675846402346192095380703199764162752824225215682076681304834534066961435999283200069237121038546184171563006754283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G026082F00AtanPositive : QI := ⟨((21272028314607342906115816361313861357273140943748784331407634650826214807992606271905406183537134527261461143921171789575695148498296096123903702741493905597300748169139257877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21272028314622574721713817454283443695158609235054051876787066940739408965831300527447115502824006082852096326789903286457733222175327729562511732662978579410688703821882260971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G026082F00AtanValue : QI := ⟨((198277903727 : Rat) / 137438953472), ((793111614909 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1d2c115e21ab3c33 : q11EdgeS003G026082F00AtanSeries.lo = N3.frac (-18065525651009204564471046324495334658163653598054472445164903714718201474147837910047359550277815184110337606059538987630918262474084891015836471047552729047771) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef1304d9ebe873cb : q11EdgeS003G026082F00AtanSeries.hi = N3.frac (-18065525650849487402828437220980648563997484633048524979678723782270369874230778855874870412908824860397791277489492278386451804247616063746605495041110922534181) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F00AtanSeries_exact : atser q11EdgeS003G026082F00AtanRatio = q11EdgeS003G026082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082F00AtanRatio q11EdgeS003G026082F00AtanDown q11EdgeS003G026082F00AtanUp q11EdgeS003G026082F00AtanH0 q11EdgeS003G026082F00AtanP6 q11EdgeS003G026082F00AtanSeries
    q11EdgeS003G026082F00AtanDown_exact q11EdgeS003G026082F00AtanUp_exact q11EdgeS003G026082F00AtanH0_exact q11EdgeS003G026082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F00AtanDown = N3.frac (-129059154739) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082F00AtanUp = N3.frac (-64529577369) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G026082F00AtanH0 = N3.frac (8906740123763042785949650042479077054119057472180727753920481877393531459269129504696935944009747622102142316987267022672173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fd99ebdf49fc3856
  have hBridge7 : q11EdgeS003G026082F00AtanP6 = N3.frac (21353339100641390968522144534306021476361828115101340093045423347810915656072890580011620980438721463587991174140199076763896686124721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aacd2f14f8183619
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-129059154739 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129059154738 rfl
  have hBridge11 : q11EdgeS003G026082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-129059154739 : Int) * (8906740123763042785949650042479077054119057472180727753920481877393531459269129504696935944009747622102142316987267022672173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1149496351852794549881353539895205128697455715631006730966855384515977002599479060592512283297125058485217681751459682971759796476377847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanH0) = N3.frac (-1149496351852794549881353539895205128697455715631006730966855384515977002599479060592512283297125058485217681751459682971759796476377847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G026082F00AtanDown) = N3.frac (129059154739) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-129059154739) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (129059154739 : Int) * (21353339100641390968522144534306021476361828115101340093045423347810915656072890580011620980438721463587991174140199076763896686124721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2755843895184016371154696529601123919697238405459784553734613949600892380570388890428735252532659845476523107085526247928336681783179681792202819 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G026082F00AtanDown) * q11EdgeS003G026082F00AtanP6) = N3.frac (2755843895184016371154696529601123919697238405459784553734613949600892380570388890428735252532659845476523107085526247928336681783179681792202819) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2755843895184016371154696529601123919697238405459784553734613949600892380570388890428735252532659845476523107085526247928336681783179681792202819 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2755843895184016371154696529601123919697238405459784553734613949600892380570388890428735252532659845476523107085526247928336681783179681792202819 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G026082F00AtanDown) * q11EdgeS003G026082F00AtanP6) / (13 : Rat)) = N3.frac (2755843895184016371154696529601123919697238405459784553734613949600892380570388890428735252532659845476523107085526247928336681783179681792202819) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1149496351852794549881353539895205128697455715631006730966855384515977002599479060592512283297125058485217681751459682971759796476377847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2755843895184016371154696529601123919697238405459784553734613949600892380570388890428735252532659845476523107085526247928336681783179681792202819 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18065525651009204564471046324495334658163653598054472445164903714718201474147837910047359550277815184110337606059538987630918262474084891015836471047552729047771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanH0) - (((-q11EdgeS003G026082F00AtanDown) * q11EdgeS003G026082F00AtanP6) / (13 : Rat))) = N3.frac (-18065525651009204564471046324495334658163653598054472445164903714718201474147837910047359550277815184110337606059538987630918262474084891015836471047552729047771) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1149496351852794549881353539895205128697455715631006730966855384515977002599479060592512283297125058485217681751459682971759796476377847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2755843895184016371154696529601123919697238405459784553734613949600892380570388890428735252532659845476523107085526247928336681783179681792202819 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18065525650990106566277421091043232611213517809290970583015067407760820599477103725850006755267144048810286273330386682498815565575941517811079035852732763512101 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanH0) + (((-q11EdgeS003G026082F00AtanDown) * q11EdgeS003G026082F00AtanP6) / (13 : Rat))) = N3.frac (-18065525650990106566277421091043232611213517809290970583015067407760820599477103725850006755267144048810286273330386682498815565575941517811079035852732763512101) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-64529577369 : Int) * 1099511627776 - (-129059154739 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G026082F00AtanUp - q11EdgeS003G026082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-18065525650990106566277421091043232611213517809290970583015067407760820599477103725850006755267144048810286273330386682498815565575941517811079035852732763512101 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18065525650849487402828437220980648563997484633048524979678723782270369874230778855874870412908824860397791277489492278386451804247616063746605495041110922534181 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanH0) + (((-q11EdgeS003G026082F00AtanDown) * q11EdgeS003G026082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G026082F00AtanUp - q11EdgeS003G026082F00AtanDown)) = N3.frac (-18065525650849487402828437220980648563997484633048524979678723782270369874230778855874870412908824860397791277489492278386451804247616063746605495041110922534181) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G026082F00AtanSeries.lo = N3.frac (-18065525651009204564471046324495334658163653598054472445164903714718201474147837910047359550277815184110337606059538987630918262474084891015836471047552729047771) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d2c115e21ab3c33
  have hBridge53 : q11EdgeS003G026082F00AtanSeries.hi = N3.frac (-18065525650849487402828437220980648563997484633048524979678723782270369874230778855874870412908824860397791277489492278386451804247616063746605495041110922534181) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef1304d9ebe873cb
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-18065525651009204564471046324495334658163653598054472445164903714718201474147837910047359550277815184110337606059538987630918262474084891015836471047552729047771 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18065525651009204564471046324495334658163653598054472445164903714718201474147837910047359550277815184110337606059538987630918262474084891015836471047552729047771 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanH0) - (((-q11EdgeS003G026082F00AtanDown) * q11EdgeS003G026082F00AtanP6) / (13 : Rat))) = q11EdgeS003G026082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-18065525650849487402828437220980648563997484633048524979678723782270369874230778855874870412908824860397791277489492278386451804247616063746605495041110922534181 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18065525650849487402828437220980648563997484633048524979678723782270369874230778855874870412908824860397791277489492278386451804247616063746605495041110922534181 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G026082F00AtanDown * q11EdgeS003G026082F00AtanH0) + (((-q11EdgeS003G026082F00AtanDown) * q11EdgeS003G026082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G026082F00AtanUp - q11EdgeS003G026082F00AtanDown)) = q11EdgeS003G026082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_02d851c0a371834a : q11EdgeS003G026082F00AtanShifted.lo = N3.frac (1889344663837922208332876113548295617038195643824674283006514706415213115074538554999435618305405551296938949862359984331926838627667337543897134976191068497839807672895472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09a7e41d89950ff2 : q11EdgeS003G026082F00AtanShifted.hi = N3.frac (1889344663853154023857152266551537099656291870183142226480147675846402346192095380703199764162752824225215682076681304834534066961435999283200069237121038546184171563006754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F00AtanShifted_exact : atanS q11EdgeS003G026082F00AtanReduced = q11EdgeS003G026082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082F00AtanReduced q11EdgeS003G026082F00AtanRatio q11EdgeS003G026082F00AtanIndex q11EdgeS003G026082F00AtanSeries q11EdgeS003G026082F00AtanShifted
    q11EdgeS003G026082F00AtanIndex_exact q11EdgeS003G026082F00AtanRatio_exact q11EdgeS003G026082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G026082F00AtanSeries.lo = N3.frac (-18065525651009204564471046324495334658163653598054472445164903714718201474147837910047359550277815184110337606059538987630918262474084891015836471047552729047771) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d2c115e21ab3c33
  have hBridge9 : q11EdgeS003G026082F00AtanSeries.hi = N3.frac (-18065525650849487402828437220980648563997484633048524979678723782270369874230778855874870412908824860397791277489492278386451804247616063746605495041110922534181) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef1304d9ebe873cb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18065525651009204564471046324495334658163653598054472445164903714718201474147837910047359550277815184110337606059538987630918262474084891015836471047552729047771 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1889344663837922208332876113548295617038195643824674283006514706415213115074538554999435618305405551296938949862359984331926838627667337543897134976191068497839807672895472149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G026082F00AtanSeries.lo) = N3.frac (1889344663837922208332876113548295617038195643824674283006514706415213115074538554999435618305405551296938949862359984331926838627667337543897134976191068497839807672895472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18065525650849487402828437220980648563997484633048524979678723782270369874230778855874870412908824860397791277489492278386451804247616063746605495041110922534181 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1889344663853154023857152266551537099656291870183142226480147675846402346192095380703199764162752824225215682076681304834534066961435999283200069237121038546184171563006754283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G026082F00AtanSeries.hi) = N3.frac (1889344663853154023857152266551537099656291870183142226480147675846402346192095380703199764162752824225215682076681304834534066961435999283200069237121038546184171563006754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G026082F00AtanShifted.lo = N3.frac (1889344663837922208332876113548295617038195643824674283006514706415213115074538554999435618305405551296938949862359984331926838627667337543897134976191068497839807672895472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02d851c0a371834a
  have hBridge21 : q11EdgeS003G026082F00AtanShifted.hi = N3.frac (1889344663853154023857152266551537099656291870183142226480147675846402346192095380703199764162752824225215682076681304834534066961435999283200069237121038546184171563006754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09a7e41d89950ff2
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1889344663837922208332876113548295617038195643824674283006514706415213115074538554999435618305405551296938949862359984331926838627667337543897134976191068497839807672895472149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1889344663837922208332876113548295617038195643824674283006514706415213115074538554999435618305405551296938949862359984331926838627667337543897134976191068497839807672895472149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G026082F00AtanSeries.lo) = q11EdgeS003G026082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1889344663853154023857152266551537099656291870183142226480147675846402346192095380703199764162752824225215682076681304834534066961435999283200069237121038546184171563006754283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1889344663853154023857152266551537099656291870183142226480147675846402346192095380703199764162752824225215682076681304834534066961435999283200069237121038546184171563006754283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G026082F00AtanSeries.hi) = q11EdgeS003G026082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G026082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ad17dea8922a1bb7 : q11EdgeS003G026082F00AtanPositive.lo = N3.frac (21272028314607342906115816361313861357273140943748784331407634650826214807992606271905406183537134527261461143921171789575695148498296096123903702741493905597300748169139257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d3d0d857c137f099 : q11EdgeS003G026082F00AtanPositive.hi = N3.frac (21272028314622574721713817454283443695158609235054051876787066940739408965831300527447115502824006082852096326789903286457733222175327729562511732662978579410688703821882260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F00AtanPositive_exact : atanP q11EdgeS003G026082F00AtanMagnitude = q11EdgeS003G026082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082F00AtanMagnitude q11EdgeS003G026082F00AtanReduced q11EdgeS003G026082F00AtanShifted q11EdgeS003G026082F00AtanPositive
    q11EdgeS003G026082F00AtanReduced_exact q11EdgeS003G026082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F00AtanMagnitude = N3.frac (911191873331768440509) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (1 : Int) * 117398507387500000000 < (911191873331768440509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793793365944268440508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G026082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G026082F00AtanShifted.lo = N3.frac (1889344663837922208332876113548295617038195643824674283006514706415213115074538554999435618305405551296938949862359984331926838627667337543897134976191068497839807672895472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02d851c0a371834a
  have hBridge24 : q11EdgeS003G026082F00AtanShifted.hi = N3.frac (1889344663853154023857152266551537099656291870183142226480147675846402346192095380703199764162752824225215682076681304834534066961435999283200069237121038546184171563006754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09a7e41d89950ff2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1889344663853154023857152266551537099656291870183142226480147675846402346192095380703199764162752824225215682076681304834534066961435999283200069237121038546184171563006754283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21272028314607342906115816361313861357273140943748784331407634650826214807992606271905406183537134527261461143921171789575695148498296096123903702741493905597300748169139257877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082F00AtanShifted.hi) = N3.frac (21272028314607342906115816361313861357273140943748784331407634650826214807992606271905406183537134527261461143921171789575695148498296096123903702741493905597300748169139257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1889344663837922208332876113548295617038195643824674283006514706415213115074538554999435618305405551296938949862359984331926838627667337543897134976191068497839807672895472149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21272028314622574721713817454283443695158609235054051876787066940739408965831300527447115502824006082852096326789903286457733222175327729562511732662978579410688703821882260971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082F00AtanShifted.lo) = N3.frac (21272028314622574721713817454283443695158609235054051876787066940739408965831300527447115502824006082852096326789903286457733222175327729562511732662978579410688703821882260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G026082F00AtanPositive.lo = N3.frac (21272028314607342906115816361313861357273140943748784331407634650826214807992606271905406183537134527261461143921171789575695148498296096123903702741493905597300748169139257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad17dea8922a1bb7
  have hBridge46 : q11EdgeS003G026082F00AtanPositive.hi = N3.frac (21272028314622574721713817454283443695158609235054051876787066940739408965831300527447115502824006082852096326789903286457733222175327729562511732662978579410688703821882260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3d0d857c137f099
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21272028314607342906115816361313861357273140943748784331407634650826214807992606271905406183537134527261461143921171789575695148498296096123903702741493905597300748169139257877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21272028314607342906115816361313861357273140943748784331407634650826214807992606271905406183537134527261461143921171789575695148498296096123903702741493905597300748169139257877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082F00AtanShifted.hi) = q11EdgeS003G026082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21272028314622574721713817454283443695158609235054051876787066940739408965831300527447115502824006082852096326789903286457733222175327729562511732662978579410688703821882260971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21272028314622574721713817454283443695158609235054051876787066940739408965831300527447115502824006082852096326789903286457733222175327729562511732662978579410688703821882260971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082F00AtanShifted.lo) = q11EdgeS003G026082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G026082F00AtanValue_exact : atanI q11EdgeS003G026082F00AtanArgument = q11EdgeS003G026082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082F00AtanArgument q11EdgeS003G026082F00AtanMagnitude q11EdgeS003G026082F00AtanPositive q11EdgeS003G026082F00AtanValue
    q11EdgeS003G026082F00AtanMagnitude_exact q11EdgeS003G026082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F00AtanArgument = N3.frac (911191873331768440509) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (0 : Int) * 117398507387500000000 ≤ (911191873331768440509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 911191873331768440509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082F00AtanPositive.lo = N3.frac (21272028314607342906115816361313861357273140943748784331407634650826214807992606271905406183537134527261461143921171789575695148498296096123903702741493905597300748169139257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad17dea8922a1bb7
  have hBridge10 : q11EdgeS003G026082F00AtanPositive.hi = N3.frac (21272028314622574721713817454283443695158609235054051876787066940739408965831300527447115502824006082852096326789903286457733222175327729562511732662978579410688703821882260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3d0d857c137f099
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1586223229816 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21272028314607342906115816361313861357273140943748784331407634650826214807992606271905406183537134527261461143921171789575695148498296096123903702741493905597300748169139257877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11102683112264972510140505463370472484711357681768873372936332806931197578029408963336837204135668263787768763717360797721943343911179633761430420138994499272957197164899991552 rfl
  have hInt13 : (21272028314607342906115816361313861357273140943748784331407634650826214807992606271905406183537134527261461143921171789575695148498296096123903702741493905597300748169139257877 : Int) * 1099511627776 < ((1586223229816 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3642304881003198543333907525989447896448506414632111971291153160657837107875447569134852926746367012098400304935233542139075788199761119247287932387349692727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G026082F00AtanPositive.lo) = N3.frac (1586223229816) 1099511627776 := root129_rdn_cert (1586223229816 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1586223229818 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21272028314622574721713817454283443695158609235054051876787066940739408965831300527447115502824006082852096326789903286457733222175327729562511732662978579410688703821882260971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13105253481138850039478678457321426932639560128691432661940101064098353841169874741402202667346196005675997164115517502901393197728306023348839246807242688413317128443444330495 rfl
  have hInt17 : (21272028314622574721713817454283443695158609235054051876787066940739408965831300527447115502824006082852096326789903286457733222175327729562511732662978579410688703821882260971 : Int) * 1099511627776 ≤ (1586223229818 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1639734512129321013995734532038493448520303967709552682287384903490680844734981791069487463535839270210171904537076836959625934382634729659879105719101503586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G026082F00AtanPositive.hi) = N3.frac (1586223229818) 1099511627776 := root129_rup_cert (1586223229818 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082F00AtanValue.lo = N3.frac (198277903727) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G026082F00AtanValue.hi = N3.frac (793111614909) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1586223229816 : Int) * 137438953472 = (198277903727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082F00AtanPositive.lo) = q11EdgeS003G026082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1586223229818 : Int) * 549755813888 = (793111614909 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082F00AtanPositive.hi) = q11EdgeS003G026082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082F00 : EV := ⟨⟨((742080126841 : Rat) / 1099511627776), ((371040063423 : Rat) / 549755813888)⟩, ⟨((578246416605 : Rat) / 549755813888), ((1156492833211 : Rat) / 1099511627776)⟩, ⟨((198277903727 : Rat) / 137438953472), ((793111614909 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G026082F00AtU_exact : edge q11EdgeS003G026082F00U q11EdgeS003G026082Y = q11EdgeS003G026082F00 := by
  refine q11Edge082_exact q11EdgeS003G026082F00U q11EdgeS003G026082Y q11EdgeS003G026082F00LogArgument q11EdgeS003G026082F00AtanArgument q11EdgeS003G026082F00LogValue q11EdgeS003G026082F00AtanValue q11EdgeS003G026082F00
    q11EdgeS003G026082F00LogArgument_exact q11EdgeS003G026082F00AtanArgument_exact q11EdgeS003G026082F00LogValue_exact q11EdgeS003G026082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F00U = N3.frac (911191873331768440509) (320910158181156205000) := rfl
  have hBridge5 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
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
  have hInt17 : 0 < (320910158181156205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320910158181156204999 rfl
  have hInt18 : (0 : Int) * 320910158181156205000 ≤ (911191873331768440509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 911191873331768440509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082F00LogValue.lo = N3.frac (578246416605) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G026082F00LogValue.hi = N3.frac (1156492833211) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (578246416605 : Int) * (549755813888 : Int) = (578246416605 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F00LogValue.lo) = N3.frac (578246416605) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1156492833211 : Int) * (1099511627776 : Int) = (1156492833211 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F00LogValue.hi) = N3.frac (1156492833211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082F00AtanValue.lo = N3.frac (198277903727) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G026082F00AtanValue.hi = N3.frac (793111614909) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((578246416605 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (28490602717 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F00LogValue.lo) - (1 : Rat)) = N3.frac (28490602717) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (176422225195808351224636375040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (911191873331768440509 : Int) * (28490602717 : Int) * (176422225195808351224636375040000 : Int) = (25960405662054401773580568262953 : Int) * 320910158181156205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F00LogValue.lo) - (1 : Rat))) = N3.frac (25960405662054401773580568262953) (176422225195808351224636375040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (275659726868450548788494336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (198277903727 : Int) * (275659726868450548788494336 : Int) = (145484562159201395520078125 : Int) * 64182031636231241 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082F00AtanValue.lo) = N3.frac (145484562159201395520078125) (275659726868450548788494336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (176422225195808351224636375040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (275659726868450548788494336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (176422225195808351224636375040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25960405662054401773580568262953 : Int) * 275659726868450548788494336 + (145484562159201395520078125 : Int) * 176422225195808351224636375040000) * (176422225195808351224636375040000 : Int) = (119070525443943294906430568262953 : Int) * 176422225195808351224636375040000 * 275659726868450548788494336 := rfl
  have hBridge57 : ((q11EdgeS003G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F00AtanValue.lo)) = N3.frac (119070525443943294906430568262953) (176422225195808351224636375040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1156492833211 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (56981205435 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F00LogValue.hi) - (1 : Rat)) = N3.frac (56981205435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (70568890078323340489854550016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (911191873331768440509 : Int) * (56981205435 : Int) * (70568890078323340489854550016000 : Int) = (10384162265003999084098580993283 : Int) * 320910158181156205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F00LogValue.hi) - (1 : Rat))) = N3.frac (10384162265003999084098580993283) (70568890078323340489854550016000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (793111614909 : Int) * (1102638907473802195153977344 : Int) = (581938248637539322751484375 : Int) * 64182031636231241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082F00AtanValue.hi) = N3.frac (581938248637539322751484375) (1102638907473802195153977344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (70568890078323340489854550016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (70568890078323340489854550016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((10384162265003999084098580993283 : Int) * 1102638907473802195153977344 + (581938248637539322751484375 : Int) * 70568890078323340489854550016000) * (70568890078323340489854550016000 : Int) = (47628210177806515740193580993283 : Int) * 70568890078323340489854550016000 * 1102638907473802195153977344 := rfl
  have hBridge77 : ((q11EdgeS003G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F00AtanValue.hi)) = N3.frac (47628210177806515740193580993283) (70568890078323340489854550016000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (176422225195808351224636375040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (742080126841 : Int) * 176422225195808351224636375040000 ≤ (119070525443943294906430568262953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136789884505044846938491377942528 rfl
  have hInt80 : (119070525443943294906430568262953 : Int) * 1099511627776 < ((742080126841 : Int)+1) * 176422225195808351224636375040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39632340690763504286144997097471 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F00AtanValue.lo))) = N3.frac (742080126841) 1099511627776 := root129_rdn_cert (742080126841 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (70568890078323340489854550016000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((742080126846 : Int)-1) * 70568890078323340489854550016000 < (47628210177806515740193580993283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24446015043820835797409472708607 rfl
  have hInt84 : (47628210177806515740193580993283 : Int) * 1099511627776 ≤ (742080126846 : Int) * 70568890078323340489854550016000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46122875034502504692445077307392 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F00AtanValue.hi))) = N3.frac (742080126846) 1099511627776 := root129_rup_cert (742080126846 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082F00.g.lo = N3.frac (742080126841) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (742080126841 : Int) * 1099511627776 = (742080126841 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F00AtanValue.lo))) = q11EdgeS003G026082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082F00.g.hi = N3.frac (371040063423) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (742080126846 : Int) * 549755813888 = (371040063423 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F00AtanValue.hi))) = q11EdgeS003G026082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082F00.l.lo = N3.frac (578246416605) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (578246416605 : Int) * 549755813888 = (578246416605 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F00LogValue.lo) = q11EdgeS003G026082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082F00.l.hi = N3.frac (1156492833211) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1156492833211 : Int) * 1099511627776 = (1156492833211 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F00LogValue.hi) = q11EdgeS003G026082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082F00.a.lo = N3.frac (198277903727) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (198277903727 : Int) * 137438953472 = (198277903727 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G026082F00AtanValue.lo = q11EdgeS003G026082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082F00.a.hi = N3.frac (793111614909) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (793111614909 : Int) * 549755813888 = (793111614909 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G026082F00AtanValue.hi = q11EdgeS003G026082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082F00_exact : edge (q11EdgeS003G026082X + frequencyEdge 0) q11EdgeS003G026082Y = q11EdgeS003G026082F00 := by
  rw [q11EdgeS003G026082F00U_exact]
  exact q11EdgeS003G026082F00AtU_exact

end Li2Lean.P0.Q11Data
end
