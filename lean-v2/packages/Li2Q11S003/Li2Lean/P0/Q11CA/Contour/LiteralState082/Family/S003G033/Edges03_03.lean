/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G033.Coordinates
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
def q11EdgeS003G033082P03U : Rat := ((546156525834973981359 : Rat) / 326084847994099611250)
def q11EdgeS003G033082P03LogArgument : Rat := ((320549544888959155494863046996499679486881 : Rat) / 106331328091335049262665494587401126562500)
def q11EdgeS003G033082P03AtanArgument : Rat := ((546156525834973981359 : Rat) / 149206548706250000000)
theorem q11EdgeS003G033082P03U_exact : q11EdgeS003G033082X - pinnedEdge 3 = q11EdgeS003G033082P03U := by
  have hBridge1 : q11EdgeS003G033082X = N3.frac (2999838223325144953561) (1304339391976398445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1304339391976398445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (326084847994099611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999838223325144953561 : Int) * 32 - (20 : Int) * 1304339391976398445000) * (326084847994099611250 : Int) = (546156525834973981359 : Int) * 1304339391976398445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G033082X - pinnedEdge 3) = N3.frac (546156525834973981359) (326084847994099611250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G033082P03U = N3.frac (546156525834973981359) (326084847994099611250) := rfl
  have hInt9 : (326084847994099611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (326084847994099611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (546156525834973981359 : Int) * 326084847994099611250 = (546156525834973981359 : Int) * 326084847994099611250 := rfl
  have hBridge12 : (q11EdgeS003G033082X - pinnedEdge 3) = q11EdgeS003G033082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G033082P03LogArgument_exact : q11EdgeS003G033082P03U ^ 2 + q11EdgeS003G033082Y ^ 2 = q11EdgeS003G033082P03LogArgument := by
  have hBridge1 : q11EdgeS003G033082P03U = N3.frac (546156525834973981359) (326084847994099611250) := rfl
  have hInt2 : (326084847994099611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (326084847994099611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (106331328091335049262665494587401126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546156525834973981359 : Int) * (546156525834973981359 : Int) * (106331328091335049262665494587401126562500 : Int) = (298286950712128601946073984496499679486881 : Int) * 326084847994099611250 * 326084847994099611250 := rfl
  have hBridge6 : (q11EdgeS003G033082P03U * q11EdgeS003G033082P03U) = N3.frac (298286950712128601946073984496499679486881) (106331328091335049262665494587401126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P03U ^ 2) = (q11EdgeS003G033082P03U * q11EdgeS003G033082P03U) := pow_two q11EdgeS003G033082P03U
  have hBridge8 : (q11EdgeS003G033082P03U ^ 2) = N3.frac (298286950712128601946073984496499679486881) (106331328091335049262665494587401126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt10 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119365238965000000 : Int) * (119365238965000000 : Int) * (68052049978454431528105916535936721 : Int) = (14248060273171554271225000000000000 : Int) * 260867878395279689 * 260867878395279689 := rfl
  have hBridge14 : (q11EdgeS003G033082Y * q11EdgeS003G033082Y) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G033082Y ^ 2) = (q11EdgeS003G033082Y * q11EdgeS003G033082Y) := pow_two q11EdgeS003G033082Y
  have hBridge16 : (q11EdgeS003G033082Y ^ 2) = N3.frac (14248060273171554271225000000000000) (68052049978454431528105916535936721) := hBridge15.trans hBridge14
  have hInt17 : (106331328091335049262665494587401126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68052049978454431528105916535936721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (106331328091335049262665494587401126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((298286950712128601946073984496499679486881 : Int) * 68052049978454431528105916535936721 + (14248060273171554271225000000000000 : Int) * 106331328091335049262665494587401126562500) * (106331328091335049262665494587401126562500 : Int) = (320549544888959155494863046996499679486881 : Int) * 106331328091335049262665494587401126562500 * 68052049978454431528105916535936721 := rfl
  have hBridge21 : ((q11EdgeS003G033082P03U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = N3.frac (320549544888959155494863046996499679486881) (106331328091335049262665494587401126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G033082P03LogArgument = N3.frac (320549544888959155494863046996499679486881) (106331328091335049262665494587401126562500) := rfl
  have hInt23 : (106331328091335049262665494587401126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (106331328091335049262665494587401126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (320549544888959155494863046996499679486881 : Int) * 106331328091335049262665494587401126562500 = (320549544888959155494863046996499679486881 : Int) * 106331328091335049262665494587401126562500 := rfl
  have hBridge26 : ((q11EdgeS003G033082P03U ^ 2) + (q11EdgeS003G033082Y ^ 2)) = q11EdgeS003G033082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G033082P03AtanArgument_exact : q11EdgeS003G033082P03U / q11EdgeS003G033082Y = q11EdgeS003G033082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G033082P03U = N3.frac (546156525834973981359) (326084847994099611250) := rfl
  have hBridge2 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
  have hInt3 : (326084847994099611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149206548706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (119365238965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (546156525834973981359 : Int) * 260867878395279689 * (149206548706250000000 : Int) = (546156525834973981359 : Int) * 326084847994099611250 * (119365238965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G033082P03U / q11EdgeS003G033082Y) = N3.frac (546156525834973981359) (149206548706250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G033082P03AtanArgument = N3.frac (546156525834973981359) (149206548706250000000) := rfl
  have hInt10 : (149206548706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (149206548706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (546156525834973981359 : Int) * 149206548706250000000 = (546156525834973981359 : Int) * 149206548706250000000 := rfl
  have hBridge13 : (q11EdgeS003G033082P03U / q11EdgeS003G033082Y) = q11EdgeS003G033082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G033082P03LogK : Int := 2
def q11EdgeS003G033082P03LogDown : Rat := ((828655012145 : Rat) / 1099511627776)
def q11EdgeS003G033082P03LogUp : Rat := ((414327506073 : Rat) / 549755813888)
def q11EdgeS003G033082P03LogY : Rat := ((-270856615631 : Rat) / 1928166639921)
theorem q11EdgeS003G033082P03LogK_exact : logRed q11EdgeS003G033082P03LogArgument = q11EdgeS003G033082P03LogK := by
  have hBridge1 : q11EdgeS003G033082P03LogArgument = N3.frac (320549544888959155494863046996499679486881) (106331328091335049262665494587401126562500) := rfl
  have hInt2 : (106331328091335049262665494587401126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (25981412179508671556689676690179649973021 : Int) * 320549544888959155494863046996499679486881 + (-78324328297303017392045246527798046049215 : Int) * 106331328091335049262665494587401126562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G033082P03LogArgument.num = (320549544888959155494863046996499679486881 : Int) ∧ q11EdgeS003G033082P03LogArgument.den = (106331328091335049262665494587401126562500 : Nat) := N3.canonical hInt2 (25981412179508671556689676690179649973021) (-78324328297303017392045246527798046049215) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 320549544888959155494863046996499679486881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (320549544888959155494863046996499679486881 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 320549544888959155494863046996499679486881 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 106331328091335049262665494587401126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (106331328091335049262665494587401126562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 106331328091335049262665494587401126562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (106331328091335049262665494587401126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (212662656182670098525330989174802253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (320549544888959155494863046996499679486881 : Int) * 1 * (212662656182670098525330989174802253125000 : Int) = (320549544888959155494863046996499679486881 : Int) * 106331328091335049262665494587401126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G033082P03LogArgument / pow2z (1 : Int)) = N3.frac (320549544888959155494863046996499679486881) (212662656182670098525330989174802253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (212662656182670098525330989174802253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212662656182670098525330989174802253124999 rfl
  have hInt41 : (4 : Int) * 212662656182670098525330989174802253125000 < (320549544888959155494863046996499679486881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110998009936197072383265184290290025960642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G033082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G033082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G033082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 320549544888959155494863046996499679486881 : Int) - (Nat.log2 106331328091335049262665494587401126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G033082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G033082P03LogDown_exact : rdn (q11EdgeS003G033082P03LogArgument / pow2z q11EdgeS003G033082P03LogK) = q11EdgeS003G033082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G033082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P03LogArgument = N3.frac (320549544888959155494863046996499679486881) (106331328091335049262665494587401126562500) := rfl
  have hInt10 : (106331328091335049262665494587401126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (320549544888959155494863046996499679486881 : Int) * 1 * (425325312365340197050661978349604506250000 : Int) = (320549544888959155494863046996499679486881 : Int) * 106331328091335049262665494587401126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P03LogArgument / pow2z q11EdgeS003G033082P03LogK) = N3.frac (320549544888959155494863046996499679486881) (425325312365340197050661978349604506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (425325312365340197050661978349604506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (828655012145 : Int) * 425325312365340197050661978349604506250000 ≤ (320549544888959155494863046996499679486881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38562564462168759731301184342326340956656 rfl
  have hInt18 : (320549544888959155494863046996499679486881 : Int) * 1099511627776 < ((828655012145 : Int)+1) * 425325312365340197050661978349604506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386762747903171437319360794007278165293343 rfl
  have hBridge19 : (rdn (q11EdgeS003G033082P03LogArgument / pow2z q11EdgeS003G033082P03LogK)) = N3.frac (828655012145) 1099511627776 := root129_rdn_cert (828655012145 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P03LogDown = N3.frac (828655012145) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (828655012145 : Int) * 1099511627776 = (828655012145 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G033082P03LogArgument / pow2z q11EdgeS003G033082P03LogK)) = q11EdgeS003G033082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P03LogUp_exact : rup (q11EdgeS003G033082P03LogArgument / pow2z q11EdgeS003G033082P03LogK) = q11EdgeS003G033082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G033082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G033082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G033082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P03LogArgument = N3.frac (320549544888959155494863046996499679486881) (106331328091335049262665494587401126562500) := rfl
  have hInt10 : (106331328091335049262665494587401126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (425325312365340197050661978349604506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (320549544888959155494863046996499679486881 : Int) * 1 * (425325312365340197050661978349604506250000 : Int) = (320549544888959155494863046996499679486881 : Int) * 106331328091335049262665494587401126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P03LogArgument / pow2z q11EdgeS003G033082P03LogK) = N3.frac (320549544888959155494863046996499679486881) (425325312365340197050661978349604506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (425325312365340197050661978349604506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((828655012146 : Int)-1) * 425325312365340197050661978349604506250000 < (320549544888959155494863046996499679486881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38562564462168759731301184342326340956655 rfl
  have hInt18 : (320549544888959155494863046996499679486881 : Int) * 1099511627776 ≤ (828655012146 : Int) * 425325312365340197050661978349604506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 386762747903171437319360794007278165293344 rfl
  have hBridge19 : (rup (q11EdgeS003G033082P03LogArgument / pow2z q11EdgeS003G033082P03LogK)) = N3.frac (828655012146) 1099511627776 := root129_rup_cert (828655012146 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G033082P03LogUp = N3.frac (414327506073) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (828655012146 : Int) * 549755813888 = (414327506073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G033082P03LogArgument / pow2z q11EdgeS003G033082P03LogK)) = q11EdgeS003G033082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G033082P03LogY_exact : logCoordinate q11EdgeS003G033082P03LogDown = q11EdgeS003G033082P03LogY := by
  have hBridge1 : q11EdgeS003G033082P03LogDown = N3.frac (828655012145) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((828655012145 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-270856615631 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G033082P03LogDown - (1 : Rat)) = N3.frac (-270856615631) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((828655012145 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1928166639921 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G033082P03LogDown + (1 : Rat)) = N3.frac (1928166639921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-270856615631 : Int) * 1099511627776 * (1928166639921 : Int) = (-270856615631 : Int) * 1099511627776 * (1928166639921 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G033082P03LogDown - (1 : Rat)) / (q11EdgeS003G033082P03LogDown + (1 : Rat))) = N3.frac (-270856615631) (1928166639921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G033082P03LogDown = ((q11EdgeS003G033082P03LogDown - (1 : Rat)) / (q11EdgeS003G033082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G033082P03LogDown = N3.frac (-270856615631) (1928166639921) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G033082P03LogY = N3.frac (-270856615631) (1928166639921) := rfl
  have hInt23 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-270856615631 : Int) * 1928166639921 = (-270856615631 : Int) * 1928166639921 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G033082P03LogDown = q11EdgeS003G033082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G033082P03LogH0 : Rat := ((39326897365858012934432746697832221181311293671615984387568460724353697577644174968911050738222002884628107431668838880455956 : Rat) / 39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055)
def q11EdgeS003G033082P03LogH1 : Rat := ((3544723861214885887046951628318555412320473586702370129040682065885276512972337785925397441168837341 : Rat) / 10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855)
def q11EdgeS003G033082P03LogH2 : Rat := ((573367135931680440073282967095168917779703007731356312995032778139336897696 : Rat) / 2826376916527945889728215316011773097041344356018682603015376137281121253655)
def q11EdgeS003G033082P03LogH3 : Rat := ((154415800738934473899985105529699195315524464707191 : Rat) / 1064312061351685221748534352692605521852624359476237)
def q11EdgeS003G033082P03LogH4 : Rat := ((4617373584491816160166900 : Rat) / 40896092504346631979748651)
def q11EdgeS003G033082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P03LogP1 : Rat := ((73363306231079273528161 : Rat) / 3717826591304239270886241)
def q11EdgeS003G033082P03LogP2 : Rat := ((5382174701155114961605980774834649092860041921 : Rat) / 13822234563008898983747199385618253530553563110081)
def q11EdgeS003G033082P03LogP3 : Rat := ((394854130790010272338048816910431083939657490228801903388256034037281 : Rat) / 51388671209599016176876642109304965400751715563976047327552293405111295521)
def q11EdgeS003G033082P03LogP4 : Rat := ((28967804513754151045228652764528876501485500172455824487384651424132144589628843569877370241 : Rat) / 191054168314837808650452308396601711066247234573111211677607715454110366594447145788702549323826561)
def q11EdgeS003G033082P03LogP5 : Rat := ((2125173913384586214645421816784411282410473645951318165143843125876825947493620785766420026026723809152116536856801 : Rat) / 710306267340419845720704838587941885290775410577386073678343815866972661218094707341185216354979329142229073540547845247201)
def q11EdgeS003G033082P03LogP6 : Rat := ((155909784601934538174322893397033166855553584739943600674094463572125463668916191454734649460697838246386909798048079457844302408497872961 : Rat) / 2640795528688270812406130720194234121565543035291854061004428127680217427217818234586133469623561547827710769913318030912887674323521064702994661441)
theorem q11EdgeS003G033082P03LogH6_exact : hsum (q11EdgeS003G033082P03LogY ^ 2) 6 0 = q11EdgeS003G033082P03LogH6 := by
  have hBridge1 : q11EdgeS003G033082P03LogY = N3.frac (-270856615631) (1928166639921) := rfl
  have hInt2 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-270856615631 : Int) * (-270856615631 : Int) * (3717826591304239270886241 : Int) = (73363306231079273528161 : Int) * 1928166639921 * 1928166639921 := rfl
  have hBridge6 : (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) = N3.frac (73363306231079273528161) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P03LogY ^ 2) = (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) := pow_two q11EdgeS003G033082P03LogY
  have hBridge8 : (q11EdgeS003G033082P03LogY ^ 2) = N3.frac (73363306231079273528161) (3717826591304239270886241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G033082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G033082P03LogH5_exact : hsum (q11EdgeS003G033082P03LogY ^ 2) 5 1 = q11EdgeS003G033082P03LogH5 := by
  have hBridge1 : q11EdgeS003G033082P03LogY = N3.frac (-270856615631) (1928166639921) := rfl
  have hInt2 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-270856615631 : Int) * (-270856615631 : Int) * (3717826591304239270886241 : Int) = (73363306231079273528161 : Int) * 1928166639921 * 1928166639921 := rfl
  have hBridge6 : (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) = N3.frac (73363306231079273528161) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P03LogY ^ 2) = (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) := pow_two q11EdgeS003G033082P03LogY
  have hBridge8 : (q11EdgeS003G033082P03LogY ^ 2) = N3.frac (73363306231079273528161) (3717826591304239270886241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73363306231079273528161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3717826591304239270886241 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH6)) = q11EdgeS003G033082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P03LogY ^ 2) 5 0 q11EdgeS003G033082P03LogH6 q11EdgeS003G033082P03LogH5 q11EdgeS003G033082P03LogH6_exact hBridge32
theorem q11EdgeS003G033082P03LogH4_exact : hsum (q11EdgeS003G033082P03LogY ^ 2) 4 2 = q11EdgeS003G033082P03LogH4 := by
  have hBridge1 : q11EdgeS003G033082P03LogY = N3.frac (-270856615631) (1928166639921) := rfl
  have hInt2 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-270856615631 : Int) * (-270856615631 : Int) * (3717826591304239270886241 : Int) = (73363306231079273528161 : Int) * 1928166639921 * 1928166639921 := rfl
  have hBridge6 : (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) = N3.frac (73363306231079273528161) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P03LogY ^ 2) = (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) := pow_two q11EdgeS003G033082P03LogY
  have hBridge8 : (q11EdgeS003G033082P03LogY ^ 2) = N3.frac (73363306231079273528161) (3717826591304239270886241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P03LogH4 = N3.frac (4617373584491816160166900) (40896092504346631979748651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40896092504346631979748651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73363306231079273528161 : Int) * (1 : Int) * (40896092504346631979748651 : Int) = (73363306231079273528161 : Int) * 3717826591304239270886241 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH5) = N3.frac (73363306231079273528161) (40896092504346631979748651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40896092504346631979748651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40896092504346631979748651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40896092504346631979748651 + (73363306231079273528161 : Int) * 9) * (40896092504346631979748651 : Int) = (4617373584491816160166900 : Int) * 9 * 40896092504346631979748651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH5)) = N3.frac (4617373584491816160166900) (40896092504346631979748651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40896092504346631979748651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40896092504346631979748651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4617373584491816160166900 : Int) * 40896092504346631979748651 = (4617373584491816160166900 : Int) * 40896092504346631979748651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH5)) = q11EdgeS003G033082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P03LogY ^ 2) 4 1 q11EdgeS003G033082P03LogH5 q11EdgeS003G033082P03LogH4 q11EdgeS003G033082P03LogH5_exact hBridge32
theorem q11EdgeS003G033082P03LogH3_exact : hsum (q11EdgeS003G033082P03LogY ^ 2) 3 3 = q11EdgeS003G033082P03LogH3 := by
  have hBridge1 : q11EdgeS003G033082P03LogY = N3.frac (-270856615631) (1928166639921) := rfl
  have hInt2 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-270856615631 : Int) * (-270856615631 : Int) * (3717826591304239270886241 : Int) = (73363306231079273528161 : Int) * 1928166639921 * 1928166639921 := rfl
  have hBridge6 : (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) = N3.frac (73363306231079273528161) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P03LogY ^ 2) = (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) := pow_two q11EdgeS003G033082P03LogY
  have hBridge8 : (q11EdgeS003G033082P03LogY ^ 2) = N3.frac (73363306231079273528161) (3717826591304239270886241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P03LogH3 = N3.frac (154415800738934473899985105529699195315524464707191) (1064312061351685221748534352692605521852624359476237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P03LogH4 = N3.frac (4617373584491816160166900) (40896092504346631979748651) := rfl
  have hInt19 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40896092504346631979748651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152044580193097888821219193241800788836089194210891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73363306231079273528161 : Int) * (4617373584491816160166900 : Int) * (152044580193097888821219193241800788836089194210891 : Int) = (338745792262369296966558898271200925633610070900 : Int) * 3717826591304239270886241 * 40896092504346631979748651 := rfl
  have hBridge23 : ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH4) = N3.frac (338745792262369296966558898271200925633610070900) (152044580193097888821219193241800788836089194210891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152044580193097888821219193241800788836089194210891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1064312061351685221748534352692605521852624359476237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152044580193097888821219193241800788836089194210891 + (338745792262369296966558898271200925633610070900 : Int) * 7) * (1064312061351685221748534352692605521852624359476237 : Int) = (154415800738934473899985105529699195315524464707191 : Int) * 7 * 152044580193097888821219193241800788836089194210891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH4)) = N3.frac (154415800738934473899985105529699195315524464707191) (1064312061351685221748534352692605521852624359476237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1064312061351685221748534352692605521852624359476237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1064312061351685221748534352692605521852624359476237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154415800738934473899985105529699195315524464707191 : Int) * 1064312061351685221748534352692605521852624359476237 = (154415800738934473899985105529699195315524464707191 : Int) * 1064312061351685221748534352692605521852624359476237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH4)) = q11EdgeS003G033082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P03LogY ^ 2) 3 2 q11EdgeS003G033082P03LogH4 q11EdgeS003G033082P03LogH3 q11EdgeS003G033082P03LogH4_exact hBridge32
theorem q11EdgeS003G033082P03LogH2_exact : hsum (q11EdgeS003G033082P03LogY ^ 2) 2 4 = q11EdgeS003G033082P03LogH2 := by
  have hBridge1 : q11EdgeS003G033082P03LogY = N3.frac (-270856615631) (1928166639921) := rfl
  have hInt2 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-270856615631 : Int) * (-270856615631 : Int) * (3717826591304239270886241 : Int) = (73363306231079273528161 : Int) * 1928166639921 * 1928166639921 := rfl
  have hBridge6 : (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) = N3.frac (73363306231079273528161) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P03LogY ^ 2) = (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) := pow_two q11EdgeS003G033082P03LogY
  have hBridge8 : (q11EdgeS003G033082P03LogY ^ 2) = N3.frac (73363306231079273528161) (3717826591304239270886241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P03LogH2 = N3.frac (573367135931680440073282967095168917779703007731356312995032778139336897696) (2826376916527945889728215316011773097041344356018682603015376137281121253655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P03LogH3 = N3.frac (154415800738934473899985105529699195315524464707191) (1064312061351685221748534352692605521852624359476237) := rfl
  have hInt19 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1064312061351685221748534352692605521852624359476237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (565275383305589177945643063202354619408268871203736520603075227456224250731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73363306231079273528161 : Int) * (154415800738934473899985105529699195315524464707191 : Int) * (565275383305589177945643063202354619408268871203736520603075227456224250731 : Int) = (1618350525218252425527980778562859674286827305523958478391510136622529393 : Int) * 3717826591304239270886241 * 1064312061351685221748534352692605521852624359476237 := rfl
  have hBridge23 : ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH3) = N3.frac (1618350525218252425527980778562859674286827305523958478391510136622529393) (565275383305589177945643063202354619408268871203736520603075227456224250731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (565275383305589177945643063202354619408268871203736520603075227456224250731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2826376916527945889728215316011773097041344356018682603015376137281121253655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 565275383305589177945643063202354619408268871203736520603075227456224250731 + (1618350525218252425527980778562859674286827305523958478391510136622529393 : Int) * 5) * (2826376916527945889728215316011773097041344356018682603015376137281121253655 : Int) = (573367135931680440073282967095168917779703007731356312995032778139336897696 : Int) * 5 * 565275383305589177945643063202354619408268871203736520603075227456224250731 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH3)) = N3.frac (573367135931680440073282967095168917779703007731356312995032778139336897696) (2826376916527945889728215316011773097041344356018682603015376137281121253655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2826376916527945889728215316011773097041344356018682603015376137281121253655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2826376916527945889728215316011773097041344356018682603015376137281121253655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (573367135931680440073282967095168917779703007731356312995032778139336897696 : Int) * 2826376916527945889728215316011773097041344356018682603015376137281121253655 = (573367135931680440073282967095168917779703007731356312995032778139336897696 : Int) * 2826376916527945889728215316011773097041344356018682603015376137281121253655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH3)) = q11EdgeS003G033082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P03LogY ^ 2) 2 3 q11EdgeS003G033082P03LogH3 q11EdgeS003G033082P03LogH2 q11EdgeS003G033082P03LogH3_exact hBridge32
theorem q11EdgeS003G033082P03LogH1_exact : hsum (q11EdgeS003G033082P03LogY ^ 2) 1 5 = q11EdgeS003G033082P03LogH1 := by
  have hBridge1 : q11EdgeS003G033082P03LogY = N3.frac (-270856615631) (1928166639921) := rfl
  have hInt2 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-270856615631 : Int) * (-270856615631 : Int) * (3717826591304239270886241 : Int) = (73363306231079273528161 : Int) * 1928166639921 * 1928166639921 := rfl
  have hBridge6 : (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) = N3.frac (73363306231079273528161) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P03LogY ^ 2) = (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) := pow_two q11EdgeS003G033082P03LogY
  have hBridge8 : (q11EdgeS003G033082P03LogY ^ 2) = N3.frac (73363306231079273528161) (3717826591304239270886241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P03LogH1 = N3.frac (3544723861214885887046951628318555412320473586702370129040682065885276512972337785925397441168837341) (10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P03LogH2 = N3.frac (573367135931680440073282967095168917779703007731356312995032778139336897696) (2826376916527945889728215316011773097041344356018682603015376137281121253655) := rfl
  have hInt19 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2826376916527945889728215316011773097041344356018682603015376137281121253655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73363306231079273528161 : Int) * (573367135931680440073282967095168917779703007731356312995032778139336897696 : Int) * (10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855 : Int) = (42064108776192728455325974380857376105940952861997914951207282559919792074140113132517370232017056 : Int) * 3717826591304239270886241 * 2826376916527945889728215316011773097041344356018682603015376137281121253655 := rfl
  have hBridge23 : ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH2) = N3.frac (42064108776192728455325974380857376105940952861997914951207282559919792074140113132517370232017056) (10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855 + (42064108776192728455325974380857376105940952861997914951207282559919792074140113132517370232017056 : Int) * 3) * (10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855 : Int) = (3544723861214885887046951628318555412320473586702370129040682065885276512972337785925397441168837341 : Int) * 3 * 10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH2)) = N3.frac (3544723861214885887046951628318555412320473586702370129040682065885276512972337785925397441168837341) (10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3544723861214885887046951628318555412320473586702370129040682065885276512972337785925397441168837341 : Int) * 10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855 = (3544723861214885887046951628318555412320473586702370129040682065885276512972337785925397441168837341 : Int) * 10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH2)) = q11EdgeS003G033082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P03LogY ^ 2) 1 4 q11EdgeS003G033082P03LogH2 q11EdgeS003G033082P03LogH1 q11EdgeS003G033082P03LogH2_exact hBridge32
theorem q11EdgeS003G033082P03LogH0_exact : hsum (q11EdgeS003G033082P03LogY ^ 2) 0 6 = q11EdgeS003G033082P03LogH0 := by
  have hBridge1 : q11EdgeS003G033082P03LogY = N3.frac (-270856615631) (1928166639921) := rfl
  have hInt2 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-270856615631 : Int) * (-270856615631 : Int) * (3717826591304239270886241 : Int) = (73363306231079273528161 : Int) * 1928166639921 * 1928166639921 := rfl
  have hBridge6 : (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) = N3.frac (73363306231079273528161) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P03LogY ^ 2) = (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) := pow_two q11EdgeS003G033082P03LogY
  have hBridge8 : (q11EdgeS003G033082P03LogY ^ 2) = N3.frac (73363306231079273528161) (3717826591304239270886241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G033082P03LogH0 = N3.frac (39326897365858012934432746697832221181311293671615984387568460724353697577644174968911050738222002884628107431668838880455956) (39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G033082P03LogH1 = N3.frac (3544723861214885887046951628318555412320473586702370129040682065885276512972337785925397441168837341) (10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855) := rfl
  have hInt19 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73363306231079273528161 : Int) * (3544723861214885887046951628318555412320473586702370129040682065885276512972337785925397441168837341 : Int) * (39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055 : Int) = (260052662134921419793980575495417490318646089859750335259550851670201210648966065145863838698139781805508386938707391859901 : Int) * 3717826591304239270886241 * 10507979257316079475774876961813094108643597901521116642268424349976070162694593018378640212810460855 := rfl
  have hBridge23 : ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH1) = N3.frac (260052662134921419793980575495417490318646089859750335259550851670201210648966065145863838698139781805508386938707391859901) (39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055 + (260052662134921419793980575495417490318646089859750335259550851670201210648966065145863838698139781805508386938707391859901 : Int) * 1) * (39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055 : Int) = (39326897365858012934432746697832221181311293671615984387568460724353697577644174968911050738222002884628107431668838880455956 : Int) * 1 * 39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH1)) = N3.frac (39326897365858012934432746697832221181311293671615984387568460724353697577644174968911050738222002884628107431668838880455956) (39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39326897365858012934432746697832221181311293671615984387568460724353697577644174968911050738222002884628107431668838880455956 : Int) * 39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055 = (39326897365858012934432746697832221181311293671615984387568460724353697577644174968911050738222002884628107431668838880455956 : Int) * 39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G033082P03LogY ^ 2) * q11EdgeS003G033082P03LogH1)) = q11EdgeS003G033082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G033082P03LogY ^ 2) 0 5 q11EdgeS003G033082P03LogH1 q11EdgeS003G033082P03LogH0 q11EdgeS003G033082P03LogH1_exact hBridge32
theorem q11EdgeS003G033082P03LogP0_exact : (q11EdgeS003G033082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P03LogP0 := by
  have hBridge1 : q11EdgeS003G033082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G033082P03LogP1_exact : (q11EdgeS003G033082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P03LogP1 := by
  have hBridge1 : q11EdgeS003G033082P03LogP1 = N3.frac (73363306231079273528161) (3717826591304239270886241) := rfl
  have hBridge2 : q11EdgeS003G033082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P03LogY = N3.frac (-270856615631) (1928166639921) := rfl
  have hInt4 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-270856615631 : Int) * (-270856615631 : Int) * (3717826591304239270886241 : Int) = (73363306231079273528161 : Int) * 1928166639921 * 1928166639921 := rfl
  have hBridge8 : (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) = N3.frac (73363306231079273528161) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P03LogY ^ 2) = (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) := pow_two q11EdgeS003G033082P03LogY
  have hBridge10 : (q11EdgeS003G033082P03LogY ^ 2) = N3.frac (73363306231079273528161) (3717826591304239270886241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (73363306231079273528161 : Int) * (3717826591304239270886241 : Int) = (73363306231079273528161 : Int) * 1 * 3717826591304239270886241 := rfl
  have hBridge15 : (q11EdgeS003G033082P03LogP0 * (q11EdgeS003G033082P03LogY ^ 2)) = N3.frac (73363306231079273528161) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73363306231079273528161 : Int) * 3717826591304239270886241 = (73363306231079273528161 : Int) * 3717826591304239270886241 := rfl
  have hBridge19 : (q11EdgeS003G033082P03LogP0 * (q11EdgeS003G033082P03LogY ^ 2)) = q11EdgeS003G033082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P03LogY ^ 2) 0 q11EdgeS003G033082P03LogP0 q11EdgeS003G033082P03LogP1 q11EdgeS003G033082P03LogP0_exact hBridge19
theorem q11EdgeS003G033082P03LogP2_exact : (q11EdgeS003G033082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P03LogP2 := by
  have hBridge1 : q11EdgeS003G033082P03LogP2 = N3.frac (5382174701155114961605980774834649092860041921) (13822234563008898983747199385618253530553563110081) := rfl
  have hBridge2 : q11EdgeS003G033082P03LogP1 = N3.frac (73363306231079273528161) (3717826591304239270886241) := rfl
  have hBridge3 : q11EdgeS003G033082P03LogY = N3.frac (-270856615631) (1928166639921) := rfl
  have hInt4 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-270856615631 : Int) * (-270856615631 : Int) * (3717826591304239270886241 : Int) = (73363306231079273528161 : Int) * 1928166639921 * 1928166639921 := rfl
  have hBridge8 : (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) = N3.frac (73363306231079273528161) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P03LogY ^ 2) = (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) := pow_two q11EdgeS003G033082P03LogY
  have hBridge10 : (q11EdgeS003G033082P03LogY ^ 2) = N3.frac (73363306231079273528161) (3717826591304239270886241) := hBridge9.trans hBridge8
  have hInt11 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13822234563008898983747199385618253530553563110081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73363306231079273528161 : Int) * (73363306231079273528161 : Int) * (13822234563008898983747199385618253530553563110081 : Int) = (5382174701155114961605980774834649092860041921 : Int) * 3717826591304239270886241 * 3717826591304239270886241 := rfl
  have hBridge15 : (q11EdgeS003G033082P03LogP1 * (q11EdgeS003G033082P03LogY ^ 2)) = N3.frac (5382174701155114961605980774834649092860041921) (13822234563008898983747199385618253530553563110081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13822234563008898983747199385618253530553563110081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13822234563008898983747199385618253530553563110081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5382174701155114961605980774834649092860041921 : Int) * 13822234563008898983747199385618253530553563110081 = (5382174701155114961605980774834649092860041921 : Int) * 13822234563008898983747199385618253530553563110081 := rfl
  have hBridge19 : (q11EdgeS003G033082P03LogP1 * (q11EdgeS003G033082P03LogY ^ 2)) = q11EdgeS003G033082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P03LogY ^ 2) 1 q11EdgeS003G033082P03LogP1 q11EdgeS003G033082P03LogP2 q11EdgeS003G033082P03LogP1_exact hBridge19
theorem q11EdgeS003G033082P03LogP3_exact : (q11EdgeS003G033082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P03LogP3 := by
  have hBridge1 : q11EdgeS003G033082P03LogP3 = N3.frac (394854130790010272338048816910431083939657490228801903388256034037281) (51388671209599016176876642109304965400751715563976047327552293405111295521) := rfl
  have hBridge2 : q11EdgeS003G033082P03LogP2 = N3.frac (5382174701155114961605980774834649092860041921) (13822234563008898983747199385618253530553563110081) := rfl
  have hBridge3 : q11EdgeS003G033082P03LogY = N3.frac (-270856615631) (1928166639921) := rfl
  have hInt4 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-270856615631 : Int) * (-270856615631 : Int) * (3717826591304239270886241 : Int) = (73363306231079273528161 : Int) * 1928166639921 * 1928166639921 := rfl
  have hBridge8 : (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) = N3.frac (73363306231079273528161) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P03LogY ^ 2) = (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) := pow_two q11EdgeS003G033082P03LogY
  have hBridge10 : (q11EdgeS003G033082P03LogY ^ 2) = N3.frac (73363306231079273528161) (3717826591304239270886241) := hBridge9.trans hBridge8
  have hInt11 : (13822234563008898983747199385618253530553563110081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51388671209599016176876642109304965400751715563976047327552293405111295521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5382174701155114961605980774834649092860041921 : Int) * (73363306231079273528161 : Int) * (51388671209599016176876642109304965400751715563976047327552293405111295521 : Int) = (394854130790010272338048816910431083939657490228801903388256034037281 : Int) * 13822234563008898983747199385618253530553563110081 * 3717826591304239270886241 := rfl
  have hBridge15 : (q11EdgeS003G033082P03LogP2 * (q11EdgeS003G033082P03LogY ^ 2)) = N3.frac (394854130790010272338048816910431083939657490228801903388256034037281) (51388671209599016176876642109304965400751715563976047327552293405111295521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51388671209599016176876642109304965400751715563976047327552293405111295521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51388671209599016176876642109304965400751715563976047327552293405111295521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (394854130790010272338048816910431083939657490228801903388256034037281 : Int) * 51388671209599016176876642109304965400751715563976047327552293405111295521 = (394854130790010272338048816910431083939657490228801903388256034037281 : Int) * 51388671209599016176876642109304965400751715563976047327552293405111295521 := rfl
  have hBridge19 : (q11EdgeS003G033082P03LogP2 * (q11EdgeS003G033082P03LogY ^ 2)) = q11EdgeS003G033082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P03LogY ^ 2) 2 q11EdgeS003G033082P03LogP2 q11EdgeS003G033082P03LogP3 q11EdgeS003G033082P03LogP2_exact hBridge19
theorem q11EdgeS003G033082P03LogP4_exact : (q11EdgeS003G033082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P03LogP4 := by
  have hBridge1 : q11EdgeS003G033082P03LogP4 = N3.frac (28967804513754151045228652764528876501485500172455824487384651424132144589628843569877370241) (191054168314837808650452308396601711066247234573111211677607715454110366594447145788702549323826561) := rfl
  have hBridge2 : q11EdgeS003G033082P03LogP3 = N3.frac (394854130790010272338048816910431083939657490228801903388256034037281) (51388671209599016176876642109304965400751715563976047327552293405111295521) := rfl
  have hBridge3 : q11EdgeS003G033082P03LogY = N3.frac (-270856615631) (1928166639921) := rfl
  have hInt4 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-270856615631 : Int) * (-270856615631 : Int) * (3717826591304239270886241 : Int) = (73363306231079273528161 : Int) * 1928166639921 * 1928166639921 := rfl
  have hBridge8 : (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) = N3.frac (73363306231079273528161) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P03LogY ^ 2) = (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) := pow_two q11EdgeS003G033082P03LogY
  have hBridge10 : (q11EdgeS003G033082P03LogY ^ 2) = N3.frac (73363306231079273528161) (3717826591304239270886241) := hBridge9.trans hBridge8
  have hInt11 : (51388671209599016176876642109304965400751715563976047327552293405111295521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (191054168314837808650452308396601711066247234573111211677607715454110366594447145788702549323826561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394854130790010272338048816910431083939657490228801903388256034037281 : Int) * (73363306231079273528161 : Int) * (191054168314837808650452308396601711066247234573111211677607715454110366594447145788702549323826561 : Int) = (28967804513754151045228652764528876501485500172455824487384651424132144589628843569877370241 : Int) * 51388671209599016176876642109304965400751715563976047327552293405111295521 * 3717826591304239270886241 := rfl
  have hBridge15 : (q11EdgeS003G033082P03LogP3 * (q11EdgeS003G033082P03LogY ^ 2)) = N3.frac (28967804513754151045228652764528876501485500172455824487384651424132144589628843569877370241) (191054168314837808650452308396601711066247234573111211677607715454110366594447145788702549323826561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (191054168314837808650452308396601711066247234573111211677607715454110366594447145788702549323826561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (191054168314837808650452308396601711066247234573111211677607715454110366594447145788702549323826561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28967804513754151045228652764528876501485500172455824487384651424132144589628843569877370241 : Int) * 191054168314837808650452308396601711066247234573111211677607715454110366594447145788702549323826561 = (28967804513754151045228652764528876501485500172455824487384651424132144589628843569877370241 : Int) * 191054168314837808650452308396601711066247234573111211677607715454110366594447145788702549323826561 := rfl
  have hBridge19 : (q11EdgeS003G033082P03LogP3 * (q11EdgeS003G033082P03LogY ^ 2)) = q11EdgeS003G033082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P03LogY ^ 2) 3 q11EdgeS003G033082P03LogP3 q11EdgeS003G033082P03LogP4 q11EdgeS003G033082P03LogP3_exact hBridge19
theorem q11EdgeS003G033082P03LogP5_exact : (q11EdgeS003G033082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P03LogP5 := by
  have hBridge1 : q11EdgeS003G033082P03LogP5 = N3.frac (2125173913384586214645421816784411282410473645951318165143843125876825947493620785766420026026723809152116536856801) (710306267340419845720704838587941885290775410577386073678343815866972661218094707341185216354979329142229073540547845247201) := rfl
  have hBridge2 : q11EdgeS003G033082P03LogP4 = N3.frac (28967804513754151045228652764528876501485500172455824487384651424132144589628843569877370241) (191054168314837808650452308396601711066247234573111211677607715454110366594447145788702549323826561) := rfl
  have hBridge3 : q11EdgeS003G033082P03LogY = N3.frac (-270856615631) (1928166639921) := rfl
  have hInt4 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-270856615631 : Int) * (-270856615631 : Int) * (3717826591304239270886241 : Int) = (73363306231079273528161 : Int) * 1928166639921 * 1928166639921 := rfl
  have hBridge8 : (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) = N3.frac (73363306231079273528161) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P03LogY ^ 2) = (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) := pow_two q11EdgeS003G033082P03LogY
  have hBridge10 : (q11EdgeS003G033082P03LogY ^ 2) = N3.frac (73363306231079273528161) (3717826591304239270886241) := hBridge9.trans hBridge8
  have hInt11 : (191054168314837808650452308396601711066247234573111211677607715454110366594447145788702549323826561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (710306267340419845720704838587941885290775410577386073678343815866972661218094707341185216354979329142229073540547845247201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28967804513754151045228652764528876501485500172455824487384651424132144589628843569877370241 : Int) * (73363306231079273528161 : Int) * (710306267340419845720704838587941885290775410577386073678343815866972661218094707341185216354979329142229073540547845247201 : Int) = (2125173913384586214645421816784411282410473645951318165143843125876825947493620785766420026026723809152116536856801 : Int) * 191054168314837808650452308396601711066247234573111211677607715454110366594447145788702549323826561 * 3717826591304239270886241 := rfl
  have hBridge15 : (q11EdgeS003G033082P03LogP4 * (q11EdgeS003G033082P03LogY ^ 2)) = N3.frac (2125173913384586214645421816784411282410473645951318165143843125876825947493620785766420026026723809152116536856801) (710306267340419845720704838587941885290775410577386073678343815866972661218094707341185216354979329142229073540547845247201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (710306267340419845720704838587941885290775410577386073678343815866972661218094707341185216354979329142229073540547845247201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (710306267340419845720704838587941885290775410577386073678343815866972661218094707341185216354979329142229073540547845247201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2125173913384586214645421816784411282410473645951318165143843125876825947493620785766420026026723809152116536856801 : Int) * 710306267340419845720704838587941885290775410577386073678343815866972661218094707341185216354979329142229073540547845247201 = (2125173913384586214645421816784411282410473645951318165143843125876825947493620785766420026026723809152116536856801 : Int) * 710306267340419845720704838587941885290775410577386073678343815866972661218094707341185216354979329142229073540547845247201 := rfl
  have hBridge19 : (q11EdgeS003G033082P03LogP4 * (q11EdgeS003G033082P03LogY ^ 2)) = q11EdgeS003G033082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P03LogY ^ 2) 4 q11EdgeS003G033082P03LogP4 q11EdgeS003G033082P03LogP5 q11EdgeS003G033082P03LogP4_exact hBridge19
theorem q11EdgeS003G033082P03LogP6_exact : (q11EdgeS003G033082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P03LogP6 := by
  have hBridge1 : q11EdgeS003G033082P03LogP6 = N3.frac (155909784601934538174322893397033166855553584739943600674094463572125463668916191454734649460697838246386909798048079457844302408497872961) (2640795528688270812406130720194234121565543035291854061004428127680217427217818234586133469623561547827710769913318030912887674323521064702994661441) := rfl
  have hBridge2 : q11EdgeS003G033082P03LogP5 = N3.frac (2125173913384586214645421816784411282410473645951318165143843125876825947493620785766420026026723809152116536856801) (710306267340419845720704838587941885290775410577386073678343815866972661218094707341185216354979329142229073540547845247201) := rfl
  have hBridge3 : q11EdgeS003G033082P03LogY = N3.frac (-270856615631) (1928166639921) := rfl
  have hInt4 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-270856615631 : Int) * (-270856615631 : Int) * (3717826591304239270886241 : Int) = (73363306231079273528161 : Int) * 1928166639921 * 1928166639921 := rfl
  have hBridge8 : (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) = N3.frac (73363306231079273528161) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P03LogY ^ 2) = (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) := pow_two q11EdgeS003G033082P03LogY
  have hBridge10 : (q11EdgeS003G033082P03LogY ^ 2) = N3.frac (73363306231079273528161) (3717826591304239270886241) := hBridge9.trans hBridge8
  have hInt11 : (710306267340419845720704838587941885290775410577386073678343815866972661218094707341185216354979329142229073540547845247201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2640795528688270812406130720194234121565543035291854061004428127680217427217818234586133469623561547827710769913318030912887674323521064702994661441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2125173913384586214645421816784411282410473645951318165143843125876825947493620785766420026026723809152116536856801 : Int) * (73363306231079273528161 : Int) * (2640795528688270812406130720194234121565543035291854061004428127680217427217818234586133469623561547827710769913318030912887674323521064702994661441 : Int) = (155909784601934538174322893397033166855553584739943600674094463572125463668916191454734649460697838246386909798048079457844302408497872961 : Int) * 710306267340419845720704838587941885290775410577386073678343815866972661218094707341185216354979329142229073540547845247201 * 3717826591304239270886241 := rfl
  have hBridge15 : (q11EdgeS003G033082P03LogP5 * (q11EdgeS003G033082P03LogY ^ 2)) = N3.frac (155909784601934538174322893397033166855553584739943600674094463572125463668916191454734649460697838246386909798048079457844302408497872961) (2640795528688270812406130720194234121565543035291854061004428127680217427217818234586133469623561547827710769913318030912887674323521064702994661441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2640795528688270812406130720194234121565543035291854061004428127680217427217818234586133469623561547827710769913318030912887674323521064702994661441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2640795528688270812406130720194234121565543035291854061004428127680217427217818234586133469623561547827710769913318030912887674323521064702994661441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (155909784601934538174322893397033166855553584739943600674094463572125463668916191454734649460697838246386909798048079457844302408497872961 : Int) * 2640795528688270812406130720194234121565543035291854061004428127680217427217818234586133469623561547827710769913318030912887674323521064702994661441 = (155909784601934538174322893397033166855553584739943600674094463572125463668916191454734649460697838246386909798048079457844302408497872961 : Int) * 2640795528688270812406130720194234121565543035291854061004428127680217427217818234586133469623561547827710769913318030912887674323521064702994661441 := rfl
  have hBridge19 : (q11EdgeS003G033082P03LogP5 * (q11EdgeS003G033082P03LogY ^ 2)) = q11EdgeS003G033082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P03LogY ^ 2) 5 q11EdgeS003G033082P03LogP5 q11EdgeS003G033082P03LogP6 q11EdgeS003G033082P03LogP5_exact hBridge19
def q11EdgeS003G033082P03LogPositive : QI := ⟨((606642838391 : Rat) / 549755813888), ((606642838411 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082P03LogPositive_exact : logPos q11EdgeS003G033082P03LogArgument q11EdgeS003G033082P03LogK = q11EdgeS003G033082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G033082P03LogArgument q11EdgeS003G033082P03LogK q11EdgeS003G033082P03LogDown q11EdgeS003G033082P03LogUp q11EdgeS003G033082P03LogY q11EdgeS003G033082P03LogH0 q11EdgeS003G033082P03LogP6 q11EdgeS003G033082P03LogPositive
    q11EdgeS003G033082P03LogDown_exact q11EdgeS003G033082P03LogUp_exact q11EdgeS003G033082P03LogY_exact q11EdgeS003G033082P03LogH0_exact q11EdgeS003G033082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P03LogDown = N3.frac (828655012145) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G033082P03LogUp = N3.frac (414327506073) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G033082P03LogY = N3.frac (-270856615631) (1928166639921) := rfl
  have hBridge7 : q11EdgeS003G033082P03LogH0 = N3.frac (39326897365858012934432746697832221181311293671615984387568460724353697577644174968911050738222002884628107431668838880455956) (39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055) := rfl
  have hBridge8 : q11EdgeS003G033082P03LogP6 = N3.frac (155909784601934538174322893397033166855553584739943600674094463572125463668916191454734649460697838246386909798048079457844302408497872961) (2640795528688270812406130720194234121565543035291854061004428127680217427217818234586133469623561547827710769913318030912887674323521064702994661441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (828655012145 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 828655012144 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G033082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1928166639921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1928166639920 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-270856615631 : Int) * 1 < (0 : Int) * 1928166639921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270856615630 rfl
  have hBridge16 : q11EdgeS003G033082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G033082P03LogY) = N3.frac (270856615631) (1928166639921) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-270856615631) (1928166639921))
  have hInt18 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75327386684693268124599416258195521197536284060830623952735312501142561093459362635078382269629494953727040131021522014590773299006111655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-270856615631 : Int) * (39326897365858012934432746697832221181311293671615984387568460724353697577644174968911050738222002884628107431668838880455956 : Int) * (75327386684693268124599416258195521197536284060830623952735312501142561093459362635078382269629494953727040131021522014590773299006111655 : Int) = (-10651950323783990191903076877354326433433409830572253417899327501114589305681584078040451844430935835668688532998501289523727232316648236 : Int) * 1928166639921 * 39066844703723091514638766122336803690992647581756234052308909872683496366995208903765186899523863102822599044730131488596055 := rfl
  have hBridge22 : (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogH0) = N3.frac (-10651950323783990191903076877354326433433409830572253417899327501114589305681584078040451844430935835668688532998501289523727232316648236) (75327386684693268124599416258195521197536284060830623952735312501142561093459362635078382269629494953727040131021522014590773299006111655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (75327386684693268124599416258195521197536284060830623952735312501142561093459362635078382269629494953727040131021522014590773299006111655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75327386684693268124599416258195521197536284060830623952735312501142561093459362635078382269629494953727040131021522014590773299006111655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10651950323783990191903076877354326433433409830572253417899327501114589305681584078040451844430935835668688532998501289523727232316648236 : Int) * (75327386684693268124599416258195521197536284060830623952735312501142561093459362635078382269629494953727040131021522014590773299006111655 : Int) = (-21303900647567980383806153754708652866866819661144506835798655002229178611363168156080903688861871671337377065997002579047454464633296472 : Int) * 1 * 75327386684693268124599416258195521197536284060830623952735312501142561093459362635078382269629494953727040131021522014590773299006111655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogH0)) = N3.frac (-21303900647567980383806153754708652866866819661144506835798655002229178611363168156080903688861871671337377065997002579047454464633296472) (75327386684693268124599416258195521197536284060830623952735312501142561093459362635078382269629494953727040131021522014590773299006111655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2640795528688270812406130720194234121565543035291854061004428127680217427217818234586133469623561547827710769913318030912887674323521064702994661441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5091893841269263893000825991977612226657040158530417764389206737251306009021287956762469122183300190407895011837186368093566635255679758026037650177093949986161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (270856615631 : Int) * (155909784601934538174322893397033166855553584739943600674094463572125463668916191454734649460697838246386909798048079457844302408497872961 : Int) * (5091893841269263893000825991977612226657040158530417764389206737251306009021287956762469122183300190407895011837186368093566635255679758026037650177093949986161 : Int) = (42229196601038185545306072410524000350753366199631090940401356618740317958679287911207469684073755814934230301679776491771081085301835924678644853391 : Int) * 1928166639921 * 2640795528688270812406130720194234121565543035291854061004428127680217427217818234586133469623561547827710769913318030912887674323521064702994661441 := rfl
  have hBridge32 : ((-q11EdgeS003G033082P03LogY) * q11EdgeS003G033082P03LogP6) = N3.frac (42229196601038185545306072410524000350753366199631090940401356618740317958679287911207469684073755814934230301679776491771081085301835924678644853391) (5091893841269263893000825991977612226657040158530417764389206737251306009021287956762469122183300190407895011837186368093566635255679758026037650177093949986161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1928166639921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-270856615631 : Int) * (-270856615631 : Int) * (3717826591304239270886241 : Int) = (73363306231079273528161 : Int) * 1928166639921 * 1928166639921 := rfl
  have hBridge37 : (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) = N3.frac (73363306231079273528161) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G033082P03LogY ^ 2) = (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogY) := pow_two q11EdgeS003G033082P03LogY
  have hBridge39 : (q11EdgeS003G033082P03LogY ^ 2) = N3.frac (73363306231079273528161) (3717826591304239270886241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3717826591304239270886241 - (73363306231079273528161 : Int) * 1) * (3717826591304239270886241 : Int) = (3644463285073159997358080 : Int) * 1 * 3717826591304239270886241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G033082P03LogY ^ 2)) = N3.frac (3644463285073159997358080) (3717826591304239270886241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5091893841269263893000825991977612226657040158530417764389206737251306009021287956762469122183300190407895011837186368093566635255679758026037650177093949986161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3717826591304239270886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4991416275143153428683756508207209304101238440817959250528740556287419234279185704174962713549269818653287015168448026815096368647730590018649418355810427207680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3644463285073159997358080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (42229196601038185545306072410524000350753366199631090940401356618740317958679287911207469684073755814934230301679776491771081085301835924678644853391 : Int) * 3717826591304239270886241 * (4991416275143153428683756508207209304101238440817959250528740556287419234279185704174962713549269818653287015168448026815096368647730590018649418355810427207680 : Int) = (42229196601038185545306072410524000350753366199631090940401356618740317958679287911207469684073755814934230301679776491771081085301835924678644853391 : Int) * 5091893841269263893000825991977612226657040158530417764389206737251306009021287956762469122183300190407895011837186368093566635255679758026037650177093949986161 * (3644463285073159997358080 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G033082P03LogY) * q11EdgeS003G033082P03LogP6) / ((1 : Rat) - (q11EdgeS003G033082P03LogY ^ 2))) = N3.frac (42229196601038185545306072410524000350753366199631090940401356618740317958679287911207469684073755814934230301679776491771081085301835924678644853391) (4991416275143153428683756508207209304101238440817959250528740556287419234279185704174962713549269818653287015168448026815096368647730590018649418355810427207680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4991416275143153428683756508207209304101238440817959250528740556287419234279185704174962713549269818653287015168448026815096368647730590018649418355810427207680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2495708137571576714341878254103604652050619220408979625264370278143709617139592852087481356774634909326643507584224013407548184323865295009324709177905213603840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (42229196601038185545306072410524000350753366199631090940401356618740317958679287911207469684073755814934230301679776491771081085301835924678644853391 : Int) * (2495708137571576714341878254103604652050619220408979625264370278143709617139592852087481356774634909326643507584224013407548184323865295009324709177905213603840 : Int) = (42229196601038185545306072410524000350753366199631090940401356618740317958679287911207469684073755814934230301679776491771081085301835924678644853391 : Int) * 1 * 4991416275143153428683756508207209304101238440817959250528740556287419234279185704174962713549269818653287015168448026815096368647730590018649418355810427207680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G033082P03LogY) * q11EdgeS003G033082P03LogP6) / ((1 : Rat) - (q11EdgeS003G033082P03LogY ^ 2)))) = N3.frac (42229196601038185545306072410524000350753366199631090940401356618740317958679287911207469684073755814934230301679776491771081085301835924678644853391) (2495708137571576714341878254103604652050619220408979625264370278143709617139592852087481356774634909326643507584224013407548184323865295009324709177905213603840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G033082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G033082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G033082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G033082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((414327506073 : Int) * 1099511627776 - (828655012145 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G033082P03LogUp - q11EdgeS003G033082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (828655012145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (828655012145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (828655012145 : Int) = (1 : Int) * 1099511627776 * (828655012145 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G033082P03LogUp - q11EdgeS003G033082P03LogDown) / q11EdgeS003G033082P03LogDown) = N3.frac (1) (828655012145) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (75327386684693268124599416258195521197536284060830623952735312501142561093459362635078382269629494953727040131021522014590773299006111655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2495708137571576714341878254103604652050619220408979625264370278143709617139592852087481356774634909326643507584224013407548184323865295009324709177905213603840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (27452789513287343857760660795139651172556811424498775877908073059580805788535521372962294924520984002593078583426464147483030027562518245102571800956957349642240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21303900647567980383806153754708652866866819661144506835798655002229178611363168156080903688861871671337377065997002579047454464633296472 : Int) * 2495708137571576714341878254103604652050619220408979625264370278143709617139592852087481356774634909326643507584224013407548184323865295009324709177905213603840 - (42229196601038185545306072410524000350753366199631090940401356618740317958679287911207469684073755814934230301679776491771081085301835924678644853391 : Int) * 75327386684693268124599416258195521197536284060830623952735312501142561093459362635078382269629494953727040131021522014590773299006111655) * (27452789513287343857760660795139651172556811424498775877908073059580805788535521372962294924520984002593078583426464147483030027562518245102571800956957349642240 : Int) = (-7764128374355303399158880857214070868337308859444025886883568573238611793321168920529074247927727410678264416266694965278223097364450961510275354240217231856677 : Int) * 75327386684693268124599416258195521197536284060830623952735312501142561093459362635078382269629494953727040131021522014590773299006111655 * 2495708137571576714341878254103604652050619220408979625264370278143709617139592852087481356774634909326643507584224013407548184323865295009324709177905213603840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P03LogY) * q11EdgeS003G033082P03LogP6) / ((1 : Rat) - (q11EdgeS003G033082P03LogY ^ 2))))) = N3.frac (-7764128374355303399158880857214070868337308859444025886883568573238611793321168920529074247927727410678264416266694965278223097364450961510275354240217231856677) (27452789513287343857760660795139651172556811424498775877908073059580805788535521372962294924520984002593078583426464147483030027562518245102571800956957349642240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G033082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (27452789513287343857760660795139651172556811424498775877908073059580805788535521372962294924520984002593078583426464147483030027562518245102571800956957349642240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2618102027252897630477968291772809140449219839525106036940390878637390688756515633865575306369875335940654619543692030666640284305812668333298854919143424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7764128374355303399158880857214070868337308859444025886883568573238611793321168920529074247927727410678264416266694965278223097364450961510275354240217231856677 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 27452789513287343857760660795139651172556811424498775877908073059580805788535521372962294924520984002593078583426464147483030027562518245102571800956957349642240) * (2618102027252897630477968291772809140449219839525106036940390878637390688756515633865575306369875335940654619543692030666640284305812668333298854919143424000000000000000000000 : Int) = (2889015095226879872035052739285362077319649891758702679039785088912214928020420967637961012988082522634255208459546927699886766034450280204096812157897011632109944291590944491 : Int) * 27452789513287343857760660795139651172556811424498775877908073059580805788535521372962294924520984002593078583426464147483030027562518245102571800956957349642240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P03LogY) * q11EdgeS003G033082P03LogP6) / ((1 : Rat) - (q11EdgeS003G033082P03LogY ^ 2))))) + ((q11EdgeS003G033082P03LogK : Rat) * L2.lo)) = N3.frac (2889015095226879872035052739285362077319649891758702679039785088912214928020420967637961012988082522634255208459546927699886766034450280204096812157897011632109944291590944491) (2618102027252897630477968291772809140449219839525106036940390878637390688756515633865575306369875335940654619543692030666640284305812668333298854919143424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (75327386684693268124599416258195521197536284060830623952735312501142561093459362635078382269629494953727040131021522014590773299006111655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2495708137571576714341878254103604652050619220408979625264370278143709617139592852087481356774634909326643507584224013407548184323865295009324709177905213603840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1830185967552489590517377386342643411503787428299918391860538203972053719235701424864152994968065600172871905561764276498868668504167883006838120063797156642816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21303900647567980383806153754708652866866819661144506835798655002229178611363168156080903688861871671337377065997002579047454464633296472 : Int) * 2495708137571576714341878254103604652050619220408979625264370278143709617139592852087481356774634909326643507584224013407548184323865295009324709177905213603840 + (42229196601038185545306072410524000350753366199631090940401356618740317958679287911207469684073755814934230301679776491771081085301835924678644853391 : Int) * 75327386684693268124599416258195521197536284060830623952735312501142561093459362635078382269629494953727040131021522014590773299006111655) * (1830185967552489590517377386342643411503787428299918391860538203972053719235701424864152994968065600172871905561764276498868668504167883006838120063797156642816 : Int) = (-517608558228417404929069385014489151687052056781830122032778971503318796513925461695875327592077538508576119222542793242751200969699145175575664259819136338805 : Int) * 75327386684693268124599416258195521197536284060830623952735312501142561093459362635078382269629494953727040131021522014590773299006111655 * 2495708137571576714341878254103604652050619220408979625264370278143709617139592852087481356774634909326643507584224013407548184323865295009324709177905213603840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P03LogY) * q11EdgeS003G033082P03LogP6) / ((1 : Rat) - (q11EdgeS003G033082P03LogY ^ 2))))) = N3.frac (-517608558228417404929069385014489151687052056781830122032778971503318796513925461695875327592077538508576119222542793242751200969699145175575664259819136338805) (1830185967552489590517377386342643411503787428299918391860538203972053719235701424864152994968065600172871905561764276498868668504167883006838120063797156642816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1830185967552489590517377386342643411503787428299918391860538203972053719235701424864152994968065600172871905561764276498868668504167883006838120063797156642816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (828655012145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9150929837762447952586886931713217057518937141499591959302691019860268596178507124320764974840328000864359527808821382494343342520839415034190600318985783214080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-517608558228417404929069385014489151687052056781830122032778971503318796513925461695875327592077538508576119222542793242751200969699145175575664259819136338805 : Int) * 828655012145 + (1 : Int) * 1830185967552489590517377386342643411503787428299918391860538203972053719235701424864152994968065600172871905561764276498868668504167883006838120063797156642816) * (9150929837762447952586886931713217057518937141499591959302691019860268596178507124320764974840328000864359527808821382494343342520839415034190600318985783214080 : Int) = (-2588042791131043912972040353965919422574195223027500499160088697150607084071519668585016233923347358573996715669381540121429878183968829881544880313927487650121 : Int) * 1830185967552489590517377386342643411503787428299918391860538203972053719235701424864152994968065600172871905561764276498868668504167883006838120063797156642816 * 828655012145 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P03LogY) * q11EdgeS003G033082P03LogP6) / ((1 : Rat) - (q11EdgeS003G033082P03LogY ^ 2))))) + ((q11EdgeS003G033082P03LogUp - q11EdgeS003G033082P03LogDown) / q11EdgeS003G033082P03LogDown)) = N3.frac (-2588042791131043912972040353965919422574195223027500499160088697150607084071519668585016233923347358573996715669381540121429878183968829881544880313927487650121) (9150929837762447952586886931713217057518937141499591959302691019860268596178507124320764974840328000864359527808821382494343342520839415034190600318985783214080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G033082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9150929837762447952586886931713217057518937141499591959302691019860268596178507124320764974840328000864359527808821382494343342520839415034190600318985783214080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (872700675750965876825989430590936380149739946508368678980130292879130229585505211288525102123291778646884873181230676888880094768604222777766284973047808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2588042791131043912972040353965919422574195223027500499160088697150607084071519668585016233923347358573996715669381540121429878183968829881544880313927487650121 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 9150929837762447952586886931713217057518937141499591959302691019860268596178507124320764974840328000864359527808821382494343342520839415034190600318985783214080) * (872700675750965876825989430590936380149739946508368678980130292879130229585505211288525102123291778646884873181230676888880094768604222777766284973047808000000000000000000000 : Int) = (963005031772879904025012333737429477189557919850652627802423890385562098709800574827595177627712013570135967056413367764710880145797563244931442337237993052420053897123545863 : Int) * 9150929837762447952586886931713217057518937141499591959302691019860268596178507124320764974840328000864359527808821382494343342520839415034190600318985783214080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P03LogY) * q11EdgeS003G033082P03LogP6) / ((1 : Rat) - (q11EdgeS003G033082P03LogY ^ 2))))) + ((q11EdgeS003G033082P03LogUp - q11EdgeS003G033082P03LogDown) / q11EdgeS003G033082P03LogDown)) + ((q11EdgeS003G033082P03LogK : Rat) * L2.hi)) = N3.frac (963005031772879904025012333737429477189557919850652627802423890385562098709800574827595177627712013570135967056413367764710880145797563244931442337237993052420053897123545863) (872700675750965876825989430590936380149739946508368678980130292879130229585505211288525102123291778646884873181230676888880094768604222777766284973047808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2618102027252897630477968291772809140449219839525106036940390878637390688756515633865575306369875335940654619543692030666640284305812668333298854919143424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1213285676782 : Int) * 2618102027252897630477968291772809140449219839525106036940390878637390688756515633865575306369875335940654619543692030666640284305812668333298854919143424000000000000000000000 ≤ (2889015095226879872035052739285362077319649891758702679039785088912214928020420967637961012988082522634255208459546927699886766034450280204096812157897011632109944291590944491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2484226265845510077747020048021639055913678535510139995896136898805542649617276839391299566879559089579538476407725759296079725269994302383291317022429749443838566040669782016 rfl
  have hInt115 : (2889015095226879872035052739285362077319649891758702679039785088912214928020420967637961012988082522634255208459546927699886766034450280204096812157897011632109944291590944491 : Int) * 1099511627776 < ((1213285676782 : Int)+1) * 2618102027252897630477968291772809140449219839525106036940390878637390688756515633865575306369875335940654619543692030666640284305812668333298854919143424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133875761407387552730948243751170084535541304014966041044253979831848039139238794474275739490316246361116143135966271370560559035818365950007537896713674556161433959330217983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P03LogY) * q11EdgeS003G033082P03LogP6) / ((1 : Rat) - (q11EdgeS003G033082P03LogY ^ 2))))) + ((q11EdgeS003G033082P03LogK : Rat) * L2.lo))) = N3.frac (1213285676782) 1099511627776 := root129_rdn_cert (1213285676782 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (872700675750965876825989430590936380149739946508368678980130292879130229585505211288525102123291778646884873181230676888880094768604222777766284973047808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1213285676822 : Int)-1) * 872700675750965876825989430590936380149739946508368678980130292879130229585505211288525102123291778646884873181230676888880094768604222777766284973047808000000000000000000000 < (963005031772879904025012333737429477189557919850652627802423890385562098709800574827595177627712013570135967056413367764710880145797563244931442337237993052420053897123545863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423086096603659748600998264566509838277185193969907029559502052692810903608876276507284323000169358884760008450538009082923154808047011660956208507293988531962356004120690687 rfl
  have hInt119 : (963005031772879904025012333737429477189557919850652627802423890385562098709800574827595177627712013570135967056413367764710880145797563244931442337237993052420053897123545863 : Int) * 1099511627776 ≤ (1213285676822 : Int) * 872700675750965876825989430590936380149739946508368678980130292879130229585505211288525102123291778646884873181230676888880094768604222777766284973047808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 449614579147306128224991166024426541872554752538461649420628240186319325976628934781240779123122419762124864730692667805956939960557211116810076465753819468037643995879309312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P03LogY) * q11EdgeS003G033082P03LogP6) / ((1 : Rat) - (q11EdgeS003G033082P03LogY ^ 2))))) + ((q11EdgeS003G033082P03LogUp - q11EdgeS003G033082P03LogDown) / q11EdgeS003G033082P03LogDown)) + ((q11EdgeS003G033082P03LogK : Rat) * L2.hi))) = N3.frac (1213285676822) 1099511627776 := root129_rup_cert (1213285676822 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G033082P03LogPositive.lo = N3.frac (606642838391) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G033082P03LogPositive.hi = N3.frac (606642838411) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1213285676782 : Int) * 549755813888 = (606642838391 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G033082P03LogY) * q11EdgeS003G033082P03LogP6) / ((1 : Rat) - (q11EdgeS003G033082P03LogY ^ 2))))) + ((q11EdgeS003G033082P03LogK : Rat) * L2.lo))) = q11EdgeS003G033082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1213285676822 : Int) * 549755813888 = (606642838411 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G033082P03LogY * q11EdgeS003G033082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G033082P03LogY) * q11EdgeS003G033082P03LogP6) / ((1 : Rat) - (q11EdgeS003G033082P03LogY ^ 2))))) + ((q11EdgeS003G033082P03LogUp - q11EdgeS003G033082P03LogDown) / q11EdgeS003G033082P03LogDown)) + ((q11EdgeS003G033082P03LogK : Rat) * L2.hi))) = q11EdgeS003G033082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G033082P03LogValue : QI := ⟨((606642838391 : Rat) / 549755813888), ((606642838411 : Rat) / 549755813888)⟩
theorem q11EdgeS003G033082P03LogValue_exact : logI q11EdgeS003G033082P03LogArgument = q11EdgeS003G033082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G033082P03LogArgument q11EdgeS003G033082P03LogK q11EdgeS003G033082P03LogPositive q11EdgeS003G033082P03LogValue q11EdgeS003G033082P03LogK_exact q11EdgeS003G033082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P03LogArgument = N3.frac (320549544888959155494863046996499679486881) (106331328091335049262665494587401126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106331328091335049262665494587401126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106331328091335049262665494587401126562499 rfl
  have hInt7 : (0 : Int) * 106331328091335049262665494587401126562500 < (320549544888959155494863046996499679486881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320549544888959155494863046996499679486880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G033082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P03LogPositive.lo = N3.frac (606642838391) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G033082P03LogPositive.hi = N3.frac (606642838411) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G033082P03LogValue.lo = N3.frac (606642838391) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G033082P03LogValue.hi = N3.frac (606642838411) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (606642838391 : Int) * 549755813888 = (606642838391 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G033082P03LogPositive.lo = q11EdgeS003G033082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (606642838411 : Int) * 549755813888 = (606642838411 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G033082P03LogPositive.hi = q11EdgeS003G033082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G033082P03AtanMagnitude : Rat := ((546156525834973981359 : Rat) / 149206548706250000000)
def q11EdgeS003G033082P03AtanReduced : Rat := ((149206548706250000000 : Rat) / 546156525834973981359)
def q11EdgeS003G033082P03AtanRatio : Rat := ((50669668990026018641 : Rat) / 2333832652046145925436)
def q11EdgeS003G033082P03AtanDown : Rat := ((11935708025 : Rat) / 549755813888)
def q11EdgeS003G033082P03AtanUp : Rat := ((23871416051 : Rat) / 1099511627776)
def q11EdgeS003G033082P03AtanIndex : Nat := 1
theorem q11EdgeS003G033082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G033082P03AtanArgument = q11EdgeS003G033082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G033082P03AtanArgument = N3.frac (546156525834973981359) (149206548706250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (149206548706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149206548706249999999 rfl
  have hInt5 : (0 : Int) * 149206548706250000000 ≤ (546156525834973981359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546156525834973981359 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G033082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G033082P03AtanMagnitude = N3.frac (546156525834973981359) (149206548706250000000) := rfl
  have hInt8 : (149206548706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (149206548706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (546156525834973981359 : Int) * 149206548706250000000 = (546156525834973981359 : Int) * 149206548706250000000 := rfl
  have hBridge11 : q11EdgeS003G033082P03AtanArgument = q11EdgeS003G033082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G033082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G033082P03AtanMagnitude = q11EdgeS003G033082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G033082P03AtanMagnitude = N3.frac (546156525834973981359) (149206548706250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (149206548706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149206548706249999999 rfl
  have hInt5 : (1 : Int) * 149206548706250000000 < (546156525834973981359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396949977128723981358 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G033082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (149206548706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (546156525834973981359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (546156525834973981359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 149206548706250000000 * (546156525834973981359 : Int) = (149206548706250000000 : Int) * 1 * (546156525834973981359 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G033082P03AtanMagnitude) = N3.frac (149206548706250000000) (546156525834973981359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G033082P03AtanReduced = N3.frac (149206548706250000000) (546156525834973981359) := rfl
  have hInt14 : (546156525834973981359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (546156525834973981359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (149206548706250000000 : Int) * 546156525834973981359 = (149206548706250000000 : Int) * 546156525834973981359 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G033082P03AtanMagnitude) = q11EdgeS003G033082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G033082P03AtanIndex_exact : atIdx q11EdgeS003G033082P03AtanReduced = q11EdgeS003G033082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G033082P03AtanReduced = N3.frac (149206548706250000000) (546156525834973981359) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (546156525834973981359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546156525834973981358 rfl
  have hInt12 : (1 : Int) * 546156525834973981359 ≤ (149206548706250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 647495863815026018641 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G033082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (546156525834973981359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546156525834973981358 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (149206548706250000000 : Int) * 8 < (3 : Int) * 546156525834973981359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 444817187854921944076 rfl
  have hBridge25 : q11EdgeS003G033082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G033082P03AtanIndex]
theorem q11EdgeS003G033082P03AtanRatio_exact : (q11EdgeS003G033082P03AtanReduced - (q11EdgeS003G033082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G033082P03AtanReduced * ((q11EdgeS003G033082P03AtanIndex : Rat) / 4)) = q11EdgeS003G033082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G033082P03AtanReduced = N3.frac (149206548706250000000) (546156525834973981359) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G033082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G033082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G033082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G033082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (546156525834973981359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2184626103339895925436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((149206548706250000000 : Int) * 4 - (1 : Int) * 546156525834973981359) * (2184626103339895925436 : Int) = (50669668990026018641 : Int) * 546156525834973981359 * 4 := rfl
  have hBridge16 : (q11EdgeS003G033082P03AtanReduced - ((q11EdgeS003G033082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (50669668990026018641) (2184626103339895925436) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (546156525834973981359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (546156525834973981359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149206548706250000000 : Int) * (1 : Int) * (546156525834973981359 : Int) = (37301637176562500000 : Int) * 546156525834973981359 * 4 := rfl
  have hBridge22 : (q11EdgeS003G033082P03AtanReduced * ((q11EdgeS003G033082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (37301637176562500000) (546156525834973981359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (546156525834973981359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (546156525834973981359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 546156525834973981359 + (37301637176562500000 : Int) * 1) * (546156525834973981359 : Int) = (583458163011536481359 : Int) * 1 * 546156525834973981359 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G033082P03AtanReduced * ((q11EdgeS003G033082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (583458163011536481359) (546156525834973981359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2184626103339895925436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (546156525834973981359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2333832652046145925436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (583458163011536481359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (50669668990026018641 : Int) * 546156525834973981359 * (2333832652046145925436 : Int) = (50669668990026018641 : Int) * 2184626103339895925436 * (583458163011536481359 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082P03AtanReduced - ((q11EdgeS003G033082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P03AtanReduced * ((q11EdgeS003G033082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (50669668990026018641) (2333832652046145925436) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G033082P03AtanRatio = N3.frac (50669668990026018641) (2333832652046145925436) := rfl
  have hInt35 : (2333832652046145925436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2333832652046145925436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (50669668990026018641 : Int) * 2333832652046145925436 = (50669668990026018641 : Int) * 2333832652046145925436 := rfl
  have hBridge38 : ((q11EdgeS003G033082P03AtanReduced - ((q11EdgeS003G033082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G033082P03AtanReduced * ((q11EdgeS003G033082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G033082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G033082P03AtanDown_exact : rdn q11EdgeS003G033082P03AtanRatio = q11EdgeS003G033082P03AtanDown := by
  have hBridge1 : q11EdgeS003G033082P03AtanRatio = N3.frac (50669668990026018641) (2333832652046145925436) := rfl
  have hInt2 : 0 < (2333832652046145925436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23871416050 : Int) * 2333832652046145925436 ≤ (50669668990026018641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2026184479463395724616 rfl
  have hInt4 : (50669668990026018641 : Int) * 1099511627776 < ((23871416050 : Int)+1) * 2333832652046145925436 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307648172582750200819 rfl
  have hBridge5 : (rdn q11EdgeS003G033082P03AtanRatio) = N3.frac (23871416050) 1099511627776 := root129_rdn_cert (23871416050 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P03AtanDown = N3.frac (11935708025) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23871416050 : Int) * 549755813888 = (11935708025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G033082P03AtanRatio) = q11EdgeS003G033082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G033082P03AtanUp_exact : rup q11EdgeS003G033082P03AtanRatio = q11EdgeS003G033082P03AtanUp := by
  have hBridge1 : q11EdgeS003G033082P03AtanRatio = N3.frac (50669668990026018641) (2333832652046145925436) := rfl
  have hInt2 : 0 < (2333832652046145925436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23871416051 : Int)-1) * 2333832652046145925436 < (50669668990026018641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2026184479463395724615 rfl
  have hInt4 : (50669668990026018641 : Int) * 1099511627776 ≤ (23871416051 : Int) * 2333832652046145925436 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307648172582750200820 rfl
  have hBridge5 : (rup q11EdgeS003G033082P03AtanRatio) = N3.frac (23871416051) 1099511627776 := root129_rup_cert (23871416051 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G033082P03AtanUp = N3.frac (23871416051) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23871416051 : Int) * 1099511627776 = (23871416051 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G033082P03AtanRatio) = q11EdgeS003G033082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G033082P03AtanH0 : Rat := ((1747283277654113600782015815126692850822532708944856920399132775604290554366620869920993222328324096397073179825943783857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G033082P03AtanH1 : Rat := ((1926849632386653849202515433446409129252642933728644972312264496488333024026498057457321178119551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G033082P03AtanH2 : Rat := ((19125201824630273456740945692929940260235393975868944812858762888429151637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G033082P03AtanH3 : Rat := ((9039727329609353588446694357812637670591106339039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G033082P03AtanH4 : Rat := ((3323263853805707785836359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G033082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G033082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G033082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G033082P03AtanP1 : Rat := ((142461126058049400625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G033082P03AtanP2 : Rat := ((20295172437727441956694940412921750390625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G033082P03AtanP3 : Rat := ((2891273119020938857841502592428356007479574958951640869140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G033082P03AtanP4 : Rat := ((411894024277091638867594176371733977894254400141961881062293820657617340087890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G033082P03AtanP5 : Rat := ((58678886515096012108567199831422612737394285383386916984722255940989921322861767335052585601806640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G033082P03AtanP6 : Rat := ((8359460248773068074639836051881543970179815912159870678117866242043372985778607218859643317572767804756224155426025390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G033082P03AtanH6_exact : hsum (-q11EdgeS003G033082P03AtanDown ^ 2) 6 0 = q11EdgeS003G033082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G033082P03AtanDown = N3.frac (11935708025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11935708025 : Int) * (11935708025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142461126058049400625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P03AtanDown ^ 2) = (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) := pow_two q11EdgeS003G033082P03AtanDown
  have hBridge8 : (q11EdgeS003G033082P03AtanDown ^ 2) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P03AtanDown ^ 2)) = N3.frac (-142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G033082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G033082P03AtanH5_exact : hsum (-q11EdgeS003G033082P03AtanDown ^ 2) 5 1 = q11EdgeS003G033082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G033082P03AtanDown = N3.frac (11935708025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11935708025 : Int) * (11935708025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142461126058049400625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P03AtanDown ^ 2) = (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) := pow_two q11EdgeS003G033082P03AtanDown
  have hBridge8 : (q11EdgeS003G033082P03AtanDown ^ 2) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P03AtanDown ^ 2)) = N3.frac (-142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-142461126058049400625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH6)) = q11EdgeS003G033082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P03AtanDown ^ 2) 5 0 q11EdgeS003G033082P03AtanH6 q11EdgeS003G033082P03AtanH5 q11EdgeS003G033082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_07bb12427a99eef6 : q11EdgeS003G033082P03AtanH4 = N3.frac (3323263853805707785836359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P03AtanH4_exact : hsum (-q11EdgeS003G033082P03AtanDown ^ 2) 4 2 = q11EdgeS003G033082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G033082P03AtanDown = N3.frac (11935708025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11935708025 : Int) * (11935708025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142461126058049400625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P03AtanDown ^ 2) = (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) := pow_two q11EdgeS003G033082P03AtanDown
  have hBridge8 : (q11EdgeS003G033082P03AtanDown ^ 2) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P03AtanDown ^ 2)) = N3.frac (-142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P03AtanH4 = N3.frac (3323263853805707785836359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_07bb12427a99eef6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-142461126058049400625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-142461126058049400625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH5) = N3.frac (-142461126058049400625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-142461126058049400625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323263853805707785836359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH5)) = N3.frac (3323263853805707785836359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323263853805707785836359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323263853805707785836359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH5)) = q11EdgeS003G033082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P03AtanDown ^ 2) 4 1 q11EdgeS003G033082P03AtanH5 q11EdgeS003G033082P03AtanH4 q11EdgeS003G033082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2fd61d1e0a8b97a5 : q11EdgeS003G033082P03AtanH3 = N3.frac (9039727329609353588446694357812637670591106339039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P03AtanH3_exact : hsum (-q11EdgeS003G033082P03AtanDown ^ 2) 3 3 = q11EdgeS003G033082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G033082P03AtanDown = N3.frac (11935708025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11935708025 : Int) * (11935708025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142461126058049400625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P03AtanDown ^ 2) = (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) := pow_two q11EdgeS003G033082P03AtanDown
  have hBridge8 : (q11EdgeS003G033082P03AtanDown ^ 2) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P03AtanDown ^ 2)) = N3.frac (-142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P03AtanH3 = N3.frac (9039727329609353588446694357812637670591106339039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2fd61d1e0a8b97a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P03AtanH4 = N3.frac (3323263853805707785836359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_07bb12427a99eef6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-142461126058049400625 : Int) * (3323263853805707785836359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-473435910801173991229363517051930504282324375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH4) = N3.frac (-473435910801173991229363517051930504282324375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-473435910801173991229363517051930504282324375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9039727329609353588446694357812637670591106339039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH4)) = N3.frac (9039727329609353588446694357812637670591106339039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9039727329609353588446694357812637670591106339039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9039727329609353588446694357812637670591106339039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH4)) = q11EdgeS003G033082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P03AtanDown ^ 2) 3 2 q11EdgeS003G033082P03AtanH4 q11EdgeS003G033082P03AtanH3 q11EdgeS003G033082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_20c63cbdaf2d318f : q11EdgeS003G033082P03AtanH2 = N3.frac (19125201824630273456740945692929940260235393975868944812858762888429151637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P03AtanH2_exact : hsum (-q11EdgeS003G033082P03AtanDown ^ 2) 2 4 = q11EdgeS003G033082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G033082P03AtanDown = N3.frac (11935708025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11935708025 : Int) * (11935708025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142461126058049400625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P03AtanDown ^ 2) = (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) := pow_two q11EdgeS003G033082P03AtanDown
  have hBridge8 : (q11EdgeS003G033082P03AtanDown ^ 2) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P03AtanDown ^ 2)) = N3.frac (-142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P03AtanH2 = N3.frac (19125201824630273456740945692929940260235393975868944812858762888429151637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_20c63cbdaf2d318f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P03AtanH3 = N3.frac (9039727329609353588446694357812637670591106339039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2fd61d1e0a8b97a5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-142461126058049400625 : Int) * (9039727329609353588446694357812637670591106339039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1287809734633872405639511460394858791816018997473343610350851988499375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH3) = N3.frac (-1287809734633872405639511460394858791816018997473343610350851988499375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1287809734633872405639511460394858791816018997473343610350851988499375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19125201824630273456740945692929940260235393975868944812858762888429151637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH3)) = N3.frac (19125201824630273456740945692929940260235393975868944812858762888429151637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19125201824630273456740945692929940260235393975868944812858762888429151637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19125201824630273456740945692929940260235393975868944812858762888429151637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH3)) = q11EdgeS003G033082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P03AtanDown ^ 2) 2 3 q11EdgeS003G033082P03AtanH3 q11EdgeS003G033082P03AtanH2 q11EdgeS003G033082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fded5e39f4a53bba : q11EdgeS003G033082P03AtanH1 = N3.frac (1926849632386653849202515433446409129252642933728644972312264496488333024026498057457321178119551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P03AtanH1_exact : hsum (-q11EdgeS003G033082P03AtanDown ^ 2) 1 5 = q11EdgeS003G033082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G033082P03AtanDown = N3.frac (11935708025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11935708025 : Int) * (11935708025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142461126058049400625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P03AtanDown ^ 2) = (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) := pow_two q11EdgeS003G033082P03AtanDown
  have hBridge8 : (q11EdgeS003G033082P03AtanDown ^ 2) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P03AtanDown ^ 2)) = N3.frac (-142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P03AtanH1 = N3.frac (1926849632386653849202515433446409129252642933728644972312264496488333024026498057457321178119551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fded5e39f4a53bba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P03AtanH2 = N3.frac (19125201824630273456740945692929940260235393975868944812858762888429151637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_20c63cbdaf2d318f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-142461126058049400625 : Int) * (19125201824630273456740945692929940260235393975868944812858762888429151637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-544919557604857958617434230022661658391225116615925569636329319998056658376813852461017514625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH2) = N3.frac (-544919557604857958617434230022661658391225116615925569636329319998056658376813852461017514625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-544919557604857958617434230022661658391225116615925569636329319998056658376813852461017514625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1926849632386653849202515433446409129252642933728644972312264496488333024026498057457321178119551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH2)) = N3.frac (1926849632386653849202515433446409129252642933728644972312264496488333024026498057457321178119551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1926849632386653849202515433446409129252642933728644972312264496488333024026498057457321178119551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1926849632386653849202515433446409129252642933728644972312264496488333024026498057457321178119551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH2)) = q11EdgeS003G033082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P03AtanDown ^ 2) 1 4 q11EdgeS003G033082P03AtanH2 q11EdgeS003G033082P03AtanH1 q11EdgeS003G033082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dd5ae02e2f6e4b26 : q11EdgeS003G033082P03AtanH0 = N3.frac (1747283277654113600782015815126692850822532708944856920399132775604290554366620869920993222328324096397073179825943783857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P03AtanH0_exact : hsum (-q11EdgeS003G033082P03AtanDown ^ 2) 0 6 = q11EdgeS003G033082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G033082P03AtanDown = N3.frac (11935708025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11935708025 : Int) * (11935708025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142461126058049400625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G033082P03AtanDown ^ 2) = (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) := pow_two q11EdgeS003G033082P03AtanDown
  have hBridge8 : (q11EdgeS003G033082P03AtanDown ^ 2) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G033082P03AtanDown ^ 2)) = N3.frac (-142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G033082P03AtanH0 = N3.frac (1747283277654113600782015815126692850822532708944856920399132775604290554366620869920993222328324096397073179825943783857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dd5ae02e2f6e4b26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G033082P03AtanH1 = N3.frac (1926849632386653849202515433446409129252642933728644972312264496488333024026498057457321178119551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fded5e39f4a53bba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-142461126058049400625 : Int) * (1926849632386653849202515433446409129252642933728644972312264496488333024026498057457321178119551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-274501168374341240984171394876708660363887178826570217709933460815697642823415116452314608331682103982384800144119375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH1) = N3.frac (-274501168374341240984171394876708660363887178826570217709933460815697642823415116452314608331682103982384800144119375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-274501168374341240984171394876708660363887178826570217709933460815697642823415116452314608331682103982384800144119375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747283277654113600782015815126692850822532708944856920399132775604290554366620869920993222328324096397073179825943783857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH1)) = N3.frac (1747283277654113600782015815126692850822532708944856920399132775604290554366620869920993222328324096397073179825943783857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747283277654113600782015815126692850822532708944856920399132775604290554366620869920993222328324096397073179825943783857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747283277654113600782015815126692850822532708944856920399132775604290554366620869920993222328324096397073179825943783857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G033082P03AtanDown ^ 2)) * q11EdgeS003G033082P03AtanH1)) = q11EdgeS003G033082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G033082P03AtanDown ^ 2) 0 5 q11EdgeS003G033082P03AtanH1 q11EdgeS003G033082P03AtanH0 q11EdgeS003G033082P03AtanH1_exact hBridge33
theorem q11EdgeS003G033082P03AtanP0_exact : (q11EdgeS003G033082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G033082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G033082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G033082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5a77adeaefe1ce58 : q11EdgeS003G033082P03AtanP1 = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P03AtanP1_exact : (q11EdgeS003G033082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G033082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G033082P03AtanP1 = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5a77adeaefe1ce58
  have hBridge2 : q11EdgeS003G033082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G033082P03AtanDown = N3.frac (11935708025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11935708025 : Int) * (11935708025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142461126058049400625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P03AtanDown ^ 2) = (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) := pow_two q11EdgeS003G033082P03AtanDown
  have hBridge10 : (q11EdgeS003G033082P03AtanDown ^ 2) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (142461126058049400625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142461126058049400625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P03AtanP0 * (q11EdgeS003G033082P03AtanDown ^ 2)) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142461126058049400625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (142461126058049400625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P03AtanP0 * (q11EdgeS003G033082P03AtanDown ^ 2)) = q11EdgeS003G033082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P03AtanDown ^ 2) 0 q11EdgeS003G033082P03AtanP0 q11EdgeS003G033082P03AtanP1 q11EdgeS003G033082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9cbd1df3ca4501a4 : q11EdgeS003G033082P03AtanP2 = N3.frac (20295172437727441956694940412921750390625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P03AtanP2_exact : (q11EdgeS003G033082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G033082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G033082P03AtanP2 = N3.frac (20295172437727441956694940412921750390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9cbd1df3ca4501a4
  have hBridge2 : q11EdgeS003G033082P03AtanP1 = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5a77adeaefe1ce58
  have hBridge3 : q11EdgeS003G033082P03AtanDown = N3.frac (11935708025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11935708025 : Int) * (11935708025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142461126058049400625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P03AtanDown ^ 2) = (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) := pow_two q11EdgeS003G033082P03AtanDown
  have hBridge10 : (q11EdgeS003G033082P03AtanDown ^ 2) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142461126058049400625 : Int) * (142461126058049400625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (20295172437727441956694940412921750390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P03AtanP1 * (q11EdgeS003G033082P03AtanDown ^ 2)) = N3.frac (20295172437727441956694940412921750390625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20295172437727441956694940412921750390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (20295172437727441956694940412921750390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P03AtanP1 * (q11EdgeS003G033082P03AtanDown ^ 2)) = q11EdgeS003G033082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P03AtanDown ^ 2) 1 q11EdgeS003G033082P03AtanP1 q11EdgeS003G033082P03AtanP2 q11EdgeS003G033082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6abae8ffac38bfbc : q11EdgeS003G033082P03AtanP3 = N3.frac (2891273119020938857841502592428356007479574958951640869140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P03AtanP3_exact : (q11EdgeS003G033082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G033082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G033082P03AtanP3 = N3.frac (2891273119020938857841502592428356007479574958951640869140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6abae8ffac38bfbc
  have hBridge2 : q11EdgeS003G033082P03AtanP2 = N3.frac (20295172437727441956694940412921750390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9cbd1df3ca4501a4
  have hBridge3 : q11EdgeS003G033082P03AtanDown = N3.frac (11935708025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11935708025 : Int) * (11935708025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142461126058049400625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P03AtanDown ^ 2) = (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) := pow_two q11EdgeS003G033082P03AtanDown
  have hBridge10 : (q11EdgeS003G033082P03AtanDown ^ 2) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20295172437727441956694940412921750390625 : Int) * (142461126058049400625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2891273119020938857841502592428356007479574958951640869140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P03AtanP2 * (q11EdgeS003G033082P03AtanDown ^ 2)) = N3.frac (2891273119020938857841502592428356007479574958951640869140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2891273119020938857841502592428356007479574958951640869140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2891273119020938857841502592428356007479574958951640869140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P03AtanP2 * (q11EdgeS003G033082P03AtanDown ^ 2)) = q11EdgeS003G033082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P03AtanDown ^ 2) 2 q11EdgeS003G033082P03AtanP2 q11EdgeS003G033082P03AtanP3 q11EdgeS003G033082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4b2c371d8bd2a8bc : q11EdgeS003G033082P03AtanP4 = N3.frac (411894024277091638867594176371733977894254400141961881062293820657617340087890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P03AtanP4_exact : (q11EdgeS003G033082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G033082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G033082P03AtanP4 = N3.frac (411894024277091638867594176371733977894254400141961881062293820657617340087890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4b2c371d8bd2a8bc
  have hBridge2 : q11EdgeS003G033082P03AtanP3 = N3.frac (2891273119020938857841502592428356007479574958951640869140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6abae8ffac38bfbc
  have hBridge3 : q11EdgeS003G033082P03AtanDown = N3.frac (11935708025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11935708025 : Int) * (11935708025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142461126058049400625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P03AtanDown ^ 2) = (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) := pow_two q11EdgeS003G033082P03AtanDown
  have hBridge10 : (q11EdgeS003G033082P03AtanDown ^ 2) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2891273119020938857841502592428356007479574958951640869140625 : Int) * (142461126058049400625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (411894024277091638867594176371733977894254400141961881062293820657617340087890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P03AtanP3 * (q11EdgeS003G033082P03AtanDown ^ 2)) = N3.frac (411894024277091638867594176371733977894254400141961881062293820657617340087890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (411894024277091638867594176371733977894254400141961881062293820657617340087890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (411894024277091638867594176371733977894254400141961881062293820657617340087890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P03AtanP3 * (q11EdgeS003G033082P03AtanDown ^ 2)) = q11EdgeS003G033082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P03AtanDown ^ 2) 3 q11EdgeS003G033082P03AtanP3 q11EdgeS003G033082P03AtanP4 q11EdgeS003G033082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7ef19f0c004df30f : q11EdgeS003G033082P03AtanP5 = N3.frac (58678886515096012108567199831422612737394285383386916984722255940989921322861767335052585601806640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P03AtanP5_exact : (q11EdgeS003G033082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G033082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G033082P03AtanP5 = N3.frac (58678886515096012108567199831422612737394285383386916984722255940989921322861767335052585601806640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7ef19f0c004df30f
  have hBridge2 : q11EdgeS003G033082P03AtanP4 = N3.frac (411894024277091638867594176371733977894254400141961881062293820657617340087890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4b2c371d8bd2a8bc
  have hBridge3 : q11EdgeS003G033082P03AtanDown = N3.frac (11935708025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11935708025 : Int) * (11935708025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142461126058049400625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P03AtanDown ^ 2) = (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) := pow_two q11EdgeS003G033082P03AtanDown
  have hBridge10 : (q11EdgeS003G033082P03AtanDown ^ 2) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (411894024277091638867594176371733977894254400141961881062293820657617340087890625 : Int) * (142461126058049400625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (58678886515096012108567199831422612737394285383386916984722255940989921322861767335052585601806640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P03AtanP4 * (q11EdgeS003G033082P03AtanDown ^ 2)) = N3.frac (58678886515096012108567199831422612737394285383386916984722255940989921322861767335052585601806640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58678886515096012108567199831422612737394285383386916984722255940989921322861767335052585601806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (58678886515096012108567199831422612737394285383386916984722255940989921322861767335052585601806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P03AtanP4 * (q11EdgeS003G033082P03AtanDown ^ 2)) = q11EdgeS003G033082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P03AtanDown ^ 2) 4 q11EdgeS003G033082P03AtanP4 q11EdgeS003G033082P03AtanP5 q11EdgeS003G033082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9dacd98f7b4c99ab : q11EdgeS003G033082P03AtanP6 = N3.frac (8359460248773068074639836051881543970179815912159870678117866242043372985778607218859643317572767804756224155426025390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P03AtanP6_exact : (q11EdgeS003G033082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G033082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G033082P03AtanP6 = N3.frac (8359460248773068074639836051881543970179815912159870678117866242043372985778607218859643317572767804756224155426025390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9dacd98f7b4c99ab
  have hBridge2 : q11EdgeS003G033082P03AtanP5 = N3.frac (58678886515096012108567199831422612737394285383386916984722255940989921322861767335052585601806640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7ef19f0c004df30f
  have hBridge3 : q11EdgeS003G033082P03AtanDown = N3.frac (11935708025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11935708025 : Int) * (11935708025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (142461126058049400625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G033082P03AtanDown ^ 2) = (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanDown) := pow_two q11EdgeS003G033082P03AtanDown
  have hBridge10 : (q11EdgeS003G033082P03AtanDown ^ 2) = N3.frac (142461126058049400625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58678886515096012108567199831422612737394285383386916984722255940989921322861767335052585601806640625 : Int) * (142461126058049400625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8359460248773068074639836051881543970179815912159870678117866242043372985778607218859643317572767804756224155426025390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G033082P03AtanP5 * (q11EdgeS003G033082P03AtanDown ^ 2)) = N3.frac (8359460248773068074639836051881543970179815912159870678117866242043372985778607218859643317572767804756224155426025390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8359460248773068074639836051881543970179815912159870678117866242043372985778607218859643317572767804756224155426025390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8359460248773068074639836051881543970179815912159870678117866242043372985778607218859643317572767804756224155426025390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G033082P03AtanP5 * (q11EdgeS003G033082P03AtanDown ^ 2)) = q11EdgeS003G033082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G033082P03AtanDown ^ 2) 5 q11EdgeS003G033082P03AtanP5 q11EdgeS003G033082P03AtanP6 q11EdgeS003G033082P03AtanP5_exact hBridge19
def q11EdgeS003G033082P03AtanSeries : QI := ⟨((81939728577172828831292940703974169924887715704690910990017772947709773904729147192584981603149627376706369280168746649324618574746954840173952688768171475 : Rat) / (9009 * 2 ^ 507)), ((81939728580605913876572438111585441363283877757894182931671446848923674983323832684151766391078403780773173732432131286001369496531151016393437632899564077 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G033082P03AtanShifted : QI := ⟨((480015199117075358618159594621163477511162459704904220638498935645874343891739113926032120661634407413979306056676323987725188568050149159897775333694209007961672517752047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((480015199118712381138620167464793588737137048816115783356321737387746752555888950612630121448945991385332984664271284533231889791869082874873288191022716558935785885068049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G033082P03AtanPositive : QI := ⟨((2347300838291016248008470729491431808837256605228308845292089191161156708648298262840568846776137913825442995071794767030516793735930245177751683974335552989829463105672431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2347300838292653270537930928795796887747236573361346531289428511516555109343836945942931639241858223707729101737789407309840736822940459617740025891790367152747374295575313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G033082P03AtanValue : QI := ⟨((1433884271113 : Rat) / 1099511627776), ((1433884271115 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_81fa51f16881dc31 : q11EdgeS003G033082P03AtanSeries.lo = N3.frac (81939728577172828831292940703974169924887715704690910990017772947709773904729147192584981603149627376706369280168746649324618574746954840173952688768171475) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_193d14038e7b69b9 : q11EdgeS003G033082P03AtanSeries.hi = N3.frac (81939728580605913876572438111585441363283877757894182931671446848923674983323832684151766391078403780773173732432131286001369496531151016393437632899564077) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P03AtanSeries_exact : atser q11EdgeS003G033082P03AtanRatio = q11EdgeS003G033082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G033082P03AtanRatio q11EdgeS003G033082P03AtanDown q11EdgeS003G033082P03AtanUp q11EdgeS003G033082P03AtanH0 q11EdgeS003G033082P03AtanP6 q11EdgeS003G033082P03AtanSeries
    q11EdgeS003G033082P03AtanDown_exact q11EdgeS003G033082P03AtanUp_exact q11EdgeS003G033082P03AtanH0_exact q11EdgeS003G033082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P03AtanDown = N3.frac (11935708025) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G033082P03AtanUp = N3.frac (23871416051) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G033082P03AtanH0 = N3.frac (1747283277654113600782015815126692850822532708944856920399132775604290554366620869920993222328324096397073179825943783857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dd5ae02e2f6e4b26
  have hBridge7 : q11EdgeS003G033082P03AtanP6 = N3.frac (8359460248773068074639836051881543970179815912159870678117866242043372985778607218859643317572767804756224155426025390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9dacd98f7b4c99ab
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (11935708025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11935708025 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G033082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (11935708025 : Int) * (1747283277654113600782015815126692850822532708944856920399132775604290554366620869920993222328324096397073179825943783857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (20855063039044506879115552440284584251272631504978118027284715272820654994185375509248479919714787102167419938960785324180860352425 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanH0) = N3.frac (20855063039044506879115552440284584251272631504978118027284715272820654994185375509248479919714787102167419938960785324180860352425) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11935708025 : Int) * (8359460248773068074639836051881543970179815912159870678117866242043372985778607218859643317572767804756224155426025390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (99776076775949205022349990149126860714265589475789263535773608001033679344425933055465976094190908208690497820617258548736572265625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanP6) = N3.frac (99776076775949205022349990149126860714265589475789263535773608001033679344425933055465976094190908208690497820617258548736572265625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (99776076775949205022349990149126860714265589475789263535773608001033679344425933055465976094190908208690497820617258548736572265625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (99776076775949205022349990149126860714265589475789263535773608001033679344425933055465976094190908208690497820617258548736572265625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanP6) / (13 : Rat)) = N3.frac (99776076775949205022349990149126860714265589475789263535773608001033679344425933055465976094190908208690497820617258548736572265625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((20855063039044506879115552440284584251272631504978118027284715272820654994185375509248479919714787102167419938960785324180860352425 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (99776076775949205022349990149126860714265589475789263535773608001033679344425933055465976094190908208690497820617258548736572265625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (81939728577172828831292940703974169924887715704690910990017772947709773904729147192584981603149627376706369280168746649324618574746954840173952688768171475 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanH0) - ((q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanP6) / (13 : Rat))) = N3.frac (81939728577172828831292940703974169924887715704690910990017772947709773904729147192584981603149627376706369280168746649324618574746954840173952688768171475) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((20855063039044506879115552440284584251272631504978118027284715272820654994185375509248479919714787102167419938960785324180860352425 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (99776076775949205022349990149126860714265589475789263535773608001033679344425933055465976094190908208690497820617258548736572265625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (81939728577172828831431230346385635523048692791037600818967745054723217823989729413274414282721001719921245123035295248101863604726330360522501577928327725 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanH0) + ((q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanP6) / (13 : Rat))) = N3.frac (81939728577172828831431230346385635523048692791037600818967745054723217823989729413274414282721001719921245123035295248101863604726330360522501577928327725) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23871416051 : Int) * 549755813888 - (11935708025 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G033082P03AtanUp - q11EdgeS003G033082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((81939728577172828831431230346385635523048692791037600818967745054723217823989729413274414282721001719921245123035295248101863604726330360522501577928327725 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (81939728580605913876572438111585441363283877757894182931671446848923674983323832684151766391078403780773173732432131286001369496531151016393437632899564077 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanH0) + ((q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P03AtanUp - q11EdgeS003G033082P03AtanDown)) = N3.frac (81939728580605913876572438111585441363283877757894182931671446848923674983323832684151766391078403780773173732432131286001369496531151016393437632899564077) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G033082P03AtanSeries.lo = N3.frac (81939728577172828831292940703974169924887715704690910990017772947709773904729147192584981603149627376706369280168746649324618574746954840173952688768171475) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81fa51f16881dc31
  have hBridge52 : q11EdgeS003G033082P03AtanSeries.hi = N3.frac (81939728580605913876572438111585441363283877757894182931671446848923674983323832684151766391078403780773173732432131286001369496531151016393437632899564077) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_193d14038e7b69b9
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (81939728577172828831292940703974169924887715704690910990017772947709773904729147192584981603149627376706369280168746649324618574746954840173952688768171475 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (81939728577172828831292940703974169924887715704690910990017772947709773904729147192584981603149627376706369280168746649324618574746954840173952688768171475 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanH0) - ((q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanP6) / (13 : Rat))) = q11EdgeS003G033082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (81939728580605913876572438111585441363283877757894182931671446848923674983323832684151766391078403780773173732432131286001369496531151016393437632899564077 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (81939728580605913876572438111585441363283877757894182931671446848923674983323832684151766391078403780773173732432131286001369496531151016393437632899564077 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanH0) + ((q11EdgeS003G033082P03AtanDown * q11EdgeS003G033082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G033082P03AtanUp - q11EdgeS003G033082P03AtanDown)) = q11EdgeS003G033082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fee1d7f94900f4d6 : q11EdgeS003G033082P03AtanShifted.lo = N3.frac (480015199117075358618159594621163477511162459704904220638498935645874343891739113926032120661634407413979306056676323987725188568050149159897775333694209007961672517752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51b3444d2d3d834f : q11EdgeS003G033082P03AtanShifted.hi = N3.frac (480015199118712381138620167464793588737137048816115783356321737387746752555888950612630121448945991385332984664271284533231889791869082874873288191022716558935785885068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P03AtanShifted_exact : atanS q11EdgeS003G033082P03AtanReduced = q11EdgeS003G033082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G033082P03AtanReduced q11EdgeS003G033082P03AtanRatio q11EdgeS003G033082P03AtanIndex q11EdgeS003G033082P03AtanSeries q11EdgeS003G033082P03AtanShifted
    q11EdgeS003G033082P03AtanIndex_exact q11EdgeS003G033082P03AtanRatio_exact q11EdgeS003G033082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G033082P03AtanSeries.lo = N3.frac (81939728577172828831292940703974169924887715704690910990017772947709773904729147192584981603149627376706369280168746649324618574746954840173952688768171475) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81fa51f16881dc31
  have hBridge9 : q11EdgeS003G033082P03AtanSeries.hi = N3.frac (81939728580605913876572438111585441363283877757894182931671446848923674983323832684151766391078403780773173732432131286001369496531151016393437632899564077) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_193d14038e7b69b9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (81939728577172828831292940703974169924887715704690910990017772947709773904729147192584981603149627376706369280168746649324618574746954840173952688768171475 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (480015199117075358618159594621163477511162459704904220638498935645874343891739113926032120661634407413979306056676323987725188568050149159897775333694209007961672517752047 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G033082P03AtanSeries.lo) = N3.frac (480015199117075358618159594621163477511162459704904220638498935645874343891739113926032120661634407413979306056676323987725188568050149159897775333694209007961672517752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (81939728580605913876572438111585441363283877757894182931671446848923674983323832684151766391078403780773173732432131286001369496531151016393437632899564077 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (480015199118712381138620167464793588737137048816115783356321737387746752555888950612630121448945991385332984664271284533231889791869082874873288191022716558935785885068049 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G033082P03AtanSeries.hi) = N3.frac (480015199118712381138620167464793588737137048816115783356321737387746752555888950612630121448945991385332984664271284533231889791869082874873288191022716558935785885068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G033082P03AtanShifted.lo = N3.frac (480015199117075358618159594621163477511162459704904220638498935645874343891739113926032120661634407413979306056676323987725188568050149159897775333694209007961672517752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fee1d7f94900f4d6
  have hBridge21 : q11EdgeS003G033082P03AtanShifted.hi = N3.frac (480015199118712381138620167464793588737137048816115783356321737387746752555888950612630121448945991385332984664271284533231889791869082874873288191022716558935785885068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51b3444d2d3d834f
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (480015199117075358618159594621163477511162459704904220638498935645874343891739113926032120661634407413979306056676323987725188568050149159897775333694209007961672517752047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (480015199117075358618159594621163477511162459704904220638498935645874343891739113926032120661634407413979306056676323987725188568050149159897775333694209007961672517752047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G033082P03AtanSeries.lo) = q11EdgeS003G033082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (480015199118712381138620167464793588737137048816115783356321737387746752555888950612630121448945991385332984664271284533231889791869082874873288191022716558935785885068049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (480015199118712381138620167464793588737137048816115783356321737387746752555888950612630121448945991385332984664271284533231889791869082874873288191022716558935785885068049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G033082P03AtanSeries.hi) = q11EdgeS003G033082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G033082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c2bd1071283b1861 : q11EdgeS003G033082P03AtanPositive.lo = N3.frac (2347300838291016248008470729491431808837256605228308845292089191161156708648298262840568846776137913825442995071794767030516793735930245177751683974335552989829463105672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11b6c7ab10212c16 : q11EdgeS003G033082P03AtanPositive.hi = N3.frac (2347300838292653270537930928795796887747236573361346531289428511516555109343836945942931639241858223707729101737789407309840736822940459617740025891790367152747374295575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G033082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G033082P03AtanPositive_exact : atanP q11EdgeS003G033082P03AtanMagnitude = q11EdgeS003G033082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G033082P03AtanMagnitude q11EdgeS003G033082P03AtanReduced q11EdgeS003G033082P03AtanShifted q11EdgeS003G033082P03AtanPositive
    q11EdgeS003G033082P03AtanReduced_exact q11EdgeS003G033082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P03AtanMagnitude = N3.frac (546156525834973981359) (149206548706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (149206548706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149206548706249999999 rfl
  have hInt7 : (1 : Int) * 149206548706250000000 < (546156525834973981359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396949977128723981358 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G033082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G033082P03AtanShifted.lo = N3.frac (480015199117075358618159594621163477511162459704904220638498935645874343891739113926032120661634407413979306056676323987725188568050149159897775333694209007961672517752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fee1d7f94900f4d6
  have hBridge24 : q11EdgeS003G033082P03AtanShifted.hi = N3.frac (480015199118712381138620167464793588737137048816115783356321737387746752555888950612630121448945991385332984664271284533231889791869082874873288191022716558935785885068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51b3444d2d3d834f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (480015199118712381138620167464793588737137048816115783356321737387746752555888950612630121448945991385332984664271284533231889791869082874873288191022716558935785885068049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2347300838291016248008470729491431808837256605228308845292089191161156708648298262840568846776137913825442995071794767030516793735930245177751683974335552989829463105672431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P03AtanShifted.hi) = N3.frac (2347300838291016248008470729491431808837256605228308845292089191161156708648298262840568846776137913825442995071794767030516793735930245177751683974335552989829463105672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (480015199117075358618159594621163477511162459704904220638498935645874343891739113926032120661634407413979306056676323987725188568050149159897775333694209007961672517752047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2347300838292653270537930928795796887747236573361346531289428511516555109343836945942931639241858223707729101737789407309840736822940459617740025891790367152747374295575313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P03AtanShifted.lo) = N3.frac (2347300838292653270537930928795796887747236573361346531289428511516555109343836945942931639241858223707729101737789407309840736822940459617740025891790367152747374295575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G033082P03AtanPositive.lo = N3.frac (2347300838291016248008470729491431808837256605228308845292089191161156708648298262840568846776137913825442995071794767030516793735930245177751683974335552989829463105672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2bd1071283b1861
  have hBridge46 : q11EdgeS003G033082P03AtanPositive.hi = N3.frac (2347300838292653270537930928795796887747236573361346531289428511516555109343836945942931639241858223707729101737789407309840736822940459617740025891790367152747374295575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11b6c7ab10212c16
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2347300838291016248008470729491431808837256605228308845292089191161156708648298262840568846776137913825442995071794767030516793735930245177751683974335552989829463105672431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2347300838291016248008470729491431808837256605228308845292089191161156708648298262840568846776137913825442995071794767030516793735930245177751683974335552989829463105672431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G033082P03AtanShifted.hi) = q11EdgeS003G033082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2347300838292653270537930928795796887747236573361346531289428511516555109343836945942931639241858223707729101737789407309840736822940459617740025891790367152747374295575313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2347300838292653270537930928795796887747236573361346531289428511516555109343836945942931639241858223707729101737789407309840736822940459617740025891790367152747374295575313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G033082P03AtanShifted.lo) = q11EdgeS003G033082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G033082P03AtanValue_exact : atanI q11EdgeS003G033082P03AtanArgument = q11EdgeS003G033082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G033082P03AtanArgument q11EdgeS003G033082P03AtanMagnitude q11EdgeS003G033082P03AtanPositive q11EdgeS003G033082P03AtanValue
    q11EdgeS003G033082P03AtanMagnitude_exact q11EdgeS003G033082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P03AtanArgument = N3.frac (546156525834973981359) (149206548706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (149206548706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149206548706249999999 rfl
  have hInt7 : (0 : Int) * 149206548706250000000 ≤ (546156525834973981359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546156525834973981359 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G033082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G033082P03AtanPositive.lo = N3.frac (2347300838291016248008470729491431808837256605228308845292089191161156708648298262840568846776137913825442995071794767030516793735930245177751683974335552989829463105672431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2bd1071283b1861
  have hBridge10 : q11EdgeS003G033082P03AtanPositive.hi = N3.frac (2347300838292653270537930928795796887747236573361346531289428511516555109343836945942931639241858223707729101737789407309840736822940459617740025891790367152747374295575313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11b6c7ab10212c16
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1433884271113 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2347300838291016248008470729491431808837256605228308845292089191161156708648298262840568846776137913825442995071794767030516793735930245177751683974335552989829463105672431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1279214474725248603084017405151180848982805241115488760018470620236229168918633345879613033446901404873884987124900856442302576223512314341833492517008551962030907857043456 rfl
  have hInt13 : (2347300838291016248008470729491431808837256605228308845292089191161156708648298262840568846776137913825442995071794767030516793735930245177751683974335552989829463105672431 : Int) * 1099511627776 < ((1433884271113 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 520710817421744933717058399214043806920498481589709646259298662916729166763111836306872578233034541889563385513355288560263235801749008046926072000367448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G033082P03AtanPositive.lo) = N3.frac (1433884271113) 1099511627776 := root129_rdn_cert (1433884271113 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1433884271115 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2347300838292653270537930928795796887747236573361346531289428511516555109343836945942931639241858223707729101737789407309840736822940459617740025891790367152747374295575313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1279214488651023718030772375268718726588375372897208482714327714822098872291227739374134020782501546587767894097688691849120044248653080077069675197083942237953751030693887 rfl
  have hInt17 : (2347300838292653270537930928795796887747236573361346531289428511516555109343836945942931639241858223707729101737789407309840736822940459617740025891790367152747374295575313 : Int) * 1099511627776 ≤ (1433884271115 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 520710803495969818770303429096505929314928349807989923563441568330859463390517442812351590897434400175680478540567453153445767776608242311689889320292057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G033082P03AtanPositive.hi) = N3.frac (1433884271115) 1099511627776 := root129_rup_cert (1433884271115 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G033082P03AtanValue.lo = N3.frac (1433884271113) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G033082P03AtanValue.hi = N3.frac (1433884271115) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1433884271113 : Int) * 1099511627776 = (1433884271113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G033082P03AtanPositive.lo) = q11EdgeS003G033082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1433884271115 : Int) * 1099511627776 = (1433884271115 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G033082P03AtanPositive.hi) = q11EdgeS003G033082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G033082P03 : EV := ⟨⟨((-169399414619 : Rat) / 1099511627776), ((-169399414583 : Rat) / 1099511627776)⟩, ⟨((606642838391 : Rat) / 1099511627776), ((606642838411 : Rat) / 1099511627776)⟩, ⟨((1433884271113 : Rat) / 1099511627776), ((1433884271115 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G033082P03AtU_exact : edge q11EdgeS003G033082P03U q11EdgeS003G033082Y = q11EdgeS003G033082P03 := by
  refine q11Edge082_exact q11EdgeS003G033082P03U q11EdgeS003G033082Y q11EdgeS003G033082P03LogArgument q11EdgeS003G033082P03AtanArgument q11EdgeS003G033082P03LogValue q11EdgeS003G033082P03AtanValue q11EdgeS003G033082P03
    q11EdgeS003G033082P03LogArgument_exact q11EdgeS003G033082P03AtanArgument_exact q11EdgeS003G033082P03LogValue_exact q11EdgeS003G033082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G033082P03U = N3.frac (546156525834973981359) (326084847994099611250) := rfl
  have hBridge5 : q11EdgeS003G033082Y = N3.frac (119365238965000000) (260867878395279689) := rfl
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
  have hInt17 : 0 < (326084847994099611250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326084847994099611249 rfl
  have hInt18 : (0 : Int) * 326084847994099611250 ≤ (546156525834973981359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546156525834973981359 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G033082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260867878395279689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260867878395279688 rfl
  have hInt22 : (0 : Int) * 260867878395279689 ≤ (119365238965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119365238965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G033082P03LogValue.lo = N3.frac (606642838391) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G033082P03LogValue.hi = N3.frac (606642838411) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (606642838391 : Int) * (1099511627776 : Int) = (606642838391 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P03LogValue.lo) = N3.frac (606642838391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (606642838411 : Int) * (1099511627776 : Int) = (606642838411 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P03LogValue.hi) = N3.frac (606642838411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G033082P03AtanValue.lo = N3.frac (1433884271113) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G033082P03AtanValue.hi = N3.frac (1433884271115) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((606642838391 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-492868789385 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P03LogValue.lo) - (1 : Rat)) = N3.frac (-492868789385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (326084847994099611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (71706816402216398401795260416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (546156525834973981359 : Int) * (-492868789385 : Int) * (71706816402216398401795260416000 : Int) = (-53836701140600220497076777414843 : Int) * 326084847994099611250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P03LogValue.lo) - (1 : Rat))) = N3.frac (-53836701140600220497076777414843) (71706816402216398401795260416000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (119365238965000000 : Int) * (1433884271113 : Int) * (4481676025138524900112203776 : Int) = (2674311541711845179969453125 : Int) * 260867878395279689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G033082Y * q11EdgeS003G033082P03AtanValue.lo) = N3.frac (2674311541711845179969453125) (4481676025138524900112203776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (71706816402216398401795260416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (71706816402216398401795260416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-53836701140600220497076777414843 : Int) * 4481676025138524900112203776 + (2674311541711845179969453125 : Int) * 71706816402216398401795260416000) * (71706816402216398401795260416000 : Int) = (-11047716473210697617565527414843 : Int) * 71706816402216398401795260416000 * 4481676025138524900112203776 := rfl
  have hBridge57 : ((q11EdgeS003G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P03AtanValue.lo)) = N3.frac (-11047716473210697617565527414843) (71706816402216398401795260416000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((606642838411 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-492868789365 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P03LogValue.hi) - (1 : Rat)) = N3.frac (-492868789365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (326084847994099611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (71706816402216398401795260416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (546156525834973981359 : Int) * (-492868789365 : Int) * (71706816402216398401795260416000 : Int) = (-53836701138415594393736881489407 : Int) * 326084847994099611250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P03LogValue.hi) - (1 : Rat))) = N3.frac (-53836701138415594393736881489407) (71706816402216398401795260416000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260867878395279689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (119365238965000000 : Int) * (1433884271115 : Int) * (4481676025138524900112203776 : Int) = (2674311541715575343687109375 : Int) * 260867878395279689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G033082Y * q11EdgeS003G033082P03AtanValue.hi) = N3.frac (2674311541715575343687109375) (4481676025138524900112203776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (71706816402216398401795260416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4481676025138524900112203776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (71706816402216398401795260416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-53836701138415594393736881489407 : Int) * 4481676025138524900112203776 + (2674311541715575343687109375 : Int) * 71706816402216398401795260416000) * (71706816402216398401795260416000 : Int) = (-11047716470966388894743131489407 : Int) * 71706816402216398401795260416000 * 4481676025138524900112203776 := rfl
  have hBridge77 : ((q11EdgeS003G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P03AtanValue.hi)) = N3.frac (-11047716470966388894743131489407) (71706816402216398401795260416000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (71706816402216398401795260416000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-169399414619 : Int) * 71706816402216398401795260416000 ≤ (-11047716473210697617565527414843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59941508920606094921082268024832 rfl
  have hInt80 : (-11047716473210697617565527414843 : Int) * 1099511627776 < ((-169399414619 : Int)+1) * 71706816402216398401795260416000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11765307481610303480712992391167 rfl
  have hBridge81 : (rdn ((q11EdgeS003G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P03AtanValue.lo))) = N3.frac (-169399414619) 1099511627776 := root129_rdn_cert (-169399414619 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (71706816402216398401795260416000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-169399414583 : Int)-1) * 71706816402216398401795260416000 < (-11047716470966388894743131489407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17846471905360295782734435975167 rfl
  have hInt84 : (-11047716470966388894743131489407 : Int) * 1099511627776 ≤ (-169399414583 : Int) * 71706816402216398401795260416000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53860344496856102619060824440832 rfl
  have hBridge85 : (rup ((q11EdgeS003G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P03AtanValue.hi))) = N3.frac (-169399414583) 1099511627776 := root129_rup_cert (-169399414583 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G033082P03.g.lo = N3.frac (-169399414619) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-169399414619 : Int) * 1099511627776 = (-169399414619 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P03AtanValue.lo))) = q11EdgeS003G033082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G033082P03.g.hi = N3.frac (-169399414583) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-169399414583 : Int) * 1099511627776 = (-169399414583 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G033082Y * q11EdgeS003G033082P03AtanValue.hi))) = q11EdgeS003G033082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G033082P03.l.lo = N3.frac (606642838391) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (606642838391 : Int) * 1099511627776 = (606642838391 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P03LogValue.lo) = q11EdgeS003G033082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G033082P03.l.hi = N3.frac (606642838411) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (606642838411 : Int) * 1099511627776 = (606642838411 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G033082P03LogValue.hi) = q11EdgeS003G033082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G033082P03.a.lo = N3.frac (1433884271113) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1433884271113 : Int) * 1099511627776 = (1433884271113 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G033082P03AtanValue.lo = q11EdgeS003G033082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G033082P03.a.hi = N3.frac (1433884271115) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1433884271115 : Int) * 1099511627776 = (1433884271115 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G033082P03AtanValue.hi = q11EdgeS003G033082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G033082P03_exact : edge (q11EdgeS003G033082X - pinnedEdge 3) q11EdgeS003G033082Y = q11EdgeS003G033082P03 := by
  rw [q11EdgeS003G033082P03U_exact]
  exact q11EdgeS003G033082P03AtU_exact

end Li2Lean.P0.Q11Data
end
