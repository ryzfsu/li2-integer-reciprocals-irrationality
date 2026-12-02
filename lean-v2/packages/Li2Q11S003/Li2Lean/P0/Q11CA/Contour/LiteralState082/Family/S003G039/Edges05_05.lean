/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G039.Coordinates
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
def q11EdgeS003G039082P05U : Rat := ((3671843860457604538933 : Rat) / 2652805442394065022500)
def q11EdgeS003G039082P05LogArgument : Rat := ((15485754886726995394618560916812083512778489 : Rat) / 7037376715195571036534992131957925506250000)
def q11EdgeS003G039082P05AtanArgument : Rat := ((3671843860457604538933 : Rat) / 1415386007825000000000)
theorem q11EdgeS003G039082P05U_exact : q11EdgeS003G039082X - pinnedEdge 5 = q11EdgeS003G039082P05U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11986097245104822867241 : Int) * 32 - (28 : Int) * 5305610884788130045000) * (2652805442394065022500 : Int) = (3671843860457604538933 : Int) * 5305610884788130045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G039082X - pinnedEdge 5) = N3.frac (3671843860457604538933) (2652805442394065022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G039082P05U = N3.frac (3671843860457604538933) (2652805442394065022500) := rfl
  have hInt9 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3671843860457604538933 : Int) * 2652805442394065022500 = (3671843860457604538933 : Int) * 2652805442394065022500 := rfl
  have hBridge12 : (q11EdgeS003G039082X - pinnedEdge 5) = q11EdgeS003G039082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G039082P05LogArgument_exact : q11EdgeS003G039082P05U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082P05LogArgument := by
  have hBridge1 : q11EdgeS003G039082P05U = N3.frac (3671843860457604538933) (2652805442394065022500) := rfl
  have hInt2 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3671843860457604538933 : Int) * (3671843860457604538933 : Int) * (7037376715195571036534992131957925506250000 : Int) = (13482437335580204433387935916812083512778489 : Int) * 2652805442394065022500 * 2652805442394065022500 := rfl
  have hBridge6 : (q11EdgeS003G039082P05U * q11EdgeS003G039082P05U) = N3.frac (13482437335580204433387935916812083512778489) (7037376715195571036534992131957925506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P05U ^ 2) = (q11EdgeS003G039082P05U * q11EdgeS003G039082P05U) := pow_two q11EdgeS003G039082P05U
  have hBridge8 : (q11EdgeS003G039082P05U ^ 2) = N3.frac (13482437335580204433387935916812083512778489) (7037376715195571036534992131957925506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt10 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1125980274431291365845598741113268081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (566154403130000000 : Int) * (566154403130000000 : Int) * (1125980274431291365845598741113268081 : Int) = (320530808183486553796900000000000000 : Int) * 1061122176957626009 * 1061122176957626009 := rfl
  have hBridge14 : (q11EdgeS003G039082Y * q11EdgeS003G039082Y) = N3.frac (320530808183486553796900000000000000) (1125980274431291365845598741113268081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G039082Y ^ 2) = (q11EdgeS003G039082Y * q11EdgeS003G039082Y) := pow_two q11EdgeS003G039082Y
  have hBridge16 : (q11EdgeS003G039082Y ^ 2) = N3.frac (320530808183486553796900000000000000) (1125980274431291365845598741113268081) := hBridge15.trans hBridge14
  have hInt17 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1125980274431291365845598741113268081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13482437335580204433387935916812083512778489 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 7037376715195571036534992131957925506250000) * (7037376715195571036534992131957925506250000 : Int) = (15485754886726995394618560916812083512778489 : Int) * 7037376715195571036534992131957925506250000 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082P05U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (15485754886726995394618560916812083512778489) (7037376715195571036534992131957925506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082P05LogArgument = N3.frac (15485754886726995394618560916812083512778489) (7037376715195571036534992131957925506250000) := rfl
  have hInt23 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15485754886726995394618560916812083512778489 : Int) * 7037376715195571036534992131957925506250000 = (15485754886726995394618560916812083512778489 : Int) * 7037376715195571036534992131957925506250000 := rfl
  have hBridge26 : ((q11EdgeS003G039082P05U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082P05AtanArgument_exact : q11EdgeS003G039082P05U / q11EdgeS003G039082Y = q11EdgeS003G039082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G039082P05U = N3.frac (3671843860457604538933) (2652805442394065022500) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1415386007825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3671843860457604538933 : Int) * 1061122176957626009 * (1415386007825000000000 : Int) = (3671843860457604538933 : Int) * 2652805442394065022500 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082P05U / q11EdgeS003G039082Y) = N3.frac (3671843860457604538933) (1415386007825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082P05AtanArgument = N3.frac (3671843860457604538933) (1415386007825000000000) := rfl
  have hInt10 : (1415386007825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1415386007825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671843860457604538933 : Int) * 1415386007825000000000 = (3671843860457604538933 : Int) * 1415386007825000000000 := rfl
  have hBridge13 : (q11EdgeS003G039082P05U / q11EdgeS003G039082Y) = q11EdgeS003G039082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082P05LogK : Int := 1
def q11EdgeS003G039082P05LogDown : Rat := ((302434562123 : Rat) / 274877906944)
def q11EdgeS003G039082P05LogUp : Rat := ((1209738248493 : Rat) / 1099511627776)
def q11EdgeS003G039082P05LogY : Rat := ((27556655179 : Rat) / 577312469067)
theorem q11EdgeS003G039082P05LogK_exact : logRed q11EdgeS003G039082P05LogArgument = q11EdgeS003G039082P05LogK := by
  have hBridge1 : q11EdgeS003G039082P05LogArgument = N3.frac (15485754886726995394618560916812083512778489) (7037376715195571036534992131957925506250000) := rfl
  have hInt2 : (7037376715195571036534992131957925506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2243629447393687666094609019248193543667591 : Int) * 15485754886726995394618560916812083512778489 + (4937108966180423026887259244606482386096693 : Int) * 7037376715195571036534992131957925506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082P05LogArgument.num = (15485754886726995394618560916812083512778489 : Int) ∧ q11EdgeS003G039082P05LogArgument.den = (7037376715195571036534992131957925506250000 : Nat) := N3.canonical hInt2 (-2243629447393687666094609019248193543667591) (4937108966180423026887259244606482386096693) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 15485754886726995394618560916812083512778489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (15485754886726995394618560916812083512778489 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 15485754886726995394618560916812083512778489 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 7037376715195571036534992131957925506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7037376715195571036534992131957925506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7037376715195571036534992131957925506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14074753430391142073069984263915851012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15485754886726995394618560916812083512778489 : Int) * 1 * (14074753430391142073069984263915851012500000 : Int) = (15485754886726995394618560916812083512778489 : Int) * 7037376715195571036534992131957925506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G039082P05LogArgument / pow2z (1 : Int)) = N3.frac (15485754886726995394618560916812083512778489) (14074753430391142073069984263915851012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (14074753430391142073069984263915851012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14074753430391142073069984263915851012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (15485754886726995394618560916812083512778489 : Int) * 3 ≤ (4 : Int) * 14074753430391142073069984263915851012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9841749061383582108424254305227153511664533 rfl
  have hBridge42 : (q11EdgeS003G039082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (14074753430391142073069984263915851012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14074753430391142073069984263915851012499999 rfl
  have hInt45 : (2 : Int) * 14074753430391142073069984263915851012500000 ≤ (15485754886726995394618560916812083512778489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18307757799398702037715714222604548513335467 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G039082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G039082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 15485754886726995394618560916812083512778489 : Int) - (Nat.log2 7037376715195571036534992131957925506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G039082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G039082P05LogDown_exact : rdn (q11EdgeS003G039082P05LogArgument / pow2z q11EdgeS003G039082P05LogK) = q11EdgeS003G039082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G039082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P05LogArgument = N3.frac (15485754886726995394618560916812083512778489) (7037376715195571036534992131957925506250000) := rfl
  have hInt10 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14074753430391142073069984263915851012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15485754886726995394618560916812083512778489 : Int) * 1 * (14074753430391142073069984263915851012500000 : Int) = (15485754886726995394618560916812083512778489 : Int) * 7037376715195571036534992131957925506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P05LogArgument / pow2z q11EdgeS003G039082P05LogK) = N3.frac (15485754886726995394618560916812083512778489) (14074753430391142073069984263915851012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14074753430391142073069984263915851012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1209738248492 : Int) * 14074753430391142073069984263915851012500000 ≤ (15485754886726995394618560916812083512778489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7196349311496739499105386703753738757710464 rfl
  have hInt18 : (15485754886726995394618560916812083512778489 : Int) * 1099511627776 < ((1209738248492 : Int)+1) * 14074753430391142073069984263915851012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6878404118894402573964597560162112254789535 rfl
  have hBridge19 : (rdn (q11EdgeS003G039082P05LogArgument / pow2z q11EdgeS003G039082P05LogK)) = N3.frac (1209738248492) 1099511627776 := root129_rdn_cert (1209738248492 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P05LogDown = N3.frac (302434562123) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1209738248492 : Int) * 274877906944 = (302434562123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G039082P05LogArgument / pow2z q11EdgeS003G039082P05LogK)) = q11EdgeS003G039082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P05LogUp_exact : rup (q11EdgeS003G039082P05LogArgument / pow2z q11EdgeS003G039082P05LogK) = q11EdgeS003G039082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G039082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P05LogArgument = N3.frac (15485754886726995394618560916812083512778489) (7037376715195571036534992131957925506250000) := rfl
  have hInt10 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14074753430391142073069984263915851012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15485754886726995394618560916812083512778489 : Int) * 1 * (14074753430391142073069984263915851012500000 : Int) = (15485754886726995394618560916812083512778489 : Int) * 7037376715195571036534992131957925506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P05LogArgument / pow2z q11EdgeS003G039082P05LogK) = N3.frac (15485754886726995394618560916812083512778489) (14074753430391142073069984263915851012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14074753430391142073069984263915851012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1209738248493 : Int)-1) * 14074753430391142073069984263915851012500000 < (15485754886726995394618560916812083512778489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7196349311496739499105386703753738757710463 rfl
  have hInt18 : (15485754886726995394618560916812083512778489 : Int) * 1099511627776 ≤ (1209738248493 : Int) * 14074753430391142073069984263915851012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6878404118894402573964597560162112254789536 rfl
  have hBridge19 : (rup (q11EdgeS003G039082P05LogArgument / pow2z q11EdgeS003G039082P05LogK)) = N3.frac (1209738248493) 1099511627776 := root129_rup_cert (1209738248493 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P05LogUp = N3.frac (1209738248493) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1209738248493 : Int) * 1099511627776 = (1209738248493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G039082P05LogArgument / pow2z q11EdgeS003G039082P05LogK)) = q11EdgeS003G039082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P05LogY_exact : logCoordinate q11EdgeS003G039082P05LogDown = q11EdgeS003G039082P05LogY := by
  have hBridge1 : q11EdgeS003G039082P05LogDown = N3.frac (302434562123) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((302434562123 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (27556655179 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082P05LogDown - (1 : Rat)) = N3.frac (27556655179) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((302434562123 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (577312469067 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082P05LogDown + (1 : Rat)) = N3.frac (577312469067) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27556655179 : Int) * 274877906944 * (577312469067 : Int) = (27556655179 : Int) * 274877906944 * (577312469067 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082P05LogDown - (1 : Rat)) / (q11EdgeS003G039082P05LogDown + (1 : Rat))) = N3.frac (27556655179) (577312469067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082P05LogDown = ((q11EdgeS003G039082P05LogDown - (1 : Rat)) / (q11EdgeS003G039082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082P05LogDown = N3.frac (27556655179) (577312469067) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082P05LogY = N3.frac (27556655179) (577312469067) := rfl
  have hInt23 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27556655179 : Int) * 577312469067 = (27556655179 : Int) * 577312469067 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082P05LogDown = q11EdgeS003G039082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082P05LogH0 : Rat := ((528176422842143364432945360476551269225854928173393571330435697635642131557326844605468516867569852084774011252634244196 : Rat) / 527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955)
def q11EdgeS003G039082P05LogH1 : Rat := ((528566923278778639403728151544698382936619338320161247000803522985291587870146087763377554758201 : Rat) / 1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595)
def q11EdgeS003G039082P05LogH2 : Rat := ((951793117492745331101000477227044851338641460941038926044351140242014496 : Rat) / 4751219568513668710180604213140419457204223841875766832659980881988288355)
def q11EdgeS003G039082P05LogH3 : Rat := ((408023843714356099022549202984144810020490110765 : Rat) / 2851105062465157118411559358551218310028604837439)
def q11EdgeS003G039082P05LogH4 : Rat := ((136037810353499367335324 : Rat) / 1222062185447531383451793)
def q11EdgeS003G039082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P05LogP1 : Rat := ((759369244654307522041 : Rat) / 333289686940235831850489)
def q11EdgeS003G039082P05LogP2 : Rat := ((576641649726853553139693347407433700805681 : Rat) / 111082015420720407210839975008489025066049539121)
def q11EdgeS003G039082P05LogP3 : Rat := ((437883933989294558084814596463141359021702668272323320365514921 : Rat) / 37022490144262353585822889972522749017175770196434546747999851028480169)
def q11EdgeS003G039082P05LogP4 : Rat := ((332515592199707264456279886118501908988148320210928358727472571560827182348521873761 : Rat) / 12339214149929166346206929576640215258780739013987422257771664394638341332035835668096509452641)
def q11EdgeS003G039082P05LogP5 : Rat := ((252502114084471455603659456786188056508233652631606021339230781544028951803406081182051408743646127066201 : Rat) / 4112532821118420054409049063444743163641417559385565801077885619137378715050903296687415005480738355652998007538191449)
def q11EdgeS003G039082P05LogP6 : Rat := ((191742339645940873958054848806405057093873497382353319097452040583265478778170291886266255788696086773917329726116597473636241 : Rat) / 1370664776482003106826810833678633941102732214930514972242691848592129496227911675411441741774822454420178513808307273665073337720758026268561)
theorem q11EdgeS003G039082P05LogH6_exact : hsum (q11EdgeS003G039082P05LogY ^ 2) 6 0 = q11EdgeS003G039082P05LogH6 := by
  have hBridge1 : q11EdgeS003G039082P05LogY = N3.frac (27556655179) (577312469067) := rfl
  have hInt2 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27556655179 : Int) * (27556655179 : Int) * (333289686940235831850489 : Int) = (759369244654307522041 : Int) * 577312469067 * 577312469067 := rfl
  have hBridge6 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) = N3.frac (759369244654307522041) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P05LogY ^ 2) = (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) := pow_two q11EdgeS003G039082P05LogY
  have hBridge8 : (q11EdgeS003G039082P05LogY ^ 2) = N3.frac (759369244654307522041) (333289686940235831850489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082P05LogH5_exact : hsum (q11EdgeS003G039082P05LogY ^ 2) 5 1 = q11EdgeS003G039082P05LogH5 := by
  have hBridge1 : q11EdgeS003G039082P05LogY = N3.frac (27556655179) (577312469067) := rfl
  have hInt2 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27556655179 : Int) * (27556655179 : Int) * (333289686940235831850489 : Int) = (759369244654307522041 : Int) * 577312469067 * 577312469067 := rfl
  have hBridge6 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) = N3.frac (759369244654307522041) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P05LogY ^ 2) = (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) := pow_two q11EdgeS003G039082P05LogY
  have hBridge8 : (q11EdgeS003G039082P05LogY ^ 2) = N3.frac (759369244654307522041) (333289686940235831850489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (759369244654307522041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 333289686940235831850489 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH6)) = q11EdgeS003G039082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P05LogY ^ 2) 5 0 q11EdgeS003G039082P05LogH6 q11EdgeS003G039082P05LogH5 q11EdgeS003G039082P05LogH6_exact hBridge32
theorem q11EdgeS003G039082P05LogH4_exact : hsum (q11EdgeS003G039082P05LogY ^ 2) 4 2 = q11EdgeS003G039082P05LogH4 := by
  have hBridge1 : q11EdgeS003G039082P05LogY = N3.frac (27556655179) (577312469067) := rfl
  have hInt2 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27556655179 : Int) * (27556655179 : Int) * (333289686940235831850489 : Int) = (759369244654307522041 : Int) * 577312469067 * 577312469067 := rfl
  have hBridge6 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) = N3.frac (759369244654307522041) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P05LogY ^ 2) = (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) := pow_two q11EdgeS003G039082P05LogY
  have hBridge8 : (q11EdgeS003G039082P05LogY ^ 2) = N3.frac (759369244654307522041) (333289686940235831850489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P05LogH4 = N3.frac (136037810353499367335324) (1222062185447531383451793) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3666186556342594150355379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (759369244654307522041 : Int) * (1 : Int) * (3666186556342594150355379 : Int) = (759369244654307522041 : Int) * 333289686940235831850489 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH5) = N3.frac (759369244654307522041) (3666186556342594150355379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3666186556342594150355379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1222062185447531383451793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3666186556342594150355379 + (759369244654307522041 : Int) * 9) * (1222062185447531383451793 : Int) = (136037810353499367335324 : Int) * 9 * 3666186556342594150355379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH5)) = N3.frac (136037810353499367335324) (1222062185447531383451793) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1222062185447531383451793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1222062185447531383451793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136037810353499367335324 : Int) * 1222062185447531383451793 = (136037810353499367335324 : Int) * 1222062185447531383451793 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH5)) = q11EdgeS003G039082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P05LogY ^ 2) 4 1 q11EdgeS003G039082P05LogH5 q11EdgeS003G039082P05LogH4 q11EdgeS003G039082P05LogH5_exact hBridge32
theorem q11EdgeS003G039082P05LogH3_exact : hsum (q11EdgeS003G039082P05LogY ^ 2) 3 3 = q11EdgeS003G039082P05LogH3 := by
  have hBridge1 : q11EdgeS003G039082P05LogY = N3.frac (27556655179) (577312469067) := rfl
  have hInt2 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27556655179 : Int) * (27556655179 : Int) * (333289686940235831850489 : Int) = (759369244654307522041 : Int) * 577312469067 * 577312469067 := rfl
  have hBridge6 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) = N3.frac (759369244654307522041) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P05LogY ^ 2) = (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) := pow_two q11EdgeS003G039082P05LogY
  have hBridge8 : (q11EdgeS003G039082P05LogY ^ 2) = N3.frac (759369244654307522041) (333289686940235831850489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P05LogH3 = N3.frac (408023843714356099022549202984144810020490110765) (2851105062465157118411559358551218310028604837439) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P05LogH4 = N3.frac (136037810353499367335324) (1222062185447531383451793) := rfl
  have hInt19 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1222062185447531383451793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (407300723209308159773079908364459758575514976777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (759369244654307522041 : Int) * (136037810353499367335324 : Int) * (407300723209308159773079908364459758575514976777 : Int) = (103302929292562749924184945669293063567876284 : Int) * 333289686940235831850489 * 1222062185447531383451793 := rfl
  have hBridge23 : ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH4) = N3.frac (103302929292562749924184945669293063567876284) (407300723209308159773079908364459758575514976777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (407300723209308159773079908364459758575514976777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2851105062465157118411559358551218310028604837439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 407300723209308159773079908364459758575514976777 + (103302929292562749924184945669293063567876284 : Int) * 7) * (2851105062465157118411559358551218310028604837439 : Int) = (408023843714356099022549202984144810020490110765 : Int) * 7 * 407300723209308159773079908364459758575514976777 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH4)) = N3.frac (408023843714356099022549202984144810020490110765) (2851105062465157118411559358551218310028604837439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2851105062465157118411559358551218310028604837439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2851105062465157118411559358551218310028604837439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (408023843714356099022549202984144810020490110765 : Int) * 2851105062465157118411559358551218310028604837439 = (408023843714356099022549202984144810020490110765 : Int) * 2851105062465157118411559358551218310028604837439 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH4)) = q11EdgeS003G039082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P05LogY ^ 2) 3 2 q11EdgeS003G039082P05LogH4 q11EdgeS003G039082P05LogH3 q11EdgeS003G039082P05LogH4_exact hBridge32
theorem q11EdgeS003G039082P05LogH2_exact : hsum (q11EdgeS003G039082P05LogY ^ 2) 2 4 = q11EdgeS003G039082P05LogH2 := by
  have hBridge1 : q11EdgeS003G039082P05LogY = N3.frac (27556655179) (577312469067) := rfl
  have hInt2 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27556655179 : Int) * (27556655179 : Int) * (333289686940235831850489 : Int) = (759369244654307522041 : Int) * 577312469067 * 577312469067 := rfl
  have hBridge6 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) = N3.frac (759369244654307522041) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P05LogY ^ 2) = (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) := pow_two q11EdgeS003G039082P05LogY
  have hBridge8 : (q11EdgeS003G039082P05LogY ^ 2) = N3.frac (759369244654307522041) (333289686940235831850489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P05LogH2 = N3.frac (951793117492745331101000477227044851338641460941038926044351140242014496) (4751219568513668710180604213140419457204223841875766832659980881988288355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P05LogH3 = N3.frac (408023843714356099022549202984144810020490110765) (2851105062465157118411559358551218310028604837439) := rfl
  have hInt19 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2851105062465157118411559358551218310028604837439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (950243913702733742036120842628083891440844768375153366531996176397657671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (759369244654307522041 : Int) * (408023843714356099022549202984144810020490110765 : Int) * (950243913702733742036120842628083891440844768375153366531996176397657671 : Int) = (309840758002317812975926919792191979559338513177111902470992768871365 : Int) * 333289686940235831850489 * 2851105062465157118411559358551218310028604837439 := rfl
  have hBridge23 : ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH3) = N3.frac (309840758002317812975926919792191979559338513177111902470992768871365) (950243913702733742036120842628083891440844768375153366531996176397657671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (950243913702733742036120842628083891440844768375153366531996176397657671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4751219568513668710180604213140419457204223841875766832659980881988288355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 950243913702733742036120842628083891440844768375153366531996176397657671 + (309840758002317812975926919792191979559338513177111902470992768871365 : Int) * 5) * (4751219568513668710180604213140419457204223841875766832659980881988288355 : Int) = (951793117492745331101000477227044851338641460941038926044351140242014496 : Int) * 5 * 950243913702733742036120842628083891440844768375153366531996176397657671 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH3)) = N3.frac (951793117492745331101000477227044851338641460941038926044351140242014496) (4751219568513668710180604213140419457204223841875766832659980881988288355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4751219568513668710180604213140419457204223841875766832659980881988288355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4751219568513668710180604213140419457204223841875766832659980881988288355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (951793117492745331101000477227044851338641460941038926044351140242014496 : Int) * 4751219568513668710180604213140419457204223841875766832659980881988288355 = (951793117492745331101000477227044851338641460941038926044351140242014496 : Int) * 4751219568513668710180604213140419457204223841875766832659980881988288355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH3)) = q11EdgeS003G039082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P05LogY ^ 2) 2 3 q11EdgeS003G039082P05LogH3 q11EdgeS003G039082P05LogH2 q11EdgeS003G039082P05LogH3_exact hBridge32
theorem q11EdgeS003G039082P05LogH1_exact : hsum (q11EdgeS003G039082P05LogY ^ 2) 1 5 = q11EdgeS003G039082P05LogH1 := by
  have hBridge1 : q11EdgeS003G039082P05LogY = N3.frac (27556655179) (577312469067) := rfl
  have hInt2 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27556655179 : Int) * (27556655179 : Int) * (333289686940235831850489 : Int) = (759369244654307522041 : Int) * 577312469067 * 577312469067 := rfl
  have hBridge6 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) = N3.frac (759369244654307522041) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P05LogY ^ 2) = (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) := pow_two q11EdgeS003G039082P05LogY
  have hBridge8 : (q11EdgeS003G039082P05LogY ^ 2) = N3.frac (759369244654307522041) (333289686940235831850489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P05LogH1 = N3.frac (528566923278778639403728151544698382936619338320161247000803522985291587870146087763377554758201) (1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P05LogH2 = N3.frac (951793117492745331101000477227044851338641460941038926044351140242014496) (4751219568513668710180604213140419457204223841875766832659980881988288355) := rfl
  have hInt19 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4751219568513668710180604213140419457204223841875766832659980881988288355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (759369244654307522041 : Int) * (951793117492745331101000477227044851338641460941038926044351140242014496 : Int) * (1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595 : Int) = (722762420697634593765052988422507977665502721810405973904546103540319777502006405915761506336 : Int) * 333289686940235831850489 * 4751219568513668710180604213140419457204223841875766832659980881988288355 := rfl
  have hBridge23 : ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH2) = N3.frac (722762420697634593765052988422507977665502721810405973904546103540319777502006405915761506336) (1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595 + (722762420697634593765052988422507977665502721810405973904546103540319777502006405915761506336 : Int) * 3) * (1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595 : Int) = (528566923278778639403728151544698382936619338320161247000803522985291587870146087763377554758201 : Int) * 3 * 1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH2)) = N3.frac (528566923278778639403728151544698382936619338320161247000803522985291587870146087763377554758201) (1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (528566923278778639403728151544698382936619338320161247000803522985291587870146087763377554758201 : Int) * 1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595 = (528566923278778639403728151544698382936619338320161247000803522985291587870146087763377554758201 : Int) * 1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH2)) = q11EdgeS003G039082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P05LogY ^ 2) 1 4 q11EdgeS003G039082P05LogH2 q11EdgeS003G039082P05LogH1 q11EdgeS003G039082P05LogH2_exact hBridge32
theorem q11EdgeS003G039082P05LogH0_exact : hsum (q11EdgeS003G039082P05LogY ^ 2) 0 6 = q11EdgeS003G039082P05LogH0 := by
  have hBridge1 : q11EdgeS003G039082P05LogY = N3.frac (27556655179) (577312469067) := rfl
  have hInt2 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27556655179 : Int) * (27556655179 : Int) * (333289686940235831850489 : Int) = (759369244654307522041 : Int) * 577312469067 * 577312469067 := rfl
  have hBridge6 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) = N3.frac (759369244654307522041) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P05LogY ^ 2) = (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) := pow_two q11EdgeS003G039082P05LogY
  have hBridge8 : (q11EdgeS003G039082P05LogY ^ 2) = N3.frac (759369244654307522041) (333289686940235831850489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P05LogH0 = N3.frac (528176422842143364432945360476551269225854928173393571330435697635642131557326844605468516867569852084774011252634244196) (527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P05LogH1 = N3.frac (528566923278778639403728151544698382936619338320161247000803522985291587870146087763377554758201) (1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595) := rfl
  have hInt19 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (759369244654307522041 : Int) * (528566923278778639403728151544698382936619338320161247000803522985291587870146087763377554758201 : Int) * (527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955 : Int) = (401377465279457450450730667809229891873008052245960192107043179678529792460921530583591164208429775972600285233008241 : Int) * 333289686940235831850489 * 1583532482574243014429889295668827624876861506795052523080696930645253804277932244072385379755595 := rfl
  have hBridge23 : ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH1) = N3.frac (401377465279457450450730667809229891873008052245960192107043179678529792460921530583591164208429775972600285233008241) (527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955 + (401377465279457450450730667809229891873008052245960192107043179678529792460921530583591164208429775972600285233008241 : Int) * 1) * (527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955 : Int) = (528176422842143364432945360476551269225854928173393571330435697635642131557326844605468516867569852084774011252634244196 : Int) * 1 * 527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH1)) = N3.frac (528176422842143364432945360476551269225854928173393571330435697635642131557326844605468516867569852084774011252634244196) (527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (528176422842143364432945360476551269225854928173393571330435697635642131557326844605468516867569852084774011252634244196 : Int) * 527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955 = (528176422842143364432945360476551269225854928173393571330435697635642131557326844605468516867569852084774011252634244196 : Int) * 527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P05LogY ^ 2) * q11EdgeS003G039082P05LogH1)) = q11EdgeS003G039082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P05LogY ^ 2) 0 5 q11EdgeS003G039082P05LogH1 q11EdgeS003G039082P05LogH0 q11EdgeS003G039082P05LogH1_exact hBridge32
theorem q11EdgeS003G039082P05LogP0_exact : (q11EdgeS003G039082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P05LogP0 := by
  have hBridge1 : q11EdgeS003G039082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082P05LogP1_exact : (q11EdgeS003G039082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P05LogP1 := by
  have hBridge1 : q11EdgeS003G039082P05LogP1 = N3.frac (759369244654307522041) (333289686940235831850489) := rfl
  have hBridge2 : q11EdgeS003G039082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P05LogY = N3.frac (27556655179) (577312469067) := rfl
  have hInt4 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27556655179 : Int) * (27556655179 : Int) * (333289686940235831850489 : Int) = (759369244654307522041 : Int) * 577312469067 * 577312469067 := rfl
  have hBridge8 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) = N3.frac (759369244654307522041) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P05LogY ^ 2) = (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) := pow_two q11EdgeS003G039082P05LogY
  have hBridge10 : (q11EdgeS003G039082P05LogY ^ 2) = N3.frac (759369244654307522041) (333289686940235831850489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (759369244654307522041 : Int) * (333289686940235831850489 : Int) = (759369244654307522041 : Int) * 1 * 333289686940235831850489 := rfl
  have hBridge15 : (q11EdgeS003G039082P05LogP0 * (q11EdgeS003G039082P05LogY ^ 2)) = N3.frac (759369244654307522041) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (759369244654307522041 : Int) * 333289686940235831850489 = (759369244654307522041 : Int) * 333289686940235831850489 := rfl
  have hBridge19 : (q11EdgeS003G039082P05LogP0 * (q11EdgeS003G039082P05LogY ^ 2)) = q11EdgeS003G039082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P05LogY ^ 2) 0 q11EdgeS003G039082P05LogP0 q11EdgeS003G039082P05LogP1 q11EdgeS003G039082P05LogP0_exact hBridge19
theorem q11EdgeS003G039082P05LogP2_exact : (q11EdgeS003G039082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P05LogP2 := by
  have hBridge1 : q11EdgeS003G039082P05LogP2 = N3.frac (576641649726853553139693347407433700805681) (111082015420720407210839975008489025066049539121) := rfl
  have hBridge2 : q11EdgeS003G039082P05LogP1 = N3.frac (759369244654307522041) (333289686940235831850489) := rfl
  have hBridge3 : q11EdgeS003G039082P05LogY = N3.frac (27556655179) (577312469067) := rfl
  have hInt4 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27556655179 : Int) * (27556655179 : Int) * (333289686940235831850489 : Int) = (759369244654307522041 : Int) * 577312469067 * 577312469067 := rfl
  have hBridge8 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) = N3.frac (759369244654307522041) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P05LogY ^ 2) = (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) := pow_two q11EdgeS003G039082P05LogY
  have hBridge10 : (q11EdgeS003G039082P05LogY ^ 2) = N3.frac (759369244654307522041) (333289686940235831850489) := hBridge9.trans hBridge8
  have hInt11 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (111082015420720407210839975008489025066049539121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (759369244654307522041 : Int) * (759369244654307522041 : Int) * (111082015420720407210839975008489025066049539121 : Int) = (576641649726853553139693347407433700805681 : Int) * 333289686940235831850489 * 333289686940235831850489 := rfl
  have hBridge15 : (q11EdgeS003G039082P05LogP1 * (q11EdgeS003G039082P05LogY ^ 2)) = N3.frac (576641649726853553139693347407433700805681) (111082015420720407210839975008489025066049539121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (111082015420720407210839975008489025066049539121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (111082015420720407210839975008489025066049539121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (576641649726853553139693347407433700805681 : Int) * 111082015420720407210839975008489025066049539121 = (576641649726853553139693347407433700805681 : Int) * 111082015420720407210839975008489025066049539121 := rfl
  have hBridge19 : (q11EdgeS003G039082P05LogP1 * (q11EdgeS003G039082P05LogY ^ 2)) = q11EdgeS003G039082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P05LogY ^ 2) 1 q11EdgeS003G039082P05LogP1 q11EdgeS003G039082P05LogP2 q11EdgeS003G039082P05LogP1_exact hBridge19
theorem q11EdgeS003G039082P05LogP3_exact : (q11EdgeS003G039082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P05LogP3 := by
  have hBridge1 : q11EdgeS003G039082P05LogP3 = N3.frac (437883933989294558084814596463141359021702668272323320365514921) (37022490144262353585822889972522749017175770196434546747999851028480169) := rfl
  have hBridge2 : q11EdgeS003G039082P05LogP2 = N3.frac (576641649726853553139693347407433700805681) (111082015420720407210839975008489025066049539121) := rfl
  have hBridge3 : q11EdgeS003G039082P05LogY = N3.frac (27556655179) (577312469067) := rfl
  have hInt4 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27556655179 : Int) * (27556655179 : Int) * (333289686940235831850489 : Int) = (759369244654307522041 : Int) * 577312469067 * 577312469067 := rfl
  have hBridge8 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) = N3.frac (759369244654307522041) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P05LogY ^ 2) = (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) := pow_two q11EdgeS003G039082P05LogY
  have hBridge10 : (q11EdgeS003G039082P05LogY ^ 2) = N3.frac (759369244654307522041) (333289686940235831850489) := hBridge9.trans hBridge8
  have hInt11 : (111082015420720407210839975008489025066049539121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37022490144262353585822889972522749017175770196434546747999851028480169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (576641649726853553139693347407433700805681 : Int) * (759369244654307522041 : Int) * (37022490144262353585822889972522749017175770196434546747999851028480169 : Int) = (437883933989294558084814596463141359021702668272323320365514921 : Int) * 111082015420720407210839975008489025066049539121 * 333289686940235831850489 := rfl
  have hBridge15 : (q11EdgeS003G039082P05LogP2 * (q11EdgeS003G039082P05LogY ^ 2)) = N3.frac (437883933989294558084814596463141359021702668272323320365514921) (37022490144262353585822889972522749017175770196434546747999851028480169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37022490144262353585822889972522749017175770196434546747999851028480169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37022490144262353585822889972522749017175770196434546747999851028480169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (437883933989294558084814596463141359021702668272323320365514921 : Int) * 37022490144262353585822889972522749017175770196434546747999851028480169 = (437883933989294558084814596463141359021702668272323320365514921 : Int) * 37022490144262353585822889972522749017175770196434546747999851028480169 := rfl
  have hBridge19 : (q11EdgeS003G039082P05LogP2 * (q11EdgeS003G039082P05LogY ^ 2)) = q11EdgeS003G039082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P05LogY ^ 2) 2 q11EdgeS003G039082P05LogP2 q11EdgeS003G039082P05LogP3 q11EdgeS003G039082P05LogP2_exact hBridge19
theorem q11EdgeS003G039082P05LogP4_exact : (q11EdgeS003G039082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P05LogP4 := by
  have hBridge1 : q11EdgeS003G039082P05LogP4 = N3.frac (332515592199707264456279886118501908988148320210928358727472571560827182348521873761) (12339214149929166346206929576640215258780739013987422257771664394638341332035835668096509452641) := rfl
  have hBridge2 : q11EdgeS003G039082P05LogP3 = N3.frac (437883933989294558084814596463141359021702668272323320365514921) (37022490144262353585822889972522749017175770196434546747999851028480169) := rfl
  have hBridge3 : q11EdgeS003G039082P05LogY = N3.frac (27556655179) (577312469067) := rfl
  have hInt4 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27556655179 : Int) * (27556655179 : Int) * (333289686940235831850489 : Int) = (759369244654307522041 : Int) * 577312469067 * 577312469067 := rfl
  have hBridge8 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) = N3.frac (759369244654307522041) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P05LogY ^ 2) = (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) := pow_two q11EdgeS003G039082P05LogY
  have hBridge10 : (q11EdgeS003G039082P05LogY ^ 2) = N3.frac (759369244654307522041) (333289686940235831850489) := hBridge9.trans hBridge8
  have hInt11 : (37022490144262353585822889972522749017175770196434546747999851028480169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12339214149929166346206929576640215258780739013987422257771664394638341332035835668096509452641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (437883933989294558084814596463141359021702668272323320365514921 : Int) * (759369244654307522041 : Int) * (12339214149929166346206929576640215258780739013987422257771664394638341332035835668096509452641 : Int) = (332515592199707264456279886118501908988148320210928358727472571560827182348521873761 : Int) * 37022490144262353585822889972522749017175770196434546747999851028480169 * 333289686940235831850489 := rfl
  have hBridge15 : (q11EdgeS003G039082P05LogP3 * (q11EdgeS003G039082P05LogY ^ 2)) = N3.frac (332515592199707264456279886118501908988148320210928358727472571560827182348521873761) (12339214149929166346206929576640215258780739013987422257771664394638341332035835668096509452641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12339214149929166346206929576640215258780739013987422257771664394638341332035835668096509452641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12339214149929166346206929576640215258780739013987422257771664394638341332035835668096509452641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (332515592199707264456279886118501908988148320210928358727472571560827182348521873761 : Int) * 12339214149929166346206929576640215258780739013987422257771664394638341332035835668096509452641 = (332515592199707264456279886118501908988148320210928358727472571560827182348521873761 : Int) * 12339214149929166346206929576640215258780739013987422257771664394638341332035835668096509452641 := rfl
  have hBridge19 : (q11EdgeS003G039082P05LogP3 * (q11EdgeS003G039082P05LogY ^ 2)) = q11EdgeS003G039082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P05LogY ^ 2) 3 q11EdgeS003G039082P05LogP3 q11EdgeS003G039082P05LogP4 q11EdgeS003G039082P05LogP3_exact hBridge19
theorem q11EdgeS003G039082P05LogP5_exact : (q11EdgeS003G039082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P05LogP5 := by
  have hBridge1 : q11EdgeS003G039082P05LogP5 = N3.frac (252502114084471455603659456786188056508233652631606021339230781544028951803406081182051408743646127066201) (4112532821118420054409049063444743163641417559385565801077885619137378715050903296687415005480738355652998007538191449) := rfl
  have hBridge2 : q11EdgeS003G039082P05LogP4 = N3.frac (332515592199707264456279886118501908988148320210928358727472571560827182348521873761) (12339214149929166346206929576640215258780739013987422257771664394638341332035835668096509452641) := rfl
  have hBridge3 : q11EdgeS003G039082P05LogY = N3.frac (27556655179) (577312469067) := rfl
  have hInt4 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27556655179 : Int) * (27556655179 : Int) * (333289686940235831850489 : Int) = (759369244654307522041 : Int) * 577312469067 * 577312469067 := rfl
  have hBridge8 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) = N3.frac (759369244654307522041) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P05LogY ^ 2) = (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) := pow_two q11EdgeS003G039082P05LogY
  have hBridge10 : (q11EdgeS003G039082P05LogY ^ 2) = N3.frac (759369244654307522041) (333289686940235831850489) := hBridge9.trans hBridge8
  have hInt11 : (12339214149929166346206929576640215258780739013987422257771664394638341332035835668096509452641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4112532821118420054409049063444743163641417559385565801077885619137378715050903296687415005480738355652998007538191449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (332515592199707264456279886118501908988148320210928358727472571560827182348521873761 : Int) * (759369244654307522041 : Int) * (4112532821118420054409049063444743163641417559385565801077885619137378715050903296687415005480738355652998007538191449 : Int) = (252502114084471455603659456786188056508233652631606021339230781544028951803406081182051408743646127066201 : Int) * 12339214149929166346206929576640215258780739013987422257771664394638341332035835668096509452641 * 333289686940235831850489 := rfl
  have hBridge15 : (q11EdgeS003G039082P05LogP4 * (q11EdgeS003G039082P05LogY ^ 2)) = N3.frac (252502114084471455603659456786188056508233652631606021339230781544028951803406081182051408743646127066201) (4112532821118420054409049063444743163641417559385565801077885619137378715050903296687415005480738355652998007538191449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4112532821118420054409049063444743163641417559385565801077885619137378715050903296687415005480738355652998007538191449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4112532821118420054409049063444743163641417559385565801077885619137378715050903296687415005480738355652998007538191449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (252502114084471455603659456786188056508233652631606021339230781544028951803406081182051408743646127066201 : Int) * 4112532821118420054409049063444743163641417559385565801077885619137378715050903296687415005480738355652998007538191449 = (252502114084471455603659456786188056508233652631606021339230781544028951803406081182051408743646127066201 : Int) * 4112532821118420054409049063444743163641417559385565801077885619137378715050903296687415005480738355652998007538191449 := rfl
  have hBridge19 : (q11EdgeS003G039082P05LogP4 * (q11EdgeS003G039082P05LogY ^ 2)) = q11EdgeS003G039082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P05LogY ^ 2) 4 q11EdgeS003G039082P05LogP4 q11EdgeS003G039082P05LogP5 q11EdgeS003G039082P05LogP4_exact hBridge19
theorem q11EdgeS003G039082P05LogP6_exact : (q11EdgeS003G039082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P05LogP6 := by
  have hBridge1 : q11EdgeS003G039082P05LogP6 = N3.frac (191742339645940873958054848806405057093873497382353319097452040583265478778170291886266255788696086773917329726116597473636241) (1370664776482003106826810833678633941102732214930514972242691848592129496227911675411441741774822454420178513808307273665073337720758026268561) := rfl
  have hBridge2 : q11EdgeS003G039082P05LogP5 = N3.frac (252502114084471455603659456786188056508233652631606021339230781544028951803406081182051408743646127066201) (4112532821118420054409049063444743163641417559385565801077885619137378715050903296687415005480738355652998007538191449) := rfl
  have hBridge3 : q11EdgeS003G039082P05LogY = N3.frac (27556655179) (577312469067) := rfl
  have hInt4 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27556655179 : Int) * (27556655179 : Int) * (333289686940235831850489 : Int) = (759369244654307522041 : Int) * 577312469067 * 577312469067 := rfl
  have hBridge8 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) = N3.frac (759369244654307522041) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P05LogY ^ 2) = (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) := pow_two q11EdgeS003G039082P05LogY
  have hBridge10 : (q11EdgeS003G039082P05LogY ^ 2) = N3.frac (759369244654307522041) (333289686940235831850489) := hBridge9.trans hBridge8
  have hInt11 : (4112532821118420054409049063444743163641417559385565801077885619137378715050903296687415005480738355652998007538191449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1370664776482003106826810833678633941102732214930514972242691848592129496227911675411441741774822454420178513808307273665073337720758026268561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (252502114084471455603659456786188056508233652631606021339230781544028951803406081182051408743646127066201 : Int) * (759369244654307522041 : Int) * (1370664776482003106826810833678633941102732214930514972242691848592129496227911675411441741774822454420178513808307273665073337720758026268561 : Int) = (191742339645940873958054848806405057093873497382353319097452040583265478778170291886266255788696086773917329726116597473636241 : Int) * 4112532821118420054409049063444743163641417559385565801077885619137378715050903296687415005480738355652998007538191449 * 333289686940235831850489 := rfl
  have hBridge15 : (q11EdgeS003G039082P05LogP5 * (q11EdgeS003G039082P05LogY ^ 2)) = N3.frac (191742339645940873958054848806405057093873497382353319097452040583265478778170291886266255788696086773917329726116597473636241) (1370664776482003106826810833678633941102732214930514972242691848592129496227911675411441741774822454420178513808307273665073337720758026268561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1370664776482003106826810833678633941102732214930514972242691848592129496227911675411441741774822454420178513808307273665073337720758026268561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1370664776482003106826810833678633941102732214930514972242691848592129496227911675411441741774822454420178513808307273665073337720758026268561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (191742339645940873958054848806405057093873497382353319097452040583265478778170291886266255788696086773917329726116597473636241 : Int) * 1370664776482003106826810833678633941102732214930514972242691848592129496227911675411441741774822454420178513808307273665073337720758026268561 = (191742339645940873958054848806405057093873497382353319097452040583265478778170291886266255788696086773917329726116597473636241 : Int) * 1370664776482003106826810833678633941102732214930514972242691848592129496227911675411441741774822454420178513808307273665073337720758026268561 := rfl
  have hBridge19 : (q11EdgeS003G039082P05LogP5 * (q11EdgeS003G039082P05LogY ^ 2)) = q11EdgeS003G039082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P05LogY ^ 2) 5 q11EdgeS003G039082P05LogP5 q11EdgeS003G039082P05LogP6 q11EdgeS003G039082P05LogP5_exact hBridge19
def q11EdgeS003G039082P05LogPositive : QI := ⟨((867168423521 : Rat) / 1099511627776), ((867168423523 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082P05LogPositive_exact : logPos q11EdgeS003G039082P05LogArgument q11EdgeS003G039082P05LogK = q11EdgeS003G039082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082P05LogArgument q11EdgeS003G039082P05LogK q11EdgeS003G039082P05LogDown q11EdgeS003G039082P05LogUp q11EdgeS003G039082P05LogY q11EdgeS003G039082P05LogH0 q11EdgeS003G039082P05LogP6 q11EdgeS003G039082P05LogPositive
    q11EdgeS003G039082P05LogDown_exact q11EdgeS003G039082P05LogUp_exact q11EdgeS003G039082P05LogY_exact q11EdgeS003G039082P05LogH0_exact q11EdgeS003G039082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P05LogDown = N3.frac (302434562123) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G039082P05LogUp = N3.frac (1209738248493) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082P05LogY = N3.frac (27556655179) (577312469067) := rfl
  have hBridge7 : q11EdgeS003G039082P05LogH0 = N3.frac (528176422842143364432945360476551269225854928173393571330435697635642131557326844605468516867569852084774011252634244196) (527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955) := rfl
  have hBridge8 : q11EdgeS003G039082P05LogP6 = N3.frac (191742339645940873958054848806405057093873497382353319097452040583265478778170291886266255788696086773917329726116597473636241) (1370664776482003106826810833678633941102732214930514972242691848592129496227911675411441741774822454420178513808307273665073337720758026268561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (302434562123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302434562122 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (577312469067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577312469066 rfl
  have hInt15 : (0 : Int) * 577312469067 ≤ (27556655179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27556655179 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G039082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (304691114558465265657300196281953004709181934541877295147837305983688218557557064822571905194706434334571038290963780577648505703985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27556655179 : Int) * (528176422842143364432945360476551269225854928173393571330435697635642131557326844605468516867569852084774011252634244196 : Int) * (304691114558465265657300196281953004709181934541877295147837305983688218557557064822571905194706434334571038290963780577648505703985 : Int) = (14554775557938643842961608166000178441171678527152018967408156787577695799569810127793012217060167621596151704229507722716454091084 : Int) * 577312469067 * 527775045376863906982494629808742039333981920121147611138328654455963601764865923074884925703361422308801410967401235955 := rfl
  have hBridge21 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogH0) = N3.frac (14554775557938643842961608166000178441171678527152018967408156787577695799569810127793012217060167621596151704229507722716454091084) (304691114558465265657300196281953004709181934541877295147837305983688218557557064822571905194706434334571038290963780577648505703985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (304691114558465265657300196281953004709181934541877295147837305983688218557557064822571905194706434334571038290963780577648505703985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (304691114558465265657300196281953004709181934541877295147837305983688218557557064822571905194706434334571038290963780577648505703985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (14554775557938643842961608166000178441171678527152018967408156787577695799569810127793012217060167621596151704229507722716454091084 : Int) * (304691114558465265657300196281953004709181934541877295147837305983688218557557064822571905194706434334571038290963780577648505703985 : Int) = (29109551115877287685923216332000356882343357054304037934816313575155391599139620255586024434120335243192303408459015445432908182168 : Int) * 1 * 304691114558465265657300196281953004709181934541877295147837305983688218557557064822571905194706434334571038290963780577648505703985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogH0)) = N3.frac (29109551115877287685923216332000356882343357054304037934816313575155391599139620255586024434120335243192303408459015445432908182168) (304691114558465265657300196281953004709181934541877295147837305983688218557557064822571905194706434334571038290963780577648505703985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1370664776482003106826810833678633941102732214930514972242691848592129496227911675411441741774822454420178513808307273665073337720758026268561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (791301866373992887692151125944356838941687391701257320467239401457156807290734552292976105046249789896866325673576425295398755001201562323960595747102587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27556655179 : Int) * (191742339645940873958054848806405057093873497382353319097452040583265478778170291886266255788696086773917329726116597473636241 : Int) * (791301866373992887692151125944356838941687391701257320467239401457156807290734552292976105046249789896866325673576425295398755001201562323960595747102587 : Int) = (5283777536837893610684018378127083884937679800812269533914641379842960836504380966051620696552510749255502386315041587329736436514742139 : Int) * 577312469067 * 1370664776482003106826810833678633941102732214930514972242691848592129496227911675411441741774822454420178513808307273665073337720758026268561 := rfl
  have hBridge31 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogP6) = N3.frac (5283777536837893610684018378127083884937679800812269533914641379842960836504380966051620696552510749255502386315041587329736436514742139) (791301866373992887692151125944356838941687391701257320467239401457156807290734552292976105046249789896866325673576425295398755001201562323960595747102587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (577312469067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (27556655179 : Int) * (27556655179 : Int) * (333289686940235831850489 : Int) = (759369244654307522041 : Int) * 577312469067 * 577312469067 := rfl
  have hBridge36 : (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) = N3.frac (759369244654307522041) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G039082P05LogY ^ 2) = (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogY) := pow_two q11EdgeS003G039082P05LogY
  have hBridge38 : (q11EdgeS003G039082P05LogY ^ 2) = N3.frac (759369244654307522041) (333289686940235831850489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 333289686940235831850489 - (759369244654307522041 : Int) * 1) * (333289686940235831850489 : Int) = (332530317695581524328448 : Int) * 1 * 333289686940235831850489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G039082P05LogY ^ 2)) = N3.frac (332530317695581524328448) (333289686940235831850489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (791301866373992887692151125944356838941687391701257320467239401457156807290734552292976105046249789896866325673576425295398755001201562323960595747102587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (333289686940235831850489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (789498959401147634309784088950144824921732735721744576960323688619658435711803411884782628036884692776437196361177494826098943043495532080361627854045184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (332530317695581524328448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5283777536837893610684018378127083884937679800812269533914641379842960836504380966051620696552510749255502386315041587329736436514742139 : Int) * 333289686940235831850489 * (789498959401147634309784088950144824921732735721744576960323688619658435711803411884782628036884692776437196361177494826098943043495532080361627854045184 : Int) = (5283777536837893610684018378127083884937679800812269533914641379842960836504380966051620696552510749255502386315041587329736436514742139 : Int) * 791301866373992887692151125944356838941687391701257320467239401457156807290734552292976105046249789896866325673576425295398755001201562323960595747102587 * (332530317695581524328448 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogP6) / ((1 : Rat) - (q11EdgeS003G039082P05LogY ^ 2))) = N3.frac (5283777536837893610684018378127083884937679800812269533914641379842960836504380966051620696552510749255502386315041587329736436514742139) (789498959401147634309784088950144824921732735721744576960323688619658435711803411884782628036884692776437196361177494826098943043495532080361627854045184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (789498959401147634309784088950144824921732735721744576960323688619658435711803411884782628036884692776437196361177494826098943043495532080361627854045184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (394749479700573817154892044475072412460866367860872288480161844309829217855901705942391314018442346388218598180588747413049471521747766040180813927022592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5283777536837893610684018378127083884937679800812269533914641379842960836504380966051620696552510749255502386315041587329736436514742139 : Int) * (394749479700573817154892044475072412460866367860872288480161844309829217855901705942391314018442346388218598180588747413049471521747766040180813927022592 : Int) = (5283777536837893610684018378127083884937679800812269533914641379842960836504380966051620696552510749255502386315041587329736436514742139 : Int) * 1 * 789498959401147634309784088950144824921732735721744576960323688619658435711803411884782628036884692776437196361177494826098943043495532080361627854045184 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogP6) / ((1 : Rat) - (q11EdgeS003G039082P05LogY ^ 2)))) = N3.frac (5283777536837893610684018378127083884937679800812269533914641379842960836504380966051620696552510749255502386315041587329736436514742139) (394749479700573817154892044475072412460866367860872288480161844309829217855901705942391314018442346388218598180588747413049471521747766040180813927022592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G039082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G039082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G039082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G039082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1209738248493 : Int) * 274877906944 - (302434562123 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G039082P05LogUp - q11EdgeS003G039082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1209738248492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (302434562123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1209738248492 : Int) = (1 : Int) * 1099511627776 * (302434562123 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G039082P05LogUp - q11EdgeS003G039082P05LogDown) / q11EdgeS003G039082P05LogDown) = N3.frac (1) (1209738248492) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (304691114558465265657300196281953004709181934541877295147837305983688218557557064822571905194706434334571038290963780577648505703985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (394749479700573817154892044475072412460866367860872288480161844309829217855901705942391314018442346388218598180588747413049471521747766040180813927022592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((29109551115877287685923216332000356882343357054304037934816313575155391599139620255586024434120335243192303408459015445432908182168 : Int) * 394749479700573817154892044475072412460866367860872288480161844309829217855901705942391314018442346388218598180588747413049471521747766040180813927022592 - (5283777536837893610684018378127083884937679800812269533914641379842960836504380966051620696552510749255502386315041587329736436514742139 : Int) * 304691114558465265657300196281953004709181934541877295147837305983688218557557064822571905194706434334571038290963780577648505703985) * (151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920 : Int) = (14519712420807664183244210979923295087541986907106267534861314427891063044369157616452998843759008686013613355628800217821646196244278786124524277797349381 : Int) * 304691114558465265657300196281953004709181934541877295147837305983688218557557064822571905194706434334571038290963780577648505703985 * 394749479700573817154892044475072412460866367860872288480161844309829217855901705942391314018442346388218598180588747413049471521747766040180813927022592 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogP6) / ((1 : Rat) - (q11EdgeS003G039082P05LogY ^ 2))))) = N3.frac (14519712420807664183244210979923295087541986907106267534861314427891063044369157616452998843759008686013613355628800217821646196244278786124524277797349381) (151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G039082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14493803947898952446425765716829574470275263941424925905691367155006813895656791380674424733839063964792648343994776511576084760272301666781388603392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((14519712420807664183244210979923295087541986907106267534861314427891063044369157616452998843759008686013613355628800217821646196244278786124524277797349381 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920) * (14493803947898952446425765716829574470275263941424925905691367155006813895656791380674424733839063964792648343994776511576084760272301666781388603392000000000000000000000 : Int) = (11431047023807671997276359174793242473269740217192044851244819331767982461243598441223858634487426578538554902650202667289819248098687406616396836737659621122588093945589 : Int) * 151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogP6) / ((1 : Rat) - (q11EdgeS003G039082P05LogY ^ 2))))) + ((q11EdgeS003G039082P05LogK : Rat) * L2.lo)) = N3.frac (11431047023807671997276359174793242473269740217192044851244819331767982461243598441223858634487426578538554902650202667289819248098687406616396836737659621122588093945589) (14493803947898952446425765716829574470275263941424925905691367155006813895656791380674424733839063964792648343994776511576084760272301666781388603392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (304691114558465265657300196281953004709181934541877295147837305983688218557557064822571905194706434334571038290963780577648505703985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (394749479700573817154892044475072412460866367860872288480161844309829217855901705942391314018442346388218598180588747413049471521747766040180813927022592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((29109551115877287685923216332000356882343357054304037934816313575155391599139620255586024434120335243192303408459015445432908182168 : Int) * 394749479700573817154892044475072412460866367860872288480161844309829217855901705942391314018442346388218598180588747413049471521747766040180813927022592 + (5283777536837893610684018378127083884937679800812269533914641379842960836504380966051620696552510749255502386315041587329736436514742139 : Int) * 304691114558465265657300196281953004709181934541877295147837305983688218557557064822571905194706434334571038290963780577648505703985) * (151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920 : Int) = (14519712420807668251752914345101375314236138064960858936874761053338604158643020095532842952132352545761549701062077144558483658826301030021580394148796411 : Int) * 304691114558465265657300196281953004709181934541877295147837305983688218557557064822571905194706434334571038290963780577648505703985 * 394749479700573817154892044475072412460866367860872288480161844309829217855901705942391314018442346388218598180588747413049471521747766040180813927022592 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogP6) / ((1 : Rat) - (q11EdgeS003G039082P05LogY ^ 2))))) = N3.frac (14519712420807668251752914345101375314236138064960858936874761053338604158643020095532842952132352545761549701062077144558483658826301030021580394148796411) (151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1209738248492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14519712420807668251752914345101375314236138064960858936874761053338604158643020095532842952132352545761549701062077144558483658826301030021580394148796411 : Int) * 1209738248492 + (1 : Int) * 151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920) * (151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920 : Int) = (14519712420933297535504312533512580717757933484183406495252813122948674627218573952316702909290755589801838659249701541196735163136846980797441357208754171 : Int) * 151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920 * 1209738248492 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogP6) / ((1 : Rat) - (q11EdgeS003G039082P05LogY ^ 2))))) + ((q11EdgeS003G039082P05LogUp - q11EdgeS003G039082P05LogDown) / q11EdgeS003G039082P05LogDown)) = N3.frac (14519712420933297535504312533512580717757933484183406495252813122948674627218573952316702909290755589801838659249701541196735163136846980797441357208754171) (151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G039082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (14493803947898952446425765716829574470275263941424925905691367155006813895656791380674424733839063964792648343994776511576084760272301666781388603392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14519712420933297535504312533512580717757933484183406495252813122948674627218573952316702909290755589801838659249701541196735163136846980797441357208754171 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920) * (14493803947898952446425765716829574470275263941424925905691367155006813895656791380674424733839063964792648343994776511576084760272301666781388603392000000000000000000000 : Int) = (11431047023819653327424300773997687983163212890055055433137684726997708052322764724442527411419787138056991902878893923501534290898836834261788408349758093710695166142731 : Int) * 151978549684720919604633437122902878797433551626435831064862310059284248874522156787820655897100303359464160299526667754024046535872889925469613361903697920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogP6) / ((1 : Rat) - (q11EdgeS003G039082P05LogY ^ 2))))) + ((q11EdgeS003G039082P05LogUp - q11EdgeS003G039082P05LogDown) / q11EdgeS003G039082P05LogDown)) + ((q11EdgeS003G039082P05LogK : Rat) * L2.hi)) = N3.frac (11431047023819653327424300773997687983163212890055055433137684726997708052322764724442527411419787138056991902878893923501534290898836834261788408349758093710695166142731) (14493803947898952446425765716829574470275263941424925905691367155006813895656791380674424733839063964792648343994776511576084760272301666781388603392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (14493803947898952446425765716829574470275263941424925905691367155006813895656791380674424733839063964792648343994776511576084760272301666781388603392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (867168423521 : Int) * 14493803947898952446425765716829574470275263941424925905691367155006813895656791380674424733839063964792648343994776511576084760272301666781388603392000000000000000000000 ≤ (11431047023807671997276359174793242473269740217192044851244819331767982461243598441223858634487426578538554902650202667289819248098687406616396836737659621122588093945589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8793050108045246981359548412002928321847130377575105972789336011631384913119186606191888298692096075187896045972883218999136472829069026684894317892267616071771765080064 rfl
  have hInt114 : (11431047023807671997276359174793242473269740217192044851244819331767982461243598441223858634487426578538554902650202667289819248098687406616396836737659621122588093945589 : Int) * 1099511627776 < ((867168423521 : Int)+1) * 14493803947898952446425765716829574470275263941424925905691367155006813895656791380674424733839063964792648343994776511576084760272301666781388603392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5700753839853705465066217304826646148428133563849819932902031143375428982537604774482536435146967889604752298021893292576948287443232640096494285499732383928228234919935 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogP6) / ((1 : Rat) - (q11EdgeS003G039082P05LogY ^ 2))))) + ((q11EdgeS003G039082P05LogK : Rat) * L2.lo))) = N3.frac (867168423521) 1099511627776 := root129_rdn_cert (867168423521 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (14493803947898952446425765716829574470275263941424925905691367155006813895656791380674424733839063964792648343994776511576084760272301666781388603392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((867168423523 : Int)-1) * 14493803947898952446425765716829574470275263941424925905691367155006813895656791380674424733839063964792648343994776511576084760272301666781388603392000000000000000000000 < (11431047023819653327424300773997687983163212890055055433137684726997708052322764724442527411419787138056991902878893923501534290898836834261788408349758093710695166142731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7472857974031225171998251893639804748554173593087562016995138965882435560196734702204262211111828915150055077459184697280857958975989168032769765053190146128924960096255 rfl
  have hInt118 : (11431047023819653327424300773997687983163212890055055433137684726997708052322764724442527411419787138056991902878893923501534290898836834261788408349758093710695166142731 : Int) * 1099511627776 ≤ (867168423523 : Int) * 14493803947898952446425765716829574470275263941424925905691367155006813895656791380674424733839063964792648343994776511576084760272301666781388603392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7020945973867727274427513823189769721721090348337363888696228189124378335460056678470162522727235049642593266535591814295226801296312498748618838338809853871075039903744 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogP6) / ((1 : Rat) - (q11EdgeS003G039082P05LogY ^ 2))))) + ((q11EdgeS003G039082P05LogUp - q11EdgeS003G039082P05LogDown) / q11EdgeS003G039082P05LogDown)) + ((q11EdgeS003G039082P05LogK : Rat) * L2.hi))) = N3.frac (867168423523) 1099511627776 := root129_rup_cert (867168423523 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G039082P05LogPositive.lo = N3.frac (867168423521) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G039082P05LogPositive.hi = N3.frac (867168423523) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (867168423521 : Int) * 1099511627776 = (867168423521 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogP6) / ((1 : Rat) - (q11EdgeS003G039082P05LogY ^ 2))))) + ((q11EdgeS003G039082P05LogK : Rat) * L2.lo))) = q11EdgeS003G039082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (867168423523 : Int) * 1099511627776 = (867168423523 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G039082P05LogY * q11EdgeS003G039082P05LogP6) / ((1 : Rat) - (q11EdgeS003G039082P05LogY ^ 2))))) + ((q11EdgeS003G039082P05LogUp - q11EdgeS003G039082P05LogDown) / q11EdgeS003G039082P05LogDown)) + ((q11EdgeS003G039082P05LogK : Rat) * L2.hi))) = q11EdgeS003G039082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G039082P05LogValue : QI := ⟨((867168423521 : Rat) / 1099511627776), ((867168423523 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G039082P05LogValue_exact : logI q11EdgeS003G039082P05LogArgument = q11EdgeS003G039082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082P05LogArgument q11EdgeS003G039082P05LogK q11EdgeS003G039082P05LogPositive q11EdgeS003G039082P05LogValue q11EdgeS003G039082P05LogK_exact q11EdgeS003G039082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P05LogArgument = N3.frac (15485754886726995394618560916812083512778489) (7037376715195571036534992131957925506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7037376715195571036534992131957925506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7037376715195571036534992131957925506249999 rfl
  have hInt7 : (0 : Int) * 7037376715195571036534992131957925506250000 < (15485754886726995394618560916812083512778489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15485754886726995394618560916812083512778488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P05LogPositive.lo = N3.frac (867168423521) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G039082P05LogPositive.hi = N3.frac (867168423523) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G039082P05LogValue.lo = N3.frac (867168423521) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G039082P05LogValue.hi = N3.frac (867168423523) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (867168423521 : Int) * 1099511627776 = (867168423521 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G039082P05LogPositive.lo = q11EdgeS003G039082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (867168423523 : Int) * 1099511627776 = (867168423523 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G039082P05LogPositive.hi = q11EdgeS003G039082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082P05AtanMagnitude : Rat := ((3671843860457604538933 : Rat) / 1415386007825000000000)
def q11EdgeS003G039082P05AtanReduced : Rat := ((1415386007825000000000 : Rat) / 3671843860457604538933)
def q11EdgeS003G039082P05AtanRatio : Rat := ((-841071844807604538933 : Rat) / 8759073728740209077866)
def q11EdgeS003G039082P05AtanDown : Rat := ((-26394579547 : Rat) / 274877906944)
def q11EdgeS003G039082P05AtanUp : Rat := ((-105578318187 : Rat) / 1099511627776)
def q11EdgeS003G039082P05AtanIndex : Nat := 2
theorem q11EdgeS003G039082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082P05AtanArgument = q11EdgeS003G039082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082P05AtanArgument = N3.frac (3671843860457604538933) (1415386007825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1415386007825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1415386007824999999999 rfl
  have hInt5 : (0 : Int) * 1415386007825000000000 ≤ (3671843860457604538933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3671843860457604538933 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082P05AtanMagnitude = N3.frac (3671843860457604538933) (1415386007825000000000) := rfl
  have hInt8 : (1415386007825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1415386007825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3671843860457604538933 : Int) * 1415386007825000000000 = (3671843860457604538933 : Int) * 1415386007825000000000 := rfl
  have hBridge11 : q11EdgeS003G039082P05AtanArgument = q11EdgeS003G039082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082P05AtanMagnitude = q11EdgeS003G039082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G039082P05AtanMagnitude = N3.frac (3671843860457604538933) (1415386007825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1415386007825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1415386007824999999999 rfl
  have hInt5 : (1 : Int) * 1415386007825000000000 < (3671843860457604538933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2256457852632604538932 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G039082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1415386007825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3671843860457604538933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3671843860457604538933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1415386007825000000000 * (3671843860457604538933 : Int) = (1415386007825000000000 : Int) * 1 * (3671843860457604538933 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G039082P05AtanMagnitude) = N3.frac (1415386007825000000000) (3671843860457604538933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G039082P05AtanReduced = N3.frac (1415386007825000000000) (3671843860457604538933) := rfl
  have hInt14 : (3671843860457604538933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3671843860457604538933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1415386007825000000000 : Int) * 3671843860457604538933 = (1415386007825000000000 : Int) * 3671843860457604538933 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G039082P05AtanMagnitude) = q11EdgeS003G039082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G039082P05AtanIndex_exact : atIdx q11EdgeS003G039082P05AtanReduced = q11EdgeS003G039082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G039082P05AtanReduced = N3.frac (1415386007825000000000) (3671843860457604538933) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3671843860457604538933 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3671843860457604538932 rfl
  have hInt12 : (1 : Int) * 3671843860457604538933 ≤ (1415386007825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7651244202142395461067 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3671843860457604538933 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3671843860457604538932 rfl
  have hInt24 : (3 : Int) * 3671843860457604538933 ≤ (1415386007825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307556481227186383201 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (3671843860457604538933 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3671843860457604538932 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1415386007825000000000 : Int) * 8 < (5 : Int) * 3671843860457604538933 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7036131239688022694664 rfl
  have hBridge37 : q11EdgeS003G039082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G039082P05AtanIndex]
theorem q11EdgeS003G039082P05AtanRatio_exact : (q11EdgeS003G039082P05AtanReduced - (q11EdgeS003G039082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082P05AtanReduced * ((q11EdgeS003G039082P05AtanIndex : Rat) / 4)) = q11EdgeS003G039082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G039082P05AtanReduced = N3.frac (1415386007825000000000) (3671843860457604538933) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G039082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G039082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G039082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3671843860457604538933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7343687720915209077866 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1415386007825000000000 : Int) * 2 - (1 : Int) * 3671843860457604538933) * (7343687720915209077866 : Int) = (-841071844807604538933 : Int) * 3671843860457604538933 * 2 := rfl
  have hBridge16 : (q11EdgeS003G039082P05AtanReduced - ((q11EdgeS003G039082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-841071844807604538933) (7343687720915209077866) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3671843860457604538933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3671843860457604538933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1415386007825000000000 : Int) * (1 : Int) * (3671843860457604538933 : Int) = (707693003912500000000 : Int) * 3671843860457604538933 * 2 := rfl
  have hBridge22 : (q11EdgeS003G039082P05AtanReduced * ((q11EdgeS003G039082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (707693003912500000000) (3671843860457604538933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3671843860457604538933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3671843860457604538933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3671843860457604538933 + (707693003912500000000 : Int) * 1) * (3671843860457604538933 : Int) = (4379536864370104538933 : Int) * 1 * 3671843860457604538933 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082P05AtanReduced * ((q11EdgeS003G039082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4379536864370104538933) (3671843860457604538933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7343687720915209077866 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3671843860457604538933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8759073728740209077866 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4379536864370104538933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-841071844807604538933 : Int) * 3671843860457604538933 * (8759073728740209077866 : Int) = (-841071844807604538933 : Int) * 7343687720915209077866 * (4379536864370104538933 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082P05AtanReduced - ((q11EdgeS003G039082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P05AtanReduced * ((q11EdgeS003G039082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-841071844807604538933) (8759073728740209077866) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082P05AtanRatio = N3.frac (-841071844807604538933) (8759073728740209077866) := rfl
  have hInt35 : (8759073728740209077866 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8759073728740209077866 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-841071844807604538933 : Int) * 8759073728740209077866 = (-841071844807604538933 : Int) * 8759073728740209077866 := rfl
  have hBridge38 : ((q11EdgeS003G039082P05AtanReduced - ((q11EdgeS003G039082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P05AtanReduced * ((q11EdgeS003G039082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082P05AtanDown_exact : rdn q11EdgeS003G039082P05AtanRatio = q11EdgeS003G039082P05AtanDown := by
  have hBridge1 : q11EdgeS003G039082P05AtanRatio = N3.frac (-841071844807604538933) (8759073728740209077866) := rfl
  have hInt2 : 0 < (8759073728740209077866 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-105578318188 : Int) * 8759073728740209077866 ≤ (-841071844807604538933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4112874267073819823800 rfl
  have hInt4 : (-841071844807604538933 : Int) * 1099511627776 < ((-105578318188 : Int)+1) * 8759073728740209077866 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4646199461666389254065 rfl
  have hBridge5 : (rdn q11EdgeS003G039082P05AtanRatio) = N3.frac (-105578318188) 1099511627776 := root129_rdn_cert (-105578318188 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P05AtanDown = N3.frac (-26394579547) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105578318188 : Int) * 274877906944 = (-26394579547 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082P05AtanRatio) = q11EdgeS003G039082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082P05AtanUp_exact : rup q11EdgeS003G039082P05AtanRatio = q11EdgeS003G039082P05AtanUp := by
  have hBridge1 : q11EdgeS003G039082P05AtanRatio = N3.frac (-841071844807604538933) (8759073728740209077866) := rfl
  have hInt2 : 0 < (8759073728740209077866 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-105578318187 : Int)-1) * 8759073728740209077866 < (-841071844807604538933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4112874267073819823799 rfl
  have hInt4 : (-841071844807604538933 : Int) * 1099511627776 ≤ (-105578318187 : Int) * 8759073728740209077866 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4646199461666389254066 rfl
  have hBridge5 : (rup q11EdgeS003G039082P05AtanRatio) = N3.frac (-105578318187) 1099511627776 := root129_rup_cert (-105578318187 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P05AtanUp = N3.frac (-105578318187) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105578318187 : Int) * 1099511627776 = (-105578318187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082P05AtanRatio) = q11EdgeS003G039082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082P05AtanH0 : Rat := ((1215273602922891808948056385541318646444785445103781023119078855075063092853907413532666739642154489501530592988184059 : Rat) / (495 * 2 ^ 380))
def q11EdgeS003G039082P05AtanH1 : Rat := ((5348218377795047090803249860132707213809992657149869267902786738648257068499421312436289478029 : Rat) / (495 * 2 ^ 304))
def q11EdgeS003G039082P05AtanH2 : Rat := ((42425305039493665582207053377384642763958059326783200185926016939735979 : Rat) / (495 * 2 ^ 228))
def q11EdgeS003G039082P05AtanH3 : Rat := ((561167446297679949212440333038725456909406209359 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G039082P05AtanH4 : Rat := ((824866436519891361083615 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G039082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P05AtanP1 : Rat := ((696673829462910725209 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G039082P05AtanP2 : Rat := ((485354424658516816047328050035522308093681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G039082P05AtanP3 : Rat := ((338133725673616696398651649332141188903213902825292402020304329 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G039082P05AtanP4 : Rat := ((235568917535599876327574121945178708403919778355296586827800112476402394680272129761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G039082P05AtanP5 : Rat := ((164114699881958988106161177642508627306377348243980243072663352280305315315217616823329740142135461845049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G039082P05AtanP6 : Rat := ((114334416437920671004699787999174554774603008932434380648014339850530876196898176441068748031736765279607136903228781776140241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G039082P05AtanH6_exact : hsum (-q11EdgeS003G039082P05AtanDown ^ 2) 6 0 = q11EdgeS003G039082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G039082P05AtanDown = N3.frac (-26394579547) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26394579547 : Int) * (-26394579547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (696673829462910725209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P05AtanDown ^ 2) = (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) := pow_two q11EdgeS003G039082P05AtanDown
  have hBridge8 : (q11EdgeS003G039082P05AtanDown ^ 2) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P05AtanDown ^ 2)) = N3.frac (-696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082P05AtanH5_exact : hsum (-q11EdgeS003G039082P05AtanDown ^ 2) 5 1 = q11EdgeS003G039082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G039082P05AtanDown = N3.frac (-26394579547) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26394579547 : Int) * (-26394579547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (696673829462910725209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P05AtanDown ^ 2) = (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) := pow_two q11EdgeS003G039082P05AtanDown
  have hBridge8 : (q11EdgeS003G039082P05AtanDown ^ 2) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P05AtanDown ^ 2)) = N3.frac (-696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-696673829462910725209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH6)) = q11EdgeS003G039082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P05AtanDown ^ 2) 5 0 q11EdgeS003G039082P05AtanH6 q11EdgeS003G039082P05AtanH5 q11EdgeS003G039082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c218cb68ee725c5b : q11EdgeS003G039082P05AtanH4 = N3.frac (824866436519891361083615) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P05AtanH4_exact : hsum (-q11EdgeS003G039082P05AtanDown ^ 2) 4 2 = q11EdgeS003G039082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G039082P05AtanDown = N3.frac (-26394579547) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26394579547 : Int) * (-26394579547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (696673829462910725209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P05AtanDown ^ 2) = (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) := pow_two q11EdgeS003G039082P05AtanDown
  have hBridge8 : (q11EdgeS003G039082P05AtanDown ^ 2) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P05AtanDown ^ 2)) = N3.frac (-696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P05AtanH4 = N3.frac (824866436519891361083615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c218cb68ee725c5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-696673829462910725209 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-696673829462910725209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH5) = N3.frac (-696673829462910725209) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-696673829462910725209 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824866436519891361083615 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH5)) = N3.frac (824866436519891361083615) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824866436519891361083615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824866436519891361083615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH5)) = q11EdgeS003G039082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P05AtanDown ^ 2) 4 1 q11EdgeS003G039082P05AtanH5 q11EdgeS003G039082P05AtanH4 q11EdgeS003G039082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_85d322eeba707d4f : q11EdgeS003G039082P05AtanH3 = N3.frac (561167446297679949212440333038725456909406209359) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P05AtanH3_exact : hsum (-q11EdgeS003G039082P05AtanDown ^ 2) 3 3 = q11EdgeS003G039082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G039082P05AtanDown = N3.frac (-26394579547) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26394579547 : Int) * (-26394579547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (696673829462910725209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P05AtanDown ^ 2) = (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) := pow_two q11EdgeS003G039082P05AtanDown
  have hBridge8 : (q11EdgeS003G039082P05AtanDown ^ 2) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P05AtanDown ^ 2)) = N3.frac (-696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P05AtanH3 = N3.frac (561167446297679949212440333038725456909406209359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_85d322eeba707d4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P05AtanH4 = N3.frac (824866436519891361083615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c218cb68ee725c5b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-696673829462910725209 : Int) * (824866436519891361083615 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-574662859125737669520130123324945299737350535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH4) = N3.frac (-574662859125737669520130123324945299737350535) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-574662859125737669520130123324945299737350535 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561167446297679949212440333038725456909406209359 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH4)) = N3.frac (561167446297679949212440333038725456909406209359) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561167446297679949212440333038725456909406209359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561167446297679949212440333038725456909406209359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH4)) = q11EdgeS003G039082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P05AtanDown ^ 2) 3 2 q11EdgeS003G039082P05AtanH4 q11EdgeS003G039082P05AtanH3 q11EdgeS003G039082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eab9966f168d8195 : q11EdgeS003G039082P05AtanH2 = N3.frac (42425305039493665582207053377384642763958059326783200185926016939735979) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P05AtanH2_exact : hsum (-q11EdgeS003G039082P05AtanDown ^ 2) 2 4 = q11EdgeS003G039082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G039082P05AtanDown = N3.frac (-26394579547) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26394579547 : Int) * (-26394579547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (696673829462910725209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P05AtanDown ^ 2) = (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) := pow_two q11EdgeS003G039082P05AtanDown
  have hBridge8 : (q11EdgeS003G039082P05AtanDown ^ 2) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P05AtanDown ^ 2)) = N3.frac (-696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P05AtanH2 = N3.frac (42425305039493665582207053377384642763958059326783200185926016939735979) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_eab9966f168d8195
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P05AtanH3 = N3.frac (561167446297679949212440333038725456909406209359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_85d322eeba707d4f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-696673829462910725209 : Int) * (561167446297679949212440333038725456909406209359 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-55850096254589570509099704090890444616635487704213324828420339004433 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH3) = N3.frac (-55850096254589570509099704090890444616635487704213324828420339004433) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-55850096254589570509099704090890444616635487704213324828420339004433 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42425305039493665582207053377384642763958059326783200185926016939735979 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH3)) = N3.frac (42425305039493665582207053377384642763958059326783200185926016939735979) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42425305039493665582207053377384642763958059326783200185926016939735979 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42425305039493665582207053377384642763958059326783200185926016939735979 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH3)) = q11EdgeS003G039082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P05AtanDown ^ 2) 2 3 q11EdgeS003G039082P05AtanH3 q11EdgeS003G039082P05AtanH2 q11EdgeS003G039082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7131344b6d839ecb : q11EdgeS003G039082P05AtanH1 = N3.frac (5348218377795047090803249860132707213809992657149869267902786738648257068499421312436289478029) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P05AtanH1_exact : hsum (-q11EdgeS003G039082P05AtanDown ^ 2) 1 5 = q11EdgeS003G039082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G039082P05AtanDown = N3.frac (-26394579547) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26394579547 : Int) * (-26394579547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (696673829462910725209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P05AtanDown ^ 2) = (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) := pow_two q11EdgeS003G039082P05AtanDown
  have hBridge8 : (q11EdgeS003G039082P05AtanDown ^ 2) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P05AtanDown ^ 2)) = N3.frac (-696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P05AtanH1 = N3.frac (5348218377795047090803249860132707213809992657149869267902786738648257068499421312436289478029) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7131344b6d839ecb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P05AtanH2 = N3.frac (42425305039493665582207053377384642763958059326783200185926016939735979) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_eab9966f168d8195
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-696673829462910725209 : Int) * (42425305039493665582207053377384642763958059326783200185926016939735979 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-29556599727996176945446757268051131365883902128202433776624047647309562875787591887879594611 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH2) = N3.frac (-29556599727996176945446757268051131365883902128202433776624047647309562875787591887879594611) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-29556599727996176945446757268051131365883902128202433776624047647309562875787591887879594611 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5348218377795047090803249860132707213809992657149869267902786738648257068499421312436289478029 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH2)) = N3.frac (5348218377795047090803249860132707213809992657149869267902786738648257068499421312436289478029) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5348218377795047090803249860132707213809992657149869267902786738648257068499421312436289478029 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5348218377795047090803249860132707213809992657149869267902786738648257068499421312436289478029 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH2)) = q11EdgeS003G039082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P05AtanDown ^ 2) 1 4 q11EdgeS003G039082P05AtanH2 q11EdgeS003G039082P05AtanH1 q11EdgeS003G039082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5071109a2c5b9836 : q11EdgeS003G039082P05AtanH0 = N3.frac (1215273602922891808948056385541318646444785445103781023119078855075063092853907413532666739642154489501530592988184059) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P05AtanH0_exact : hsum (-q11EdgeS003G039082P05AtanDown ^ 2) 0 6 = q11EdgeS003G039082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G039082P05AtanDown = N3.frac (-26394579547) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26394579547 : Int) * (-26394579547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (696673829462910725209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P05AtanDown ^ 2) = (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) := pow_two q11EdgeS003G039082P05AtanDown
  have hBridge8 : (q11EdgeS003G039082P05AtanDown ^ 2) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P05AtanDown ^ 2)) = N3.frac (-696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P05AtanH0 = N3.frac (1215273602922891808948056385541318646444785445103781023119078855075063092853907413532666739642154489501530592988184059) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5071109a2c5b9836
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P05AtanH1 = N3.frac (5348218377795047090803249860132707213809992657149869267902786738648257068499421312436289478029) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7131344b6d839ecb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-696673829462910725209 : Int) * (5348218377795047090803249860132707213809992657149869267902786738648257068499421312436289478029 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-3725963778062391681826417556874405649868988576243733170571472118788924451787539757962122618347588135924460461933061 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH1) = N3.frac (-3725963778062391681826417556874405649868988576243733170571472118788924451787539757962122618347588135924460461933061) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-3725963778062391681826417556874405649868988576243733170571472118788924451787539757962122618347588135924460461933061 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1215273602922891808948056385541318646444785445103781023119078855075063092853907413532666739642154489501530592988184059 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH1)) = N3.frac (1215273602922891808948056385541318646444785445103781023119078855075063092853907413532666739642154489501530592988184059) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1215273602922891808948056385541318646444785445103781023119078855075063092853907413532666739642154489501530592988184059 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1215273602922891808948056385541318646444785445103781023119078855075063092853907413532666739642154489501530592988184059 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P05AtanDown ^ 2)) * q11EdgeS003G039082P05AtanH1)) = q11EdgeS003G039082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P05AtanDown ^ 2) 0 5 q11EdgeS003G039082P05AtanH1 q11EdgeS003G039082P05AtanH0 q11EdgeS003G039082P05AtanH1_exact hBridge33
theorem q11EdgeS003G039082P05AtanP0_exact : (q11EdgeS003G039082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G039082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9c7f6703c57ac0ed : q11EdgeS003G039082P05AtanP1 = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P05AtanP1_exact : (q11EdgeS003G039082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G039082P05AtanP1 = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9c7f6703c57ac0ed
  have hBridge2 : q11EdgeS003G039082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P05AtanDown = N3.frac (-26394579547) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26394579547 : Int) * (-26394579547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (696673829462910725209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P05AtanDown ^ 2) = (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) := pow_two q11EdgeS003G039082P05AtanDown
  have hBridge10 : (q11EdgeS003G039082P05AtanDown ^ 2) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (696673829462910725209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (696673829462910725209 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P05AtanP0 * (q11EdgeS003G039082P05AtanDown ^ 2)) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (696673829462910725209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (696673829462910725209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P05AtanP0 * (q11EdgeS003G039082P05AtanDown ^ 2)) = q11EdgeS003G039082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P05AtanDown ^ 2) 0 q11EdgeS003G039082P05AtanP0 q11EdgeS003G039082P05AtanP1 q11EdgeS003G039082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6612a8f4543be9ee : q11EdgeS003G039082P05AtanP2 = N3.frac (485354424658516816047328050035522308093681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P05AtanP2_exact : (q11EdgeS003G039082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G039082P05AtanP2 = N3.frac (485354424658516816047328050035522308093681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6612a8f4543be9ee
  have hBridge2 : q11EdgeS003G039082P05AtanP1 = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9c7f6703c57ac0ed
  have hBridge3 : q11EdgeS003G039082P05AtanDown = N3.frac (-26394579547) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26394579547 : Int) * (-26394579547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (696673829462910725209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P05AtanDown ^ 2) = (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) := pow_two q11EdgeS003G039082P05AtanDown
  have hBridge10 : (q11EdgeS003G039082P05AtanDown ^ 2) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (696673829462910725209 : Int) * (696673829462910725209 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (485354424658516816047328050035522308093681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P05AtanP1 * (q11EdgeS003G039082P05AtanDown ^ 2)) = N3.frac (485354424658516816047328050035522308093681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (485354424658516816047328050035522308093681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (485354424658516816047328050035522308093681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P05AtanP1 * (q11EdgeS003G039082P05AtanDown ^ 2)) = q11EdgeS003G039082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P05AtanDown ^ 2) 1 q11EdgeS003G039082P05AtanP1 q11EdgeS003G039082P05AtanP2 q11EdgeS003G039082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d5680e46e64d2da8 : q11EdgeS003G039082P05AtanP3 = N3.frac (338133725673616696398651649332141188903213902825292402020304329) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P05AtanP3_exact : (q11EdgeS003G039082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G039082P05AtanP3 = N3.frac (338133725673616696398651649332141188903213902825292402020304329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d5680e46e64d2da8
  have hBridge2 : q11EdgeS003G039082P05AtanP2 = N3.frac (485354424658516816047328050035522308093681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6612a8f4543be9ee
  have hBridge3 : q11EdgeS003G039082P05AtanDown = N3.frac (-26394579547) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26394579547 : Int) * (-26394579547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (696673829462910725209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P05AtanDown ^ 2) = (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) := pow_two q11EdgeS003G039082P05AtanDown
  have hBridge10 : (q11EdgeS003G039082P05AtanDown ^ 2) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (485354424658516816047328050035522308093681 : Int) * (696673829462910725209 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (338133725673616696398651649332141188903213902825292402020304329 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P05AtanP2 * (q11EdgeS003G039082P05AtanDown ^ 2)) = N3.frac (338133725673616696398651649332141188903213902825292402020304329) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (338133725673616696398651649332141188903213902825292402020304329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (338133725673616696398651649332141188903213902825292402020304329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P05AtanP2 * (q11EdgeS003G039082P05AtanDown ^ 2)) = q11EdgeS003G039082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P05AtanDown ^ 2) 2 q11EdgeS003G039082P05AtanP2 q11EdgeS003G039082P05AtanP3 q11EdgeS003G039082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c125f6bafcc2c8dd : q11EdgeS003G039082P05AtanP4 = N3.frac (235568917535599876327574121945178708403919778355296586827800112476402394680272129761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P05AtanP4_exact : (q11EdgeS003G039082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G039082P05AtanP4 = N3.frac (235568917535599876327574121945178708403919778355296586827800112476402394680272129761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c125f6bafcc2c8dd
  have hBridge2 : q11EdgeS003G039082P05AtanP3 = N3.frac (338133725673616696398651649332141188903213902825292402020304329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d5680e46e64d2da8
  have hBridge3 : q11EdgeS003G039082P05AtanDown = N3.frac (-26394579547) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26394579547 : Int) * (-26394579547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (696673829462910725209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P05AtanDown ^ 2) = (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) := pow_two q11EdgeS003G039082P05AtanDown
  have hBridge10 : (q11EdgeS003G039082P05AtanDown ^ 2) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (338133725673616696398651649332141188903213902825292402020304329 : Int) * (696673829462910725209 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (235568917535599876327574121945178708403919778355296586827800112476402394680272129761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P05AtanP3 * (q11EdgeS003G039082P05AtanDown ^ 2)) = N3.frac (235568917535599876327574121945178708403919778355296586827800112476402394680272129761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (235568917535599876327574121945178708403919778355296586827800112476402394680272129761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (235568917535599876327574121945178708403919778355296586827800112476402394680272129761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P05AtanP3 * (q11EdgeS003G039082P05AtanDown ^ 2)) = q11EdgeS003G039082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P05AtanDown ^ 2) 3 q11EdgeS003G039082P05AtanP3 q11EdgeS003G039082P05AtanP4 q11EdgeS003G039082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e7087f39d8d3919 : q11EdgeS003G039082P05AtanP5 = N3.frac (164114699881958988106161177642508627306377348243980243072663352280305315315217616823329740142135461845049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P05AtanP5_exact : (q11EdgeS003G039082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G039082P05AtanP5 = N3.frac (164114699881958988106161177642508627306377348243980243072663352280305315315217616823329740142135461845049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0e7087f39d8d3919
  have hBridge2 : q11EdgeS003G039082P05AtanP4 = N3.frac (235568917535599876327574121945178708403919778355296586827800112476402394680272129761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c125f6bafcc2c8dd
  have hBridge3 : q11EdgeS003G039082P05AtanDown = N3.frac (-26394579547) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26394579547 : Int) * (-26394579547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (696673829462910725209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P05AtanDown ^ 2) = (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) := pow_two q11EdgeS003G039082P05AtanDown
  have hBridge10 : (q11EdgeS003G039082P05AtanDown ^ 2) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (235568917535599876327574121945178708403919778355296586827800112476402394680272129761 : Int) * (696673829462910725209 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (164114699881958988106161177642508627306377348243980243072663352280305315315217616823329740142135461845049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P05AtanP4 * (q11EdgeS003G039082P05AtanDown ^ 2)) = N3.frac (164114699881958988106161177642508627306377348243980243072663352280305315315217616823329740142135461845049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164114699881958988106161177642508627306377348243980243072663352280305315315217616823329740142135461845049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (164114699881958988106161177642508627306377348243980243072663352280305315315217616823329740142135461845049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P05AtanP4 * (q11EdgeS003G039082P05AtanDown ^ 2)) = q11EdgeS003G039082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P05AtanDown ^ 2) 4 q11EdgeS003G039082P05AtanP4 q11EdgeS003G039082P05AtanP5 q11EdgeS003G039082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9a0fdeab5512f198 : q11EdgeS003G039082P05AtanP6 = N3.frac (114334416437920671004699787999174554774603008932434380648014339850530876196898176441068748031736765279607136903228781776140241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P05AtanP6_exact : (q11EdgeS003G039082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G039082P05AtanP6 = N3.frac (114334416437920671004699787999174554774603008932434380648014339850530876196898176441068748031736765279607136903228781776140241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9a0fdeab5512f198
  have hBridge2 : q11EdgeS003G039082P05AtanP5 = N3.frac (164114699881958988106161177642508627306377348243980243072663352280305315315217616823329740142135461845049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0e7087f39d8d3919
  have hBridge3 : q11EdgeS003G039082P05AtanDown = N3.frac (-26394579547) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26394579547 : Int) * (-26394579547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (696673829462910725209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P05AtanDown ^ 2) = (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanDown) := pow_two q11EdgeS003G039082P05AtanDown
  have hBridge10 : (q11EdgeS003G039082P05AtanDown ^ 2) = N3.frac (696673829462910725209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164114699881958988106161177642508627306377348243980243072663352280305315315217616823329740142135461845049 : Int) * (696673829462910725209 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (114334416437920671004699787999174554774603008932434380648014339850530876196898176441068748031736765279607136903228781776140241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P05AtanP5 * (q11EdgeS003G039082P05AtanDown ^ 2)) = N3.frac (114334416437920671004699787999174554774603008932434380648014339850530876196898176441068748031736765279607136903228781776140241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114334416437920671004699787999174554774603008932434380648014339850530876196898176441068748031736765279607136903228781776140241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (114334416437920671004699787999174554774603008932434380648014339850530876196898176441068748031736765279607136903228781776140241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P05AtanP5 * (q11EdgeS003G039082P05AtanDown ^ 2)) = q11EdgeS003G039082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P05AtanDown ^ 2) 5 q11EdgeS003G039082P05AtanP5 q11EdgeS003G039082P05AtanP6 q11EdgeS003G039082P05AtanP5_exact hBridge19
def q11EdgeS003G039082P05AtanSeries : QI := ⟨((-31507346979316432473527024455499084118151534858999054860896434474088418022696748795836894347256485549497445623232052174390521852985867731277372178561029 : Rat) / (6435 * 2 ^ 494)), ((-31507346979014103582551987497372522527795392805302078000814102840241801124084420597411333495138621327048146054417088049803015010857207905780318290315259 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS003G039082P05AtanShifted : QI := ⟨((11548291962383060804071215274345112149219015059043481368893173868839452196580957910980397941230517223501375470176228633981486876784163974312553201597754853280884414731 : Rat) / (613689422607421875 * 2 ^ 494)), ((2309658392482378626789130257215917056078670574798793116899025938825451420658839249321821581290541625324947571116149643520283760734655634447086460853065605177273282097 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS003G039082P05AtanPositive : QI := ⟨((7551237385313828924644641007279846746845414435121772691724059051928257637670496735099212766592703021755046777851714654623370966971117691629312019076336841630641230287 : Rat) / (122737884521484375 * 2 ^ 494)), ((37756186926597976953254582078768733506096258257541527558421409124366976605657742909837189947711527822566363226016323878880642123477251496837659570889071600414516094709 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G039082P05AtanValue : QI := ⟨((1322578499015 : Rat) / 1099511627776), ((1322578499017 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_da84b9849a85ebf6 : q11EdgeS003G039082P05AtanSeries.lo = N3.frac (-31507346979316432473527024455499084118151534858999054860896434474088418022696748795836894347256485549497445623232052174390521852985867731277372178561029) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c57873c45214228d : q11EdgeS003G039082P05AtanSeries.hi = N3.frac (-31507346979014103582551987497372522527795392805302078000814102840241801124084420597411333495138621327048146054417088049803015010857207905780318290315259) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P05AtanSeries_exact : atser q11EdgeS003G039082P05AtanRatio = q11EdgeS003G039082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082P05AtanRatio q11EdgeS003G039082P05AtanDown q11EdgeS003G039082P05AtanUp q11EdgeS003G039082P05AtanH0 q11EdgeS003G039082P05AtanP6 q11EdgeS003G039082P05AtanSeries
    q11EdgeS003G039082P05AtanDown_exact q11EdgeS003G039082P05AtanUp_exact q11EdgeS003G039082P05AtanH0_exact q11EdgeS003G039082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P05AtanDown = N3.frac (-26394579547) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G039082P05AtanUp = N3.frac (-105578318187) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082P05AtanH0 = N3.frac (1215273602922891808948056385541318646444785445103781023119078855075063092853907413532666739642154489501530592988184059) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5071109a2c5b9836
  have hBridge7 : q11EdgeS003G039082P05AtanP6 = N3.frac (114334416437920671004699787999174554774603008932434380648014339850530876196898176441068748031736765279607136903228781776140241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9a0fdeab5512f198
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-26394579547 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26394579546 rfl
  have hBridge11 : q11EdgeS003G039082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-26394579547 : Int) * (1215273602922891808948056385541318646444785445103781023119078855075063092853907413532666739642154489501530592988184059 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (-32076635783717559558554200659211635668861258174139549885185572893644437460376306476260996542525984987611325614880704576352841273 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanH0) = N3.frac (-32076635783717559558554200659211635668861258174139549885185572893644437460376306476260996542525984987611325614880704576352841273) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G039082P05AtanDown) = N3.frac (26394579547) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-26394579547) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (26394579547 : Int) * (114334416437920671004699787999174554774603008932434380648014339850530876196898176441068748031736765279607136903228781776140241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (3017808849630521538109164965198248756336567774612690808371691900781529301958637752733030427619375731737058271901191321730237537702250827 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G039082P05AtanDown) * q11EdgeS003G039082P05AtanP6) = N3.frac (3017808849630521538109164965198248756336567774612690808371691900781529301958637752733030427619375731737058271901191321730237537702250827) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3017808849630521538109164965198248756336567774612690808371691900781529301958637752733030427619375731737058271901191321730237537702250827 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (3017808849630521538109164965198248756336567774612690808371691900781529301958637752733030427619375731737058271901191321730237537702250827 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G039082P05AtanDown) * q11EdgeS003G039082P05AtanP6) / (13 : Rat)) = N3.frac (3017808849630521538109164965198248756336567774612690808371691900781529301958637752733030427619375731737058271901191321730237537702250827) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-32076635783717559558554200659211635668861258174139549885185572893644437460376306476260996542525984987611325614880704576352841273 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (3017808849630521538109164965198248756336567774612690808371691900781529301958637752733030427619375731737058271901191321730237537702250827 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-31507346979316432473527024455499084118151534858999054860896434474088418022696748795836894347256485549497445623232052174390521852985867731277372178561029 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanH0) - (((-q11EdgeS003G039082P05AtanDown) * q11EdgeS003G039082P05AtanP6) / (13 : Rat))) = N3.frac (-31507346979316432473527024455499084118151534858999054860896434474088418022696748795836894347256485549497445623232052174390521852985867731277372178561029) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-32076635783717559558554200659211635668861258174139549885185572893644437460376306476260996542525984987611325614880704576352841273 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (3017808849630521538109164965198248756336567774612690808371691900781529301958637752733030427619375731737058271901191321730237537702250827 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-31507346979313444842765890239176356044835988592730281658799567910188130047714975081827955295881279849374102441257632486701339673577354796115046950242299 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanH0) + (((-q11EdgeS003G039082P05AtanDown) * q11EdgeS003G039082P05AtanP6) / (13 : Rat))) = N3.frac (-31507346979313444842765890239176356044835988592730281658799567910188130047714975081827955295881279849374102441257632486701339673577354796115046950242299) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-105578318187 : Int) * 274877906944 - (-26394579547 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G039082P05AtanUp - q11EdgeS003G039082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-31507346979313444842765890239176356044835988592730281658799567910188130047714975081827955295881279849374102441257632486701339673577354796115046950242299 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-31507346979014103582551987497372522527795392805302078000814102840241801124084420597411333495138621327048146054417088049803015010857207905780318290315259 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanH0) + (((-q11EdgeS003G039082P05AtanDown) * q11EdgeS003G039082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P05AtanUp - q11EdgeS003G039082P05AtanDown)) = N3.frac (-31507346979014103582551987497372522527795392805302078000814102840241801124084420597411333495138621327048146054417088049803015010857207905780318290315259) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G039082P05AtanSeries.lo = N3.frac (-31507346979316432473527024455499084118151534858999054860896434474088418022696748795836894347256485549497445623232052174390521852985867731277372178561029) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da84b9849a85ebf6
  have hBridge53 : q11EdgeS003G039082P05AtanSeries.hi = N3.frac (-31507346979014103582551987497372522527795392805302078000814102840241801124084420597411333495138621327048146054417088049803015010857207905780318290315259) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c57873c45214228d
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-31507346979316432473527024455499084118151534858999054860896434474088418022696748795836894347256485549497445623232052174390521852985867731277372178561029 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-31507346979316432473527024455499084118151534858999054860896434474088418022696748795836894347256485549497445623232052174390521852985867731277372178561029 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanH0) - (((-q11EdgeS003G039082P05AtanDown) * q11EdgeS003G039082P05AtanP6) / (13 : Rat))) = q11EdgeS003G039082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-31507346979014103582551987497372522527795392805302078000814102840241801124084420597411333495138621327048146054417088049803015010857207905780318290315259 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-31507346979014103582551987497372522527795392805302078000814102840241801124084420597411333495138621327048146054417088049803015010857207905780318290315259 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G039082P05AtanDown * q11EdgeS003G039082P05AtanH0) + (((-q11EdgeS003G039082P05AtanDown) * q11EdgeS003G039082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P05AtanUp - q11EdgeS003G039082P05AtanDown)) = q11EdgeS003G039082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4af9f0b1e99ae4b9 : q11EdgeS003G039082P05AtanShifted.lo = N3.frac (11548291962383060804071215274345112149219015059043481368893173868839452196580957910980397941230517223501375470176228633981486876784163974312553201597754853280884414731) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57f74261ba464fd2 : q11EdgeS003G039082P05AtanShifted.hi = N3.frac (2309658392482378626789130257215917056078670574798793116899025938825451420658839249321821581290541625324947571116149643520283760734655634447086460853065605177273282097) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P05AtanShifted_exact : atanS q11EdgeS003G039082P05AtanReduced = q11EdgeS003G039082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082P05AtanReduced q11EdgeS003G039082P05AtanRatio q11EdgeS003G039082P05AtanIndex q11EdgeS003G039082P05AtanSeries q11EdgeS003G039082P05AtanShifted
    q11EdgeS003G039082P05AtanIndex_exact q11EdgeS003G039082P05AtanRatio_exact q11EdgeS003G039082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G039082P05AtanSeries.lo = N3.frac (-31507346979316432473527024455499084118151534858999054860896434474088418022696748795836894347256485549497445623232052174390521852985867731277372178561029) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da84b9849a85ebf6
  have hBridge9 : q11EdgeS003G039082P05AtanSeries.hi = N3.frac (-31507346979014103582551987497372522527795392805302078000814102840241801124084420597411333495138621327048146054417088049803015010857207905780318290315259) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c57873c45214228d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-31507346979316432473527024455499084118151534858999054860896434474088418022696748795836894347256485549497445623232052174390521852985867731277372178561029 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (11548291962383060804071215274345112149219015059043481368893173868839452196580957910980397941230517223501375470176228633981486876784163974312553201597754853280884414731 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G039082P05AtanSeries.lo) = N3.frac (11548291962383060804071215274345112149219015059043481368893173868839452196580957910980397941230517223501375470176228633981486876784163974312553201597754853280884414731) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-31507346979014103582551987497372522527795392805302078000814102840241801124084420597411333495138621327048146054417088049803015010857207905780318290315259 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (2309658392482378626789130257215917056078670574798793116899025938825451420658839249321821581290541625324947571116149643520283760734655634447086460853065605177273282097 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G039082P05AtanSeries.hi) = N3.frac (2309658392482378626789130257215917056078670574798793116899025938825451420658839249321821581290541625324947571116149643520283760734655634447086460853065605177273282097) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G039082P05AtanShifted.lo = N3.frac (11548291962383060804071215274345112149219015059043481368893173868839452196580957910980397941230517223501375470176228633981486876784163974312553201597754853280884414731) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4af9f0b1e99ae4b9
  have hBridge21 : q11EdgeS003G039082P05AtanShifted.hi = N3.frac (2309658392482378626789130257215917056078670574798793116899025938825451420658839249321821581290541625324947571116149643520283760734655634447086460853065605177273282097) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57f74261ba464fd2
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (11548291962383060804071215274345112149219015059043481368893173868839452196580957910980397941230517223501375470176228633981486876784163974312553201597754853280884414731 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (11548291962383060804071215274345112149219015059043481368893173868839452196580957910980397941230517223501375470176228633981486876784163974312553201597754853280884414731 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G039082P05AtanSeries.lo) = q11EdgeS003G039082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (2309658392482378626789130257215917056078670574798793116899025938825451420658839249321821581290541625324947571116149643520283760734655634447086460853065605177273282097 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (2309658392482378626789130257215917056078670574798793116899025938825451420658839249321821581290541625324947571116149643520283760734655634447086460853065605177273282097 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G039082P05AtanSeries.hi) = q11EdgeS003G039082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G039082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b54a6e5edef508b4 : q11EdgeS003G039082P05AtanPositive.lo = N3.frac (7551237385313828924644641007279846746845414435121772691724059051928257637670496735099212766592703021755046777851714654623370966971117691629312019076336841630641230287) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44373af764e00251 : q11EdgeS003G039082P05AtanPositive.hi = N3.frac (37756186926597976953254582078768733506096258257541527558421409124366976605657742909837189947711527822566363226016323878880642123477251496837659570889071600414516094709) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G039082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P05AtanPositive_exact : atanP q11EdgeS003G039082P05AtanMagnitude = q11EdgeS003G039082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082P05AtanMagnitude q11EdgeS003G039082P05AtanReduced q11EdgeS003G039082P05AtanShifted q11EdgeS003G039082P05AtanPositive
    q11EdgeS003G039082P05AtanReduced_exact q11EdgeS003G039082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P05AtanMagnitude = N3.frac (3671843860457604538933) (1415386007825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1415386007825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1415386007824999999999 rfl
  have hInt7 : (1 : Int) * 1415386007825000000000 < (3671843860457604538933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2256457852632604538932 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G039082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G039082P05AtanShifted.lo = N3.frac (11548291962383060804071215274345112149219015059043481368893173868839452196580957910980397941230517223501375470176228633981486876784163974312553201597754853280884414731) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4af9f0b1e99ae4b9
  have hBridge24 : q11EdgeS003G039082P05AtanShifted.hi = N3.frac (2309658392482378626789130257215917056078670574798793116899025938825451420658839249321821581290541625324947571116149643520283760734655634447086460853065605177273282097) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57f74261ba464fd2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) - (2309658392482378626789130257215917056078670574798793116899025938825451420658839249321821581290541625324947571116149643520283760734655634447086460853065605177273282097 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (7551237385313828924644641007279846746845414435121772691724059051928257637670496735099212766592703021755046777851714654623370966971117691629312019076336841630641230287 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P05AtanShifted.hi) = N3.frac (7551237385313828924644641007279846746845414435121772691724059051928257637670496735099212766592703021755046777851714654623370966971117691629312019076336841630641230287) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (11548291962383060804071215274345112149219015059043481368893173868839452196580957910980397941230517223501375470176228633981486876784163974312553201597754853280884414731 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (37756186926597976953254582078768733506096258257541527558421409124366976605657742909837189947711527822566363226016323878880642123477251496837659570889071600414516094709 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P05AtanShifted.lo) = N3.frac (37756186926597976953254582078768733506096258257541527558421409124366976605657742909837189947711527822566363226016323878880642123477251496837659570889071600414516094709) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G039082P05AtanPositive.lo = N3.frac (7551237385313828924644641007279846746845414435121772691724059051928257637670496735099212766592703021755046777851714654623370966971117691629312019076336841630641230287) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b54a6e5edef508b4
  have hBridge46 : q11EdgeS003G039082P05AtanPositive.hi = N3.frac (37756186926597976953254582078768733506096258257541527558421409124366976605657742909837189947711527822566363226016323878880642123477251496837659570889071600414516094709) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44373af764e00251
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (7551237385313828924644641007279846746845414435121772691724059051928257637670496735099212766592703021755046777851714654623370966971117691629312019076336841630641230287 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (7551237385313828924644641007279846746845414435121772691724059051928257637670496735099212766592703021755046777851714654623370966971117691629312019076336841630641230287 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P05AtanShifted.hi) = q11EdgeS003G039082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (37756186926597976953254582078768733506096258257541527558421409124366976605657742909837189947711527822566363226016323878880642123477251496837659570889071600414516094709 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (37756186926597976953254582078768733506096258257541527558421409124366976605657742909837189947711527822566363226016323878880642123477251496837659570889071600414516094709 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P05AtanShifted.lo) = q11EdgeS003G039082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G039082P05AtanValue_exact : atanI q11EdgeS003G039082P05AtanArgument = q11EdgeS003G039082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082P05AtanArgument q11EdgeS003G039082P05AtanMagnitude q11EdgeS003G039082P05AtanPositive q11EdgeS003G039082P05AtanValue
    q11EdgeS003G039082P05AtanMagnitude_exact q11EdgeS003G039082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P05AtanArgument = N3.frac (3671843860457604538933) (1415386007825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1415386007825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1415386007824999999999 rfl
  have hInt7 : (0 : Int) * 1415386007825000000000 ≤ (3671843860457604538933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3671843860457604538933 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P05AtanPositive.lo = N3.frac (7551237385313828924644641007279846746845414435121772691724059051928257637670496735099212766592703021755046777851714654623370966971117691629312019076336841630641230287) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b54a6e5edef508b4
  have hBridge10 : q11EdgeS003G039082P05AtanPositive.hi = N3.frac (37756186926597976953254582078768733506096258257541527558421409124366976605657742909837189947711527822566363226016323878880642123477251496837659570889071600414516094709) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44373af764e00251
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1322578499015 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (7551237385313828924644641007279846746845414435121772691724059051928257637670496735099212766592703021755046777851714654623370966971117691629312019076336841630641230287 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3767488150015372730806362709861613541021926367631041824437979410303708446439727349350919151467354038990016521170647177706198947078998566032617032585061271518641651712 rfl
  have hInt13 : (7551237385313828924644641007279846746845414435121772691724059051928257637670496735099212766592703021755046777851714654623370966971117691629312019076336841630641230287 : Int) * 1099511627776 < ((1322578499015 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2510153075385692896987567969425581826944395209884298599242856538192937534593145077359758902661886846764197948131306453022615966513570220200500868214938728481358348287 rfl
  have hBridge14 : (rdn q11EdgeS003G039082P05AtanPositive.lo) = N3.frac (1322578499015) 1099511627776 := root129_rdn_cert (1322578499015 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1322578499017 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (37756186926597976953254582078768733506096258257541527558421409124366976605657742909837189947711527822566363226016323878880642123477251496837659570889071600414516094709 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19150716748445756525547374375621533947305232347138930266249656742530060563101287900691224488318386894040648986935277201909171254857401657264850837178027632843171037183 rfl
  have hInt17 : (37756186926597976953254582078768733506096258257541527558421409124366976605657742909837189947711527822566363226016323878880642123477251496837659570889071600414516094709 : Int) * 1099511627776 ≤ (1322578499017 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12237489378559571613422279020814442892526375540437771852154522999953169342063074232862165782327817534730423359574490951734903313105442273900738666821972367156828962816 rfl
  have hBridge18 : (rup q11EdgeS003G039082P05AtanPositive.hi) = N3.frac (1322578499017) 1099511627776 := root129_rup_cert (1322578499017 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082P05AtanValue.lo = N3.frac (1322578499015) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G039082P05AtanValue.hi = N3.frac (1322578499017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1322578499015 : Int) * 1099511627776 = (1322578499015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082P05AtanPositive.lo) = q11EdgeS003G039082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1322578499017 : Int) * 1099511627776 = (1322578499017 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082P05AtanPositive.hi) = q11EdgeS003G039082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082P05 : EV := ⟨⟨((-27010197539 : Rat) / 137438953472), ((-54020395077 : Rat) / 274877906944)⟩, ⟨((867168423521 : Rat) / 2199023255552), ((867168423523 : Rat) / 2199023255552)⟩, ⟨((1322578499015 : Rat) / 1099511627776), ((1322578499017 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G039082P05AtU_exact : edge q11EdgeS003G039082P05U q11EdgeS003G039082Y = q11EdgeS003G039082P05 := by
  refine q11Edge082_exact q11EdgeS003G039082P05U q11EdgeS003G039082Y q11EdgeS003G039082P05LogArgument q11EdgeS003G039082P05AtanArgument q11EdgeS003G039082P05LogValue q11EdgeS003G039082P05AtanValue q11EdgeS003G039082P05
    q11EdgeS003G039082P05LogArgument_exact q11EdgeS003G039082P05AtanArgument_exact q11EdgeS003G039082P05LogValue_exact q11EdgeS003G039082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P05U = N3.frac (3671843860457604538933) (2652805442394065022500) := rfl
  have hBridge5 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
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
  have hInt17 : 0 < (2652805442394065022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2652805442394065022499 rfl
  have hInt18 : (0 : Int) * 2652805442394065022500 ≤ (3671843860457604538933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3671843860457604538933 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082P05LogValue.lo = N3.frac (867168423521) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G039082P05LogValue.hi = N3.frac (867168423523) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (867168423521 : Int) * (2199023255552 : Int) = (867168423521 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P05LogValue.lo) = N3.frac (867168423521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (867168423523 : Int) * (2199023255552 : Int) = (867168423523 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P05LogValue.hi) = N3.frac (867168423523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082P05AtanValue.lo = N3.frac (1322578499015) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G039082P05AtanValue.hi = N3.frac (1322578499017) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((867168423521 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1331854832031 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1331854832031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3671843860457604538933 : Int) * (-1331854832031 : Int) * (5833580860279460462661122129920000 : Int) = (-4890362988013821495997233914962923 : Int) * 2652805442394065022500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4890362988013821495997233914962923) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (1322578499015 : Int) * (9114970094186656972908003328 : Int) = (5849872192987567327476171875 : Int) * 1061122176957626009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082P05AtanValue.lo) = N3.frac (5849872192987567327476171875) (9114970094186656972908003328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4890362988013821495997233914962923 : Int) * 9114970094186656972908003328 + (5849872192987567327476171875 : Int) * 5833580860279460462661122129920000) * (5833580860279460462661122129920000 : Int) = (-1146444784501778406412483914962923 : Int) * 5833580860279460462661122129920000 * 9114970094186656972908003328 := rfl
  have hBridge57 : ((q11EdgeS003G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P05AtanValue.lo)) = N3.frac (-1146444784501778406412483914962923) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((867168423523 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1331854832029 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1331854832029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2652805442394065022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3671843860457604538933 : Int) * (-1331854832029 : Int) * (5833580860279460462661122129920000 : Int) = (-4890362988006477808276318705885057 : Int) * 2652805442394065022500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4890362988006477808276318705885057) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (1322578499017 : Int) * (9114970094186656972908003328 : Int) = (5849872192996413490025078125 : Int) * 1061122176957626009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082P05AtanValue.hi) = N3.frac (5849872192996413490025078125) (9114970094186656972908003328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5833580860279460462661122129920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4890362988006477808276318705885057 : Int) * 9114970094186656972908003328 + (5849872192996413490025078125 : Int) * 5833580860279460462661122129920000) * (5833580860279460462661122129920000 : Int) = (-1146444784488773174660268705885057 : Int) * 5833580860279460462661122129920000 * 9114970094186656972908003328 := rfl
  have hBridge77 : ((q11EdgeS003G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P05AtanValue.hi)) = N3.frac (-1146444784488773174660268705885057) (5833580860279460462661122129920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5833580860279460462661122129920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-216081580312 : Int) * 5833580860279460462661122129920000 ≤ (-1146444784501778406412483914962923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4166373925100472928048347718090752 rfl
  have hInt80 : (-1146444784501778406412483914962923 : Int) * 1099511627776 < ((-216081580312 : Int)+1) * 5833580860279460462661122129920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1667206935178987534612774411829247 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P05AtanValue.lo))) = N3.frac (-216081580312) 1099511627776 := root129_rdn_cert (-216081580312 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5833580860279460462661122129920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-216081580308 : Int)-1) * 5833580860279460462661122129920000 < (-1146444784488773174660268705885057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 965034877744356767133598920736767 rfl
  have hInt84 : (-1146444784488773174660268705885057 : Int) * 1099511627776 ≤ (-216081580308 : Int) * 5833580860279460462661122129920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4868545982535103695527523209183232 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P05AtanValue.hi))) = N3.frac (-216081580308) 1099511627776 := root129_rup_cert (-216081580308 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082P05.g.lo = N3.frac (-27010197539) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-216081580312 : Int) * 137438953472 = (-27010197539 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P05AtanValue.lo))) = q11EdgeS003G039082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082P05.g.hi = N3.frac (-54020395077) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-216081580308 : Int) * 274877906944 = (-54020395077 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P05AtanValue.hi))) = q11EdgeS003G039082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082P05.l.lo = N3.frac (867168423521) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (867168423521 : Int) * 2199023255552 = (867168423521 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P05LogValue.lo) = q11EdgeS003G039082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082P05.l.hi = N3.frac (867168423523) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (867168423523 : Int) * 2199023255552 = (867168423523 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P05LogValue.hi) = q11EdgeS003G039082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082P05.a.lo = N3.frac (1322578499015) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1322578499015 : Int) * 1099511627776 = (1322578499015 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G039082P05AtanValue.lo = q11EdgeS003G039082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082P05.a.hi = N3.frac (1322578499017) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1322578499017 : Int) * 1099511627776 = (1322578499017 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G039082P05AtanValue.hi = q11EdgeS003G039082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082P05_exact : edge (q11EdgeS003G039082X - pinnedEdge 5) q11EdgeS003G039082Y = q11EdgeS003G039082P05 := by
  rw [q11EdgeS003G039082P05U_exact]
  exact q11EdgeS003G039082P05AtU_exact

end Li2Lean.P0.Q11Data
end
