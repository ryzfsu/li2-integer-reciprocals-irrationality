/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G010.Coordinates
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
def q11EdgeS004G010082P01U : Rat := ((77248428808819651927 : Rat) / 43066943433321302500)
def q11EdgeS004G010082P01LogArgument : Rat := ((6787620605332849918247336480313434813329 : Rat) / 1854761616688896858673866200296506250000)
def q11EdgeS004G010082P01AtanArgument : Rat := ((77248428808819651927 : Rat) / 28640894746875000000)
theorem q11EdgeS004G010082P01U_exact : q11EdgeS004G010082X - pinnedEdge 1 = q11EdgeS004G010082P01U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186797065192630280729 : Int) * 32 - (12 : Int) * 86133886866642605000) * (43066943433321302500 : Int) = (77248428808819651927 : Int) * 86133886866642605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G010082X - pinnedEdge 1) = N3.frac (77248428808819651927) (43066943433321302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082P01U = N3.frac (77248428808819651927) (43066943433321302500) := rfl
  have hInt9 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (77248428808819651927 : Int) * 43066943433321302500 = (77248428808819651927 : Int) * 43066943433321302500 := rfl
  have hBridge12 : (q11EdgeS004G010082X - pinnedEdge 1) = q11EdgeS004G010082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G010082P01LogArgument_exact : q11EdgeS004G010082P01U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082P01LogArgument := by
  have hBridge1 : q11EdgeS004G010082P01U = N3.frac (77248428808819651927) (43066943433321302500) := rfl
  have hInt2 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (77248428808819651927 : Int) * (77248428808819651927 : Int) * (1854761616688896858673866200296506250000 : Int) = (5967319753431277947925070855313434813329 : Int) * 43066943433321302500 * 43066943433321302500 := rfl
  have hBridge6 : (q11EdgeS004G010082P01U * q11EdgeS004G010082P01U) = N3.frac (5967319753431277947925070855313434813329) (1854761616688896858673866200296506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P01U ^ 2) = (q11EdgeS004G010082P01U * q11EdgeS004G010082P01U) := pow_two q11EdgeS004G010082P01U
  have hBridge8 : (q11EdgeS004G010082P01U ^ 2) = N3.frac (5967319753431277947925070855313434813329) (1854761616688896858673866200296506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt10 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11456357898750000 : Int) * (11456357898750000 : Int) * (296761858670223497387818592047441 : Int) = (131248136304251515251562500000000 : Int) * 17226777373328521 * 17226777373328521 := rfl
  have hBridge14 : (q11EdgeS004G010082Y * q11EdgeS004G010082Y) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G010082Y ^ 2) = (q11EdgeS004G010082Y * q11EdgeS004G010082Y) := pow_two q11EdgeS004G010082Y
  have hBridge16 : (q11EdgeS004G010082Y ^ 2) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := hBridge15.trans hBridge14
  have hInt17 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5967319753431277947925070855313434813329 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 1854761616688896858673866200296506250000) * (1854761616688896858673866200296506250000 : Int) = (6787620605332849918247336480313434813329 : Int) * 1854761616688896858673866200296506250000 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082P01U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (6787620605332849918247336480313434813329) (1854761616688896858673866200296506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082P01LogArgument = N3.frac (6787620605332849918247336480313434813329) (1854761616688896858673866200296506250000) := rfl
  have hInt23 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6787620605332849918247336480313434813329 : Int) * 1854761616688896858673866200296506250000 = (6787620605332849918247336480313434813329 : Int) * 1854761616688896858673866200296506250000 := rfl
  have hBridge26 : ((q11EdgeS004G010082P01U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082P01AtanArgument_exact : q11EdgeS004G010082P01U / q11EdgeS004G010082Y = q11EdgeS004G010082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G010082P01U = N3.frac (77248428808819651927) (43066943433321302500) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28640894746875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (77248428808819651927 : Int) * 17226777373328521 * (28640894746875000000 : Int) = (77248428808819651927 : Int) * 43066943433321302500 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082P01U / q11EdgeS004G010082Y) = N3.frac (77248428808819651927) (28640894746875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082P01AtanArgument = N3.frac (77248428808819651927) (28640894746875000000) := rfl
  have hInt10 : (28640894746875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (28640894746875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77248428808819651927 : Int) * 28640894746875000000 = (77248428808819651927 : Int) * 28640894746875000000 := rfl
  have hBridge13 : (q11EdgeS004G010082P01U / q11EdgeS004G010082Y) = q11EdgeS004G010082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082P01LogK : Int := 2
def q11EdgeS004G010082P01LogDown : Rat := ((1005933554121 : Rat) / 1099511627776)
def q11EdgeS004G010082P01LogUp : Rat := ((502966777061 : Rat) / 549755813888)
def q11EdgeS004G010082P01LogY : Rat := ((-93578073655 : Rat) / 2105445181897)
theorem q11EdgeS004G010082P01LogK_exact : logRed q11EdgeS004G010082P01LogArgument = q11EdgeS004G010082P01LogK := by
  have hBridge1 : q11EdgeS004G010082P01LogArgument = N3.frac (6787620605332849918247336480313434813329) (1854761616688896858673866200296506250000) := rfl
  have hInt2 : (1854761616688896858673866200296506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-239836330400974578660553388669382549231 : Int) * 6787620605332849918247336480313434813329 + (877696628768508014421300908758320330502 : Int) * 1854761616688896858673866200296506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082P01LogArgument.num = (6787620605332849918247336480313434813329 : Int) ∧ q11EdgeS004G010082P01LogArgument.den = (1854761616688896858673866200296506250000 : Nat) := N3.canonical hInt2 (-239836330400974578660553388669382549231) (877696628768508014421300908758320330502) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6787620605332849918247336480313434813329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6787620605332849918247336480313434813329 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6787620605332849918247336480313434813329 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1854761616688896858673866200296506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1854761616688896858673866200296506250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1854761616688896858673866200296506250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6787620605332849918247336480313434813329 : Int) * 1 * (7419046466755587434695464801186025000000 : Int) = (6787620605332849918247336480313434813329 : Int) * 1854761616688896858673866200296506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G010082P01LogArgument / pow2z (2 : Int)) = N3.frac (6787620605332849918247336480313434813329) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6787620605332849918247336480313434813329 : Int) * 3 ≤ (4 : Int) * 7419046466755587434695464801186025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9313324051023799984039849763803795560013 rfl
  have hBridge42 : (q11EdgeS004G010082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt45 : (2 : Int) * 7419046466755587434695464801186025000000 ≤ (6787620605332849918247336480313434813329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5524768882487374885351079838568254439987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G010082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G010082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6787620605332849918247336480313434813329 : Int) - (Nat.log2 1854761616688896858673866200296506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G010082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G010082P01LogDown_exact : rdn (q11EdgeS004G010082P01LogArgument / pow2z q11EdgeS004G010082P01LogK) = q11EdgeS004G010082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G010082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P01LogArgument = N3.frac (6787620605332849918247336480313434813329) (1854761616688896858673866200296506250000) := rfl
  have hInt10 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6787620605332849918247336480313434813329 : Int) * 1 * (7419046466755587434695464801186025000000 : Int) = (6787620605332849918247336480313434813329 : Int) * 1854761616688896858673866200296506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P01LogArgument / pow2z q11EdgeS004G010082P01LogK) = N3.frac (6787620605332849918247336480313434813329) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7419046466755587434695464801186025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1005933554121 : Int) * 7419046466755587434695464801186025000000 ≤ (6787620605332849918247336480313434813329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3144739878859563708698505958676466426304 rfl
  have hInt18 : (6787620605332849918247336480313434813329 : Int) * 1099511627776 < ((1005933554121 : Int)+1) * 7419046466755587434695464801186025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4274306587896023725996958842509558573695 rfl
  have hBridge19 : (rdn (q11EdgeS004G010082P01LogArgument / pow2z q11EdgeS004G010082P01LogK)) = N3.frac (1005933554121) 1099511627776 := root129_rdn_cert (1005933554121 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P01LogDown = N3.frac (1005933554121) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1005933554121 : Int) * 1099511627776 = (1005933554121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G010082P01LogArgument / pow2z q11EdgeS004G010082P01LogK)) = q11EdgeS004G010082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P01LogUp_exact : rup (q11EdgeS004G010082P01LogArgument / pow2z q11EdgeS004G010082P01LogK) = q11EdgeS004G010082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G010082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P01LogArgument = N3.frac (6787620605332849918247336480313434813329) (1854761616688896858673866200296506250000) := rfl
  have hInt10 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6787620605332849918247336480313434813329 : Int) * 1 * (7419046466755587434695464801186025000000 : Int) = (6787620605332849918247336480313434813329 : Int) * 1854761616688896858673866200296506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P01LogArgument / pow2z q11EdgeS004G010082P01LogK) = N3.frac (6787620605332849918247336480313434813329) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7419046466755587434695464801186025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1005933554122 : Int)-1) * 7419046466755587434695464801186025000000 < (6787620605332849918247336480313434813329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3144739878859563708698505958676466426303 rfl
  have hInt18 : (6787620605332849918247336480313434813329 : Int) * 1099511627776 ≤ (1005933554122 : Int) * 7419046466755587434695464801186025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4274306587896023725996958842509558573696 rfl
  have hBridge19 : (rup (q11EdgeS004G010082P01LogArgument / pow2z q11EdgeS004G010082P01LogK)) = N3.frac (1005933554122) 1099511627776 := root129_rup_cert (1005933554122 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P01LogUp = N3.frac (502966777061) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1005933554122 : Int) * 549755813888 = (502966777061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G010082P01LogArgument / pow2z q11EdgeS004G010082P01LogK)) = q11EdgeS004G010082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P01LogY_exact : logCoordinate q11EdgeS004G010082P01LogDown = q11EdgeS004G010082P01LogY := by
  have hBridge1 : q11EdgeS004G010082P01LogDown = N3.frac (1005933554121) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1005933554121 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-93578073655 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082P01LogDown - (1 : Rat)) = N3.frac (-93578073655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1005933554121 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2105445181897 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082P01LogDown + (1 : Rat)) = N3.frac (2105445181897) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-93578073655 : Int) * 1099511627776 * (2105445181897 : Int) = (-93578073655 : Int) * 1099511627776 * (2105445181897 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082P01LogDown - (1 : Rat)) / (q11EdgeS004G010082P01LogDown + (1 : Rat))) = N3.frac (-93578073655) (2105445181897) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082P01LogDown = ((q11EdgeS004G010082P01LogDown - (1 : Rat)) / (q11EdgeS004G010082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082P01LogDown = N3.frac (-93578073655) (2105445181897) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082P01LogY = N3.frac (-93578073655) (2105445181897) := rfl
  have hInt23 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-93578073655 : Int) * 2105445181897 = (-93578073655 : Int) * 2105445181897 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082P01LogDown = q11EdgeS004G010082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082P01LogH0 : Rat := ((107911107826762831857946044697819586451014974338506708677751703787664687732836575285557816249505288300808194190274778358306612 : Rat) / 107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087)
def q11EdgeS004G010082P01LogH1 : Rat := ((8118690276531761505298660766374254203882361440501869494908408800818850690591807682550697333278730741 : Rat) / 24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143)
def q11EdgeS004G010082P01LogH2 : Rat := ((5495630016961463121095035691246321243729433065909477956151043929272391761952 : Rat) / 27439373075927403493883650063952871948877467516117141663885412919718446266635)
def q11EdgeS004G010082P01LogH3 : Rat := ((177127541940124153696072582474804456167111911735629 : Rat) / 1237987624507499279476052982231775569227947527577503)
def q11EdgeS004G010082P01LogH4 : Rat := ((4440064114229730093385084 : Rat) / 39896094725759622748667481)
def q11EdgeS004G010082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P01LogP1 : Rat := ((8756855868980605059025 : Rat) / 4432899413973291416518609)
def q11EdgeS004G010082P01LogP2 : Rat := ((76682524710100067755588701499185423733950625 : Rat) / 19650597214404750467873856860821834432189643294881)
def q11EdgeS004G010082P01LogP3 : Rat := ((671497816555890048862258208472767832951943829783567788524560640625 : Rat) / 87109120875960011091694127187151974440880849257514735440906072761010940529)
def q11EdgeS004G010082P01LogP4 : Rat := ((5880209595915107480381219700171909160801102343783590978110481952220085942162269937890625 : Rat) / 386145970882771738628898239206644756921891361693740984948782667981156002870418234864477321920804161)
def q11EdgeS004G010082P01LogP5 : Rat := ((51492147910825281047308683978136028317112656425304195158889607508523041847815956718922120522010719412119140625 : Rat) / 1711746248034386490964478880724314763014516183112157373517075002732905029044643726404926416710637228901876534162408301132049)
def q11EdgeS004G010082P01LogP6 : Rat := ((450909317639327763803293090059156409140697282092374272933649617672589921842611044219877309033868262771781492217952240692910400390625 : Rat) / 7587998939782612210081370488642665927009143747774541973575805685184555751947178881179222476840758222658309777711124604390263284471635780833174799841)
theorem q11EdgeS004G010082P01LogH6_exact : hsum (q11EdgeS004G010082P01LogY ^ 2) 6 0 = q11EdgeS004G010082P01LogH6 := by
  have hBridge1 : q11EdgeS004G010082P01LogY = N3.frac (-93578073655) (2105445181897) := rfl
  have hInt2 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93578073655 : Int) * (-93578073655 : Int) * (4432899413973291416518609 : Int) = (8756855868980605059025 : Int) * 2105445181897 * 2105445181897 := rfl
  have hBridge6 : (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) = N3.frac (8756855868980605059025) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P01LogY ^ 2) = (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) := pow_two q11EdgeS004G010082P01LogY
  have hBridge8 : (q11EdgeS004G010082P01LogY ^ 2) = N3.frac (8756855868980605059025) (4432899413973291416518609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082P01LogH5_exact : hsum (q11EdgeS004G010082P01LogY ^ 2) 5 1 = q11EdgeS004G010082P01LogH5 := by
  have hBridge1 : q11EdgeS004G010082P01LogY = N3.frac (-93578073655) (2105445181897) := rfl
  have hInt2 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93578073655 : Int) * (-93578073655 : Int) * (4432899413973291416518609 : Int) = (8756855868980605059025 : Int) * 2105445181897 * 2105445181897 := rfl
  have hBridge6 : (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) = N3.frac (8756855868980605059025) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P01LogY ^ 2) = (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) := pow_two q11EdgeS004G010082P01LogY
  have hBridge8 : (q11EdgeS004G010082P01LogY ^ 2) = N3.frac (8756855868980605059025) (4432899413973291416518609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8756855868980605059025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4432899413973291416518609 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH6)) = q11EdgeS004G010082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P01LogY ^ 2) 5 0 q11EdgeS004G010082P01LogH6 q11EdgeS004G010082P01LogH5 q11EdgeS004G010082P01LogH6_exact hBridge32
theorem q11EdgeS004G010082P01LogH4_exact : hsum (q11EdgeS004G010082P01LogY ^ 2) 4 2 = q11EdgeS004G010082P01LogH4 := by
  have hBridge1 : q11EdgeS004G010082P01LogY = N3.frac (-93578073655) (2105445181897) := rfl
  have hInt2 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93578073655 : Int) * (-93578073655 : Int) * (4432899413973291416518609 : Int) = (8756855868980605059025 : Int) * 2105445181897 * 2105445181897 := rfl
  have hBridge6 : (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) = N3.frac (8756855868980605059025) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P01LogY ^ 2) = (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) := pow_two q11EdgeS004G010082P01LogY
  have hBridge8 : (q11EdgeS004G010082P01LogY ^ 2) = N3.frac (8756855868980605059025) (4432899413973291416518609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P01LogH4 = N3.frac (4440064114229730093385084) (39896094725759622748667481) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8756855868980605059025 : Int) * (1 : Int) * (4432899413973291416518609 : Int) = (796077806270964096275 : Int) * 4432899413973291416518609 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH5) = N3.frac (796077806270964096275) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39896094725759622748667481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4432899413973291416518609 + (796077806270964096275 : Int) * 9) * (39896094725759622748667481 : Int) = (4440064114229730093385084 : Int) * 9 * 4432899413973291416518609 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH5)) = N3.frac (4440064114229730093385084) (39896094725759622748667481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39896094725759622748667481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39896094725759622748667481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4440064114229730093385084 : Int) * 39896094725759622748667481 = (4440064114229730093385084 : Int) * 39896094725759622748667481 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH5)) = q11EdgeS004G010082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P01LogY ^ 2) 4 1 q11EdgeS004G010082P01LogH5 q11EdgeS004G010082P01LogH4 q11EdgeS004G010082P01LogH5_exact hBridge32
theorem q11EdgeS004G010082P01LogH3_exact : hsum (q11EdgeS004G010082P01LogY ^ 2) 3 3 = q11EdgeS004G010082P01LogH3 := by
  have hBridge1 : q11EdgeS004G010082P01LogY = N3.frac (-93578073655) (2105445181897) := rfl
  have hInt2 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93578073655 : Int) * (-93578073655 : Int) * (4432899413973291416518609 : Int) = (8756855868980605059025 : Int) * 2105445181897 * 2105445181897 := rfl
  have hBridge6 : (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) = N3.frac (8756855868980605059025) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P01LogY ^ 2) = (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) := pow_two q11EdgeS004G010082P01LogY
  have hBridge8 : (q11EdgeS004G010082P01LogY ^ 2) = N3.frac (8756855868980605059025) (4432899413973291416518609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P01LogH3 = N3.frac (177127541940124153696072582474804456167111911735629) (1237987624507499279476052982231775569227947527577503) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P01LogH4 = N3.frac (4440064114229730093385084) (39896094725759622748667481) := rfl
  have hInt19 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39896094725759622748667481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176855374929642754210864711747396509889706789653929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8756855868980605059025 : Int) * (4440064114229730093385084 : Int) * (176855374929642754210864711747396509889706789653929 : Int) = (38881001497342783601124389629706611057874583100 : Int) * 4432899413973291416518609 * 39896094725759622748667481 := rfl
  have hBridge23 : ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH4) = N3.frac (38881001497342783601124389629706611057874583100) (176855374929642754210864711747396509889706789653929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176855374929642754210864711747396509889706789653929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1237987624507499279476052982231775569227947527577503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176855374929642754210864711747396509889706789653929 + (38881001497342783601124389629706611057874583100 : Int) * 7) * (1237987624507499279476052982231775569227947527577503 : Int) = (177127541940124153696072582474804456167111911735629 : Int) * 7 * 176855374929642754210864711747396509889706789653929 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH4)) = N3.frac (177127541940124153696072582474804456167111911735629) (1237987624507499279476052982231775569227947527577503) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1237987624507499279476052982231775569227947527577503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1237987624507499279476052982231775569227947527577503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177127541940124153696072582474804456167111911735629 : Int) * 1237987624507499279476052982231775569227947527577503 = (177127541940124153696072582474804456167111911735629 : Int) * 1237987624507499279476052982231775569227947527577503 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH4)) = q11EdgeS004G010082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P01LogY ^ 2) 3 2 q11EdgeS004G010082P01LogH4 q11EdgeS004G010082P01LogH3 q11EdgeS004G010082P01LogH4_exact hBridge32
theorem q11EdgeS004G010082P01LogH2_exact : hsum (q11EdgeS004G010082P01LogY ^ 2) 2 4 = q11EdgeS004G010082P01LogH2 := by
  have hBridge1 : q11EdgeS004G010082P01LogY = N3.frac (-93578073655) (2105445181897) := rfl
  have hInt2 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93578073655 : Int) * (-93578073655 : Int) * (4432899413973291416518609 : Int) = (8756855868980605059025 : Int) * 2105445181897 * 2105445181897 := rfl
  have hBridge6 : (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) = N3.frac (8756855868980605059025) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P01LogY ^ 2) = (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) := pow_two q11EdgeS004G010082P01LogY
  have hBridge8 : (q11EdgeS004G010082P01LogY ^ 2) = N3.frac (8756855868980605059025) (4432899413973291416518609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P01LogH2 = N3.frac (5495630016961463121095035691246321243729433065909477956151043929272391761952) (27439373075927403493883650063952871948877467516117141663885412919718446266635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P01LogH3 = N3.frac (177127541940124153696072582474804456167111911735629) (1237987624507499279476052982231775569227947527577503) := rfl
  have hInt19 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1237987624507499279476052982231775569227947527577503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5487874615185480698776730012790574389775493503223428332777082583943689253327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8756855868980605059025 : Int) * (177127541940124153696072582474804456167111911735629 : Int) * (5487874615185480698776730012790574389775493503223428332777082583943689253327 : Int) = (1551080355196484463661135691149370790787912537209924674792269065740501725 : Int) * 4432899413973291416518609 * 1237987624507499279476052982231775569227947527577503 := rfl
  have hBridge23 : ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH3) = N3.frac (1551080355196484463661135691149370790787912537209924674792269065740501725) (5487874615185480698776730012790574389775493503223428332777082583943689253327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5487874615185480698776730012790574389775493503223428332777082583943689253327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27439373075927403493883650063952871948877467516117141663885412919718446266635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5487874615185480698776730012790574389775493503223428332777082583943689253327 + (1551080355196484463661135691149370790787912537209924674792269065740501725 : Int) * 5) * (27439373075927403493883650063952871948877467516117141663885412919718446266635 : Int) = (5495630016961463121095035691246321243729433065909477956151043929272391761952 : Int) * 5 * 5487874615185480698776730012790574389775493503223428332777082583943689253327 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH3)) = N3.frac (5495630016961463121095035691246321243729433065909477956151043929272391761952) (27439373075927403493883650063952871948877467516117141663885412919718446266635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27439373075927403493883650063952871948877467516117141663885412919718446266635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27439373075927403493883650063952871948877467516117141663885412919718446266635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5495630016961463121095035691246321243729433065909477956151043929272391761952 : Int) * 27439373075927403493883650063952871948877467516117141663885412919718446266635 = (5495630016961463121095035691246321243729433065909477956151043929272391761952 : Int) * 27439373075927403493883650063952871948877467516117141663885412919718446266635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH3)) = q11EdgeS004G010082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P01LogY ^ 2) 2 3 q11EdgeS004G010082P01LogH3 q11EdgeS004G010082P01LogH2 q11EdgeS004G010082P01LogH3_exact hBridge32
theorem q11EdgeS004G010082P01LogH1_exact : hsum (q11EdgeS004G010082P01LogY ^ 2) 1 5 = q11EdgeS004G010082P01LogH1 := by
  have hBridge1 : q11EdgeS004G010082P01LogY = N3.frac (-93578073655) (2105445181897) := rfl
  have hInt2 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93578073655 : Int) * (-93578073655 : Int) * (4432899413973291416518609 : Int) = (8756855868980605059025 : Int) * 2105445181897 * 2105445181897 := rfl
  have hBridge6 : (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) = N3.frac (8756855868980605059025) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P01LogY ^ 2) = (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) := pow_two q11EdgeS004G010082P01LogY
  have hBridge8 : (q11EdgeS004G010082P01LogY ^ 2) = N3.frac (8756855868980605059025) (4432899413973291416518609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P01LogH1 = N3.frac (8118690276531761505298660766374254203882361440501869494908408800818850690591807682550697333278730741) (24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P01LogH2 = N3.frac (5495630016961463121095035691246321243729433065909477956151043929272391761952) (27439373075927403493883650063952871948877467516117141663885412919718446266635) := rfl
  have hInt19 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27439373075927403493883650063952871948877467516117141663885412919718446266635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8756855868980605059025 : Int) * (5495630016961463121095035691246321243729433065909477956151043929272391761952 : Int) * (24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143 : Int) = (9624887993554994091797743034714308522642844933308810983972773214574630313024750396673572941843360 : Int) * 4432899413973291416518609 * 27439373075927403493883650063952871948877467516117141663885412919718446266635 := rfl
  have hBridge23 : ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH2) = N3.frac (9624887993554994091797743034714308522642844933308810983972773214574630313024750396673572941843360) (24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143 + (9624887993554994091797743034714308522642844933308810983972773214574630313024750396673572941843360 : Int) * 3) * (24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143 : Int) = (8118690276531761505298660766374254203882361440501869494908408800818850690591807682550697333278730741 : Int) * 3 * 24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH2)) = N3.frac (8118690276531761505298660766374254203882361440501869494908408800818850690591807682550697333278730741) (24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8118690276531761505298660766374254203882361440501869494908408800818850690591807682550697333278730741 : Int) * 24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143 = (8118690276531761505298660766374254203882361440501869494908408800818850690591807682550697333278730741 : Int) * 24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH2)) = q11EdgeS004G010082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P01LogY ^ 2) 1 4 q11EdgeS004G010082P01LogH2 q11EdgeS004G010082P01LogH1 q11EdgeS004G010082P01LogH2_exact hBridge32
theorem q11EdgeS004G010082P01LogH0_exact : hsum (q11EdgeS004G010082P01LogY ^ 2) 0 6 = q11EdgeS004G010082P01LogH0 := by
  have hBridge1 : q11EdgeS004G010082P01LogY = N3.frac (-93578073655) (2105445181897) := rfl
  have hInt2 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-93578073655 : Int) * (-93578073655 : Int) * (4432899413973291416518609 : Int) = (8756855868980605059025 : Int) * 2105445181897 * 2105445181897 := rfl
  have hBridge6 : (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) = N3.frac (8756855868980605059025) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P01LogY ^ 2) = (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) := pow_two q11EdgeS004G010082P01LogY
  have hBridge8 : (q11EdgeS004G010082P01LogY ^ 2) = N3.frac (8756855868980605059025) (4432899413973291416518609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P01LogH0 = N3.frac (107911107826762831857946044697819586451014974338506708677751703787664687732836575285557816249505288300808194190274778358306612) (107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P01LogH1 = N3.frac (8118690276531761505298660766374254203882361440501869494908408800818850690591807682550697333278730741) (24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143) := rfl
  have hInt19 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8756855868980605059025 : Int) * (8118690276531761505298660766374254203882361440501869494908408800818850690591807682550697333278730741 : Int) * (107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087 : Int) = (71094200596482927183875212187756381100454802440794146175978615491670903024020522047451996735142879989972538043055386987525 : Int) * 4432899413973291416518609 * 24327196165614619533620589070018619686079155786705682051773308082812828180836348796462071281010662143 := rfl
  have hBridge23 : ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH1) = N3.frac (71094200596482927183875212187756381100454802440794146175978615491670903024020522047451996735142879989972538043055386987525) (107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087 + (71094200596482927183875212187756381100454802440794146175978615491670903024020522047451996735142879989972538043055386987525 : Int) * 1) * (107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087 : Int) = (107911107826762831857946044697819586451014974338506708677751703787664687732836575285557816249505288300808194190274778358306612 : Int) * 1 * 107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH1)) = N3.frac (107911107826762831857946044697819586451014974338506708677751703787664687732836575285557816249505288300808194190274778358306612) (107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (107911107826762831857946044697819586451014974338506708677751703787664687732836575285557816249505288300808194190274778358306612 : Int) * 107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087 = (107911107826762831857946044697819586451014974338506708677751703787664687732836575285557816249505288300808194190274778358306612 : Int) * 107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P01LogY ^ 2) * q11EdgeS004G010082P01LogH1)) = q11EdgeS004G010082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P01LogY ^ 2) 0 5 q11EdgeS004G010082P01LogH1 q11EdgeS004G010082P01LogH0 q11EdgeS004G010082P01LogH1_exact hBridge32
theorem q11EdgeS004G010082P01LogP0_exact : (q11EdgeS004G010082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P01LogP0 := by
  have hBridge1 : q11EdgeS004G010082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082P01LogP1_exact : (q11EdgeS004G010082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P01LogP1 := by
  have hBridge1 : q11EdgeS004G010082P01LogP1 = N3.frac (8756855868980605059025) (4432899413973291416518609) := rfl
  have hBridge2 : q11EdgeS004G010082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P01LogY = N3.frac (-93578073655) (2105445181897) := rfl
  have hInt4 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93578073655 : Int) * (-93578073655 : Int) * (4432899413973291416518609 : Int) = (8756855868980605059025 : Int) * 2105445181897 * 2105445181897 := rfl
  have hBridge8 : (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) = N3.frac (8756855868980605059025) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P01LogY ^ 2) = (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) := pow_two q11EdgeS004G010082P01LogY
  have hBridge10 : (q11EdgeS004G010082P01LogY ^ 2) = N3.frac (8756855868980605059025) (4432899413973291416518609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8756855868980605059025 : Int) * (4432899413973291416518609 : Int) = (8756855868980605059025 : Int) * 1 * 4432899413973291416518609 := rfl
  have hBridge15 : (q11EdgeS004G010082P01LogP0 * (q11EdgeS004G010082P01LogY ^ 2)) = N3.frac (8756855868980605059025) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8756855868980605059025 : Int) * 4432899413973291416518609 = (8756855868980605059025 : Int) * 4432899413973291416518609 := rfl
  have hBridge19 : (q11EdgeS004G010082P01LogP0 * (q11EdgeS004G010082P01LogY ^ 2)) = q11EdgeS004G010082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P01LogY ^ 2) 0 q11EdgeS004G010082P01LogP0 q11EdgeS004G010082P01LogP1 q11EdgeS004G010082P01LogP0_exact hBridge19
theorem q11EdgeS004G010082P01LogP2_exact : (q11EdgeS004G010082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P01LogP2 := by
  have hBridge1 : q11EdgeS004G010082P01LogP2 = N3.frac (76682524710100067755588701499185423733950625) (19650597214404750467873856860821834432189643294881) := rfl
  have hBridge2 : q11EdgeS004G010082P01LogP1 = N3.frac (8756855868980605059025) (4432899413973291416518609) := rfl
  have hBridge3 : q11EdgeS004G010082P01LogY = N3.frac (-93578073655) (2105445181897) := rfl
  have hInt4 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93578073655 : Int) * (-93578073655 : Int) * (4432899413973291416518609 : Int) = (8756855868980605059025 : Int) * 2105445181897 * 2105445181897 := rfl
  have hBridge8 : (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) = N3.frac (8756855868980605059025) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P01LogY ^ 2) = (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) := pow_two q11EdgeS004G010082P01LogY
  have hBridge10 : (q11EdgeS004G010082P01LogY ^ 2) = N3.frac (8756855868980605059025) (4432899413973291416518609) := hBridge9.trans hBridge8
  have hInt11 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19650597214404750467873856860821834432189643294881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8756855868980605059025 : Int) * (8756855868980605059025 : Int) * (19650597214404750467873856860821834432189643294881 : Int) = (76682524710100067755588701499185423733950625 : Int) * 4432899413973291416518609 * 4432899413973291416518609 := rfl
  have hBridge15 : (q11EdgeS004G010082P01LogP1 * (q11EdgeS004G010082P01LogY ^ 2)) = N3.frac (76682524710100067755588701499185423733950625) (19650597214404750467873856860821834432189643294881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19650597214404750467873856860821834432189643294881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19650597214404750467873856860821834432189643294881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76682524710100067755588701499185423733950625 : Int) * 19650597214404750467873856860821834432189643294881 = (76682524710100067755588701499185423733950625 : Int) * 19650597214404750467873856860821834432189643294881 := rfl
  have hBridge19 : (q11EdgeS004G010082P01LogP1 * (q11EdgeS004G010082P01LogY ^ 2)) = q11EdgeS004G010082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P01LogY ^ 2) 1 q11EdgeS004G010082P01LogP1 q11EdgeS004G010082P01LogP2 q11EdgeS004G010082P01LogP1_exact hBridge19
theorem q11EdgeS004G010082P01LogP3_exact : (q11EdgeS004G010082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P01LogP3 := by
  have hBridge1 : q11EdgeS004G010082P01LogP3 = N3.frac (671497816555890048862258208472767832951943829783567788524560640625) (87109120875960011091694127187151974440880849257514735440906072761010940529) := rfl
  have hBridge2 : q11EdgeS004G010082P01LogP2 = N3.frac (76682524710100067755588701499185423733950625) (19650597214404750467873856860821834432189643294881) := rfl
  have hBridge3 : q11EdgeS004G010082P01LogY = N3.frac (-93578073655) (2105445181897) := rfl
  have hInt4 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93578073655 : Int) * (-93578073655 : Int) * (4432899413973291416518609 : Int) = (8756855868980605059025 : Int) * 2105445181897 * 2105445181897 := rfl
  have hBridge8 : (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) = N3.frac (8756855868980605059025) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P01LogY ^ 2) = (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) := pow_two q11EdgeS004G010082P01LogY
  have hBridge10 : (q11EdgeS004G010082P01LogY ^ 2) = N3.frac (8756855868980605059025) (4432899413973291416518609) := hBridge9.trans hBridge8
  have hInt11 : (19650597214404750467873856860821834432189643294881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87109120875960011091694127187151974440880849257514735440906072761010940529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76682524710100067755588701499185423733950625 : Int) * (8756855868980605059025 : Int) * (87109120875960011091694127187151974440880849257514735440906072761010940529 : Int) = (671497816555890048862258208472767832951943829783567788524560640625 : Int) * 19650597214404750467873856860821834432189643294881 * 4432899413973291416518609 := rfl
  have hBridge15 : (q11EdgeS004G010082P01LogP2 * (q11EdgeS004G010082P01LogY ^ 2)) = N3.frac (671497816555890048862258208472767832951943829783567788524560640625) (87109120875960011091694127187151974440880849257514735440906072761010940529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87109120875960011091694127187151974440880849257514735440906072761010940529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87109120875960011091694127187151974440880849257514735440906072761010940529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (671497816555890048862258208472767832951943829783567788524560640625 : Int) * 87109120875960011091694127187151974440880849257514735440906072761010940529 = (671497816555890048862258208472767832951943829783567788524560640625 : Int) * 87109120875960011091694127187151974440880849257514735440906072761010940529 := rfl
  have hBridge19 : (q11EdgeS004G010082P01LogP2 * (q11EdgeS004G010082P01LogY ^ 2)) = q11EdgeS004G010082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P01LogY ^ 2) 2 q11EdgeS004G010082P01LogP2 q11EdgeS004G010082P01LogP3 q11EdgeS004G010082P01LogP2_exact hBridge19
theorem q11EdgeS004G010082P01LogP4_exact : (q11EdgeS004G010082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P01LogP4 := by
  have hBridge1 : q11EdgeS004G010082P01LogP4 = N3.frac (5880209595915107480381219700171909160801102343783590978110481952220085942162269937890625) (386145970882771738628898239206644756921891361693740984948782667981156002870418234864477321920804161) := rfl
  have hBridge2 : q11EdgeS004G010082P01LogP3 = N3.frac (671497816555890048862258208472767832951943829783567788524560640625) (87109120875960011091694127187151974440880849257514735440906072761010940529) := rfl
  have hBridge3 : q11EdgeS004G010082P01LogY = N3.frac (-93578073655) (2105445181897) := rfl
  have hInt4 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93578073655 : Int) * (-93578073655 : Int) * (4432899413973291416518609 : Int) = (8756855868980605059025 : Int) * 2105445181897 * 2105445181897 := rfl
  have hBridge8 : (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) = N3.frac (8756855868980605059025) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P01LogY ^ 2) = (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) := pow_two q11EdgeS004G010082P01LogY
  have hBridge10 : (q11EdgeS004G010082P01LogY ^ 2) = N3.frac (8756855868980605059025) (4432899413973291416518609) := hBridge9.trans hBridge8
  have hInt11 : (87109120875960011091694127187151974440880849257514735440906072761010940529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (386145970882771738628898239206644756921891361693740984948782667981156002870418234864477321920804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (671497816555890048862258208472767832951943829783567788524560640625 : Int) * (8756855868980605059025 : Int) * (386145970882771738628898239206644756921891361693740984948782667981156002870418234864477321920804161 : Int) = (5880209595915107480381219700171909160801102343783590978110481952220085942162269937890625 : Int) * 87109120875960011091694127187151974440880849257514735440906072761010940529 * 4432899413973291416518609 := rfl
  have hBridge15 : (q11EdgeS004G010082P01LogP3 * (q11EdgeS004G010082P01LogY ^ 2)) = N3.frac (5880209595915107480381219700171909160801102343783590978110481952220085942162269937890625) (386145970882771738628898239206644756921891361693740984948782667981156002870418234864477321920804161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (386145970882771738628898239206644756921891361693740984948782667981156002870418234864477321920804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (386145970882771738628898239206644756921891361693740984948782667981156002870418234864477321920804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5880209595915107480381219700171909160801102343783590978110481952220085942162269937890625 : Int) * 386145970882771738628898239206644756921891361693740984948782667981156002870418234864477321920804161 = (5880209595915107480381219700171909160801102343783590978110481952220085942162269937890625 : Int) * 386145970882771738628898239206644756921891361693740984948782667981156002870418234864477321920804161 := rfl
  have hBridge19 : (q11EdgeS004G010082P01LogP3 * (q11EdgeS004G010082P01LogY ^ 2)) = q11EdgeS004G010082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P01LogY ^ 2) 3 q11EdgeS004G010082P01LogP3 q11EdgeS004G010082P01LogP4 q11EdgeS004G010082P01LogP3_exact hBridge19
theorem q11EdgeS004G010082P01LogP5_exact : (q11EdgeS004G010082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P01LogP5 := by
  have hBridge1 : q11EdgeS004G010082P01LogP5 = N3.frac (51492147910825281047308683978136028317112656425304195158889607508523041847815956718922120522010719412119140625) (1711746248034386490964478880724314763014516183112157373517075002732905029044643726404926416710637228901876534162408301132049) := rfl
  have hBridge2 : q11EdgeS004G010082P01LogP4 = N3.frac (5880209595915107480381219700171909160801102343783590978110481952220085942162269937890625) (386145970882771738628898239206644756921891361693740984948782667981156002870418234864477321920804161) := rfl
  have hBridge3 : q11EdgeS004G010082P01LogY = N3.frac (-93578073655) (2105445181897) := rfl
  have hInt4 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93578073655 : Int) * (-93578073655 : Int) * (4432899413973291416518609 : Int) = (8756855868980605059025 : Int) * 2105445181897 * 2105445181897 := rfl
  have hBridge8 : (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) = N3.frac (8756855868980605059025) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P01LogY ^ 2) = (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) := pow_two q11EdgeS004G010082P01LogY
  have hBridge10 : (q11EdgeS004G010082P01LogY ^ 2) = N3.frac (8756855868980605059025) (4432899413973291416518609) := hBridge9.trans hBridge8
  have hInt11 : (386145970882771738628898239206644756921891361693740984948782667981156002870418234864477321920804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1711746248034386490964478880724314763014516183112157373517075002732905029044643726404926416710637228901876534162408301132049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5880209595915107480381219700171909160801102343783590978110481952220085942162269937890625 : Int) * (8756855868980605059025 : Int) * (1711746248034386490964478880724314763014516183112157373517075002732905029044643726404926416710637228901876534162408301132049 : Int) = (51492147910825281047308683978136028317112656425304195158889607508523041847815956718922120522010719412119140625 : Int) * 386145970882771738628898239206644756921891361693740984948782667981156002870418234864477321920804161 * 4432899413973291416518609 := rfl
  have hBridge15 : (q11EdgeS004G010082P01LogP4 * (q11EdgeS004G010082P01LogY ^ 2)) = N3.frac (51492147910825281047308683978136028317112656425304195158889607508523041847815956718922120522010719412119140625) (1711746248034386490964478880724314763014516183112157373517075002732905029044643726404926416710637228901876534162408301132049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1711746248034386490964478880724314763014516183112157373517075002732905029044643726404926416710637228901876534162408301132049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1711746248034386490964478880724314763014516183112157373517075002732905029044643726404926416710637228901876534162408301132049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51492147910825281047308683978136028317112656425304195158889607508523041847815956718922120522010719412119140625 : Int) * 1711746248034386490964478880724314763014516183112157373517075002732905029044643726404926416710637228901876534162408301132049 = (51492147910825281047308683978136028317112656425304195158889607508523041847815956718922120522010719412119140625 : Int) * 1711746248034386490964478880724314763014516183112157373517075002732905029044643726404926416710637228901876534162408301132049 := rfl
  have hBridge19 : (q11EdgeS004G010082P01LogP4 * (q11EdgeS004G010082P01LogY ^ 2)) = q11EdgeS004G010082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P01LogY ^ 2) 4 q11EdgeS004G010082P01LogP4 q11EdgeS004G010082P01LogP5 q11EdgeS004G010082P01LogP4_exact hBridge19
theorem q11EdgeS004G010082P01LogP6_exact : (q11EdgeS004G010082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P01LogP6 := by
  have hBridge1 : q11EdgeS004G010082P01LogP6 = N3.frac (450909317639327763803293090059156409140697282092374272933649617672589921842611044219877309033868262771781492217952240692910400390625) (7587998939782612210081370488642665927009143747774541973575805685184555751947178881179222476840758222658309777711124604390263284471635780833174799841) := rfl
  have hBridge2 : q11EdgeS004G010082P01LogP5 = N3.frac (51492147910825281047308683978136028317112656425304195158889607508523041847815956718922120522010719412119140625) (1711746248034386490964478880724314763014516183112157373517075002732905029044643726404926416710637228901876534162408301132049) := rfl
  have hBridge3 : q11EdgeS004G010082P01LogY = N3.frac (-93578073655) (2105445181897) := rfl
  have hInt4 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-93578073655 : Int) * (-93578073655 : Int) * (4432899413973291416518609 : Int) = (8756855868980605059025 : Int) * 2105445181897 * 2105445181897 := rfl
  have hBridge8 : (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) = N3.frac (8756855868980605059025) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P01LogY ^ 2) = (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) := pow_two q11EdgeS004G010082P01LogY
  have hBridge10 : (q11EdgeS004G010082P01LogY ^ 2) = N3.frac (8756855868980605059025) (4432899413973291416518609) := hBridge9.trans hBridge8
  have hInt11 : (1711746248034386490964478880724314763014516183112157373517075002732905029044643726404926416710637228901876534162408301132049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7587998939782612210081370488642665927009143747774541973575805685184555751947178881179222476840758222658309777711124604390263284471635780833174799841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51492147910825281047308683978136028317112656425304195158889607508523041847815956718922120522010719412119140625 : Int) * (8756855868980605059025 : Int) * (7587998939782612210081370488642665927009143747774541973575805685184555751947178881179222476840758222658309777711124604390263284471635780833174799841 : Int) = (450909317639327763803293090059156409140697282092374272933649617672589921842611044219877309033868262771781492217952240692910400390625 : Int) * 1711746248034386490964478880724314763014516183112157373517075002732905029044643726404926416710637228901876534162408301132049 * 4432899413973291416518609 := rfl
  have hBridge15 : (q11EdgeS004G010082P01LogP5 * (q11EdgeS004G010082P01LogY ^ 2)) = N3.frac (450909317639327763803293090059156409140697282092374272933649617672589921842611044219877309033868262771781492217952240692910400390625) (7587998939782612210081370488642665927009143747774541973575805685184555751947178881179222476840758222658309777711124604390263284471635780833174799841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7587998939782612210081370488642665927009143747774541973575805685184555751947178881179222476840758222658309777711124604390263284471635780833174799841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7587998939782612210081370488642665927009143747774541973575805685184555751947178881179222476840758222658309777711124604390263284471635780833174799841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (450909317639327763803293090059156409140697282092374272933649617672589921842611044219877309033868262771781492217952240692910400390625 : Int) * 7587998939782612210081370488642665927009143747774541973575805685184555751947178881179222476840758222658309777711124604390263284471635780833174799841 = (450909317639327763803293090059156409140697282092374272933649617672589921842611044219877309033868262771781492217952240692910400390625 : Int) * 7587998939782612210081370488642665927009143747774541973575805685184555751947178881179222476840758222658309777711124604390263284471635780833174799841 := rfl
  have hBridge19 : (q11EdgeS004G010082P01LogP5 * (q11EdgeS004G010082P01LogY ^ 2)) = q11EdgeS004G010082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P01LogY ^ 2) 5 q11EdgeS004G010082P01LogP5 q11EdgeS004G010082P01LogP6 q11EdgeS004G010082P01LogP5_exact hBridge19
def q11EdgeS004G010082P01LogPositive : QI := ⟨((1426445115113 : Rat) / 1099511627776), ((1426445115115 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G010082P01LogPositive_exact : logPos q11EdgeS004G010082P01LogArgument q11EdgeS004G010082P01LogK = q11EdgeS004G010082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082P01LogArgument q11EdgeS004G010082P01LogK q11EdgeS004G010082P01LogDown q11EdgeS004G010082P01LogUp q11EdgeS004G010082P01LogY q11EdgeS004G010082P01LogH0 q11EdgeS004G010082P01LogP6 q11EdgeS004G010082P01LogPositive
    q11EdgeS004G010082P01LogDown_exact q11EdgeS004G010082P01LogUp_exact q11EdgeS004G010082P01LogY_exact q11EdgeS004G010082P01LogH0_exact q11EdgeS004G010082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P01LogDown = N3.frac (1005933554121) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082P01LogUp = N3.frac (502966777061) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G010082P01LogY = N3.frac (-93578073655) (2105445181897) := rfl
  have hBridge7 : q11EdgeS004G010082P01LogH0 = N3.frac (107911107826762831857946044697819586451014974338506708677751703787664687732836575285557816249505288300808194190274778358306612) (107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087) := rfl
  have hBridge8 : q11EdgeS004G010082P01LogP6 = N3.frac (450909317639327763803293090059156409140697282092374272933649617672589921842611044219877309033868262771781492217952240692910400390625) (7587998939782612210081370488642665927009143747774541973575805685184555751947178881179222476840758222658309777711124604390263284471635780833174799841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1005933554121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005933554120 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2105445181897 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2105445181896 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-93578073655 : Int) * 1 < (0 : Int) * 2105445181897 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93578073654 rfl
  have hBridge16 : q11EdgeS004G010082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G010082P01LogY) = N3.frac (93578073655) (2105445181897) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-93578073655) (2105445181897))
  have hInt18 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (227051237104918767083308927391522451389524169811853659472715108235155499061999936656473352682418365311665762297155083847342628442742968039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-93578073655 : Int) * (107911107826762831857946044697819586451014974338506708677751703787664687732836575285557816249505288300808194190274778358306612 : Int) * (227051237104918767083308927391522451389524169811853659472715108235155499061999936656473352682418365311665762297155083847342628442742968039 : Int) = (-10098113596405459259819255467748483478814719318156715687358276596843828629105956004149881986757161725925038991965076293902416118809506860 : Int) * 2105445181897 * 107840013626166348930762169485631830069914519536065914531575725172173016829812554763510364252770145420818221652231722971319087 := rfl
  have hBridge22 : (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogH0) = N3.frac (-10098113596405459259819255467748483478814719318156715687358276596843828629105956004149881986757161725925038991965076293902416118809506860) (227051237104918767083308927391522451389524169811853659472715108235155499061999936656473352682418365311665762297155083847342628442742968039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (227051237104918767083308927391522451389524169811853659472715108235155499061999936656473352682418365311665762297155083847342628442742968039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (227051237104918767083308927391522451389524169811853659472715108235155499061999936656473352682418365311665762297155083847342628442742968039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10098113596405459259819255467748483478814719318156715687358276596843828629105956004149881986757161725925038991965076293902416118809506860 : Int) * (227051237104918767083308927391522451389524169811853659472715108235155499061999936656473352682418365311665762297155083847342628442742968039 : Int) = (-20196227192810918519638510935496966957629438636313431374716553193687657258211912008299763973514323451850077983930152587804832237619013720 : Int) * 1 * 227051237104918767083308927391522451389524169811853659472715108235155499061999936656473352682418365311665762297155083847342628442742968039 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogH0)) = N3.frac (-20196227192810918519638510935496966957629438636313431374716553193687657258211912008299763973514323451850077983930152587804832237619013720) (227051237104918767083308927391522451389524169811853659472715108235155499061999936656473352682418365311665762297155083847342628442742968039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7587998939782612210081370488642665927009143747774541973575805685184555751947178881179222476840758222658309777711124604390263284471635780833174799841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15976115808004845114292584265631305535326770783215390814501173568361723703173565651420385017609021066008223456811572379010890045750103852113437342663230811678377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93578073655 : Int) * (450909317639327763803293090059156409140697282092374272933649617672589921842611044219877309033868262771781492217952240692910400390625 : Int) * (15976115808004845114292584265631305535326770783215390814501173568361723703173565651420385017609021066008223456811572379010890045750103852113437342663230811678377 : Int) = (42195225337778804205871003713108286761733485521698512226412136850528209380798549613524140839834521183224662934337344092833457684069447021484375 : Int) * 2105445181897 * 7587998939782612210081370488642665927009143747774541973575805685184555751947178881179222476840758222658309777711124604390263284471635780833174799841 := rfl
  have hBridge32 : ((-q11EdgeS004G010082P01LogY) * q11EdgeS004G010082P01LogP6) = N3.frac (42195225337778804205871003713108286761733485521698512226412136850528209380798549613524140839834521183224662934337344092833457684069447021484375) (15976115808004845114292584265631305535326770783215390814501173568361723703173565651420385017609021066008223456811572379010890045750103852113437342663230811678377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2105445181897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-93578073655 : Int) * (-93578073655 : Int) * (4432899413973291416518609 : Int) = (8756855868980605059025 : Int) * 2105445181897 * 2105445181897 := rfl
  have hBridge37 : (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) = N3.frac (8756855868980605059025) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G010082P01LogY ^ 2) = (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogY) := pow_two q11EdgeS004G010082P01LogY
  have hBridge39 : (q11EdgeS004G010082P01LogY ^ 2) = N3.frac (8756855868980605059025) (4432899413973291416518609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4432899413973291416518609 - (8756855868980605059025 : Int) * 1) * (4432899413973291416518609 : Int) = (4424142558104310811459584 : Int) * 1 * 4432899413973291416518609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G010082P01LogY ^ 2)) = N3.frac (4424142558104310811459584) (4432899413973291416518609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15976115808004845114292584265631305535326770783215390814501173568361723703173565651420385017609021066008223456811572379010890045750103852113437342663230811678377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4432899413973291416518609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15944556205493709958277349866212277000568974389677705160283460299118339884047510309152708624614699857819875671373116415946555003009293063161984196395631013527552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4424142558104310811459584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (42195225337778804205871003713108286761733485521698512226412136850528209380798549613524140839834521183224662934337344092833457684069447021484375 : Int) * 4432899413973291416518609 * (15944556205493709958277349866212277000568974389677705160283460299118339884047510309152708624614699857819875671373116415946555003009293063161984196395631013527552 : Int) = (42195225337778804205871003713108286761733485521698512226412136850528209380798549613524140839834521183224662934337344092833457684069447021484375 : Int) * 15976115808004845114292584265631305535326770783215390814501173568361723703173565651420385017609021066008223456811572379010890045750103852113437342663230811678377 * (4424142558104310811459584 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G010082P01LogY) * q11EdgeS004G010082P01LogP6) / ((1 : Rat) - (q11EdgeS004G010082P01LogY ^ 2))) = N3.frac (42195225337778804205871003713108286761733485521698512226412136850528209380798549613524140839834521183224662934337344092833457684069447021484375) (15944556205493709958277349866212277000568974389677705160283460299118339884047510309152708624614699857819875671373116415946555003009293063161984196395631013527552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15944556205493709958277349866212277000568974389677705160283460299118339884047510309152708624614699857819875671373116415946555003009293063161984196395631013527552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7972278102746854979138674933106138500284487194838852580141730149559169942023755154576354312307349928909937835686558207973277501504646531580992098197815506763776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (42195225337778804205871003713108286761733485521698512226412136850528209380798549613524140839834521183224662934337344092833457684069447021484375 : Int) * (7972278102746854979138674933106138500284487194838852580141730149559169942023755154576354312307349928909937835686558207973277501504646531580992098197815506763776 : Int) = (42195225337778804205871003713108286761733485521698512226412136850528209380798549613524140839834521183224662934337344092833457684069447021484375 : Int) * 1 * 15944556205493709958277349866212277000568974389677705160283460299118339884047510309152708624614699857819875671373116415946555003009293063161984196395631013527552 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G010082P01LogY) * q11EdgeS004G010082P01LogP6) / ((1 : Rat) - (q11EdgeS004G010082P01LogY ^ 2)))) = N3.frac (42195225337778804205871003713108286761733485521698512226412136850528209380798549613524140839834521183224662934337344092833457684069447021484375) (7972278102746854979138674933106138500284487194838852580141730149559169942023755154576354312307349928909937835686558207973277501504646531580992098197815506763776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G010082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G010082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G010082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G010082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((502966777061 : Int) * 1099511627776 - (1005933554121 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G010082P01LogUp - q11EdgeS004G010082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1005933554121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1005933554121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1005933554121 : Int) = (1 : Int) * 1099511627776 * (1005933554121 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G010082P01LogUp - q11EdgeS004G010082P01LogDown) / q11EdgeS004G010082P01LogDown) = N3.frac (1) (1005933554121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (227051237104918767083308927391522451389524169811853659472715108235155499061999936656473352682418365311665762297155083847342628442742968039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7972278102746854979138674933106138500284487194838852580141730149559169942023755154576354312307349928909937835686558207973277501504646531580992098197815506763776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20196227192810918519638510935496966957629438636313431374716553193687657258211912008299763973514323451850077983930152587804832237619013720 : Int) * 7972278102746854979138674933106138500284487194838852580141730149559169942023755154576354312307349928909937835686558207973277501504646531580992098197815506763776 - (42195225337778804205871003713108286761733485521698512226412136850528209380798549613524140839834521183224662934337344092833457684069447021484375 : Int) * 227051237104918767083308927391522451389524169811853659472715108235155499061999936656473352682418365311665762297155083847342628442742968039) * (167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296 : Int) = (-14891831372809724405550951787371513336059708806229639232366479984732987094496348342881081037000267498259573331476050860610130875160038148832040666999591404753955 : Int) * 227051237104918767083308927391522451389524169811853659472715108235155499061999936656473352682418365311665762297155083847342628442742968039 * 7972278102746854979138674933106138500284487194838852580141730149559169942023755154576354312307349928909937835686558207973277501504646531580992098197815506763776 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P01LogY) * q11EdgeS004G010082P01LogP6) / ((1 : Rat) - (q11EdgeS004G010082P01LogY ^ 2))))) = N3.frac (-14891831372809724405550951787371513336059708806229639232366479984732987094496348342881081037000267498259573331476050860610130875160038148832040666999591404753955) (167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G010082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (79831047133295037537532889173140005352961650415237381068695227213259968177079609988261909751155065778307292246540890868873037114905155736542145758702338048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-14891831372809724405550951787371513336059708806229639232366479984732987094496348342881081037000267498259573331476050860610130875160038148832040666999591404753955 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296) * (79831047133295037537532889173140005352961650415237381068695227213259968177079609988261909751155065778307292246540890868873037114905155736542145758702338048000000000000000000000 : Int) = (103568351930932388822634003304275229877780595320728292496700800393232983164575683461308988044694648776437570919756288017494897495910776595200673350626283022702803481826846486657 : Int) * 167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P01LogY) * q11EdgeS004G010082P01LogP6) / ((1 : Rat) - (q11EdgeS004G010082P01LogY ^ 2))))) + ((q11EdgeS004G010082P01LogK : Rat) * L2.lo)) = N3.frac (103568351930932388822634003304275229877780595320728292496700800393232983164575683461308988044694648776437570919756288017494897495910776595200673350626283022702803481826846486657) (79831047133295037537532889173140005352961650415237381068695227213259968177079609988261909751155065778307292246540890868873037114905155736542145758702338048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (227051237104918767083308927391522451389524169811853659472715108235155499061999936656473352682418365311665762297155083847342628442742968039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7972278102746854979138674933106138500284487194838852580141730149559169942023755154576354312307349928909937835686558207973277501504646531580992098197815506763776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20196227192810918519638510935496966957629438636313431374716553193687657258211912008299763973514323451850077983930152587804832237619013720 : Int) * 7972278102746854979138674933106138500284487194838852580141730149559169942023755154576354312307349928909937835686558207973277501504646531580992098197815506763776 + (42195225337778804205871003713108286761733485521698512226412136850528209380798549613524140839834521183224662934337344092833457684069447021484375 : Int) * 227051237104918767083308927391522451389524169811853659472715108235155499061999936656473352682418365311665762297155083847342628442742968039) * (167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296 : Int) = (-14891831372809722633351487600661736689477552855681595239560088073395473585186600620696287043461183730245658058426161165174287632991586249826817936082816502410205 : Int) * 227051237104918767083308927391522451389524169811853659472715108235155499061999936656473352682418365311665762297155083847342628442742968039 * 7972278102746854979138674933106138500284487194838852580141730149559169942023755154576354312307349928909937835686558207973277501504646531580992098197815506763776 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P01LogY) * q11EdgeS004G010082P01LogP6) / ((1 : Rat) - (q11EdgeS004G010082P01LogY ^ 2))))) = N3.frac (-14891831372809722633351487600661736689477552855681595239560088073395473585186600620696287043461183730245658058426161165174287632991586249826817936082816502410205) (167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1005933554121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-14891831372809722633351487600661736689477552855681595239560088073395473585186600620696287043461183730245658058426161165174287632991586249826817936082816502410205 : Int) * 1005933554121 + (1 : Int) * 167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296) * (167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296 : Int) = (-14891831372643292316486298425133723351773202559554831537570803902204308658177304723788195582461738458955382089879450074597359049488315944432768151547524213976029 : Int) * 167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296 * 1005933554121 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P01LogY) * q11EdgeS004G010082P01LogP6) / ((1 : Rat) - (q11EdgeS004G010082P01LogY ^ 2))))) + ((q11EdgeS004G010082P01LogUp - q11EdgeS004G010082P01LogDown) / q11EdgeS004G010082P01LogDown)) = N3.frac (-14891831372643292316486298425133723351773202559554831537570803902204308658177304723788195582461738458955382089879450074597359049488315944432768151547524213976029) (167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G010082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (79831047133295037537532889173140005352961650415237381068695227213259968177079609988261909751155065778307292246540890868873037114905155736542145758702338048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14891831372643292316486298425133723351773202559554831537570803902204308658177304723788195582461738458955382089879450074597359049488315944432768151547524213976029 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296) * (79831047133295037537532889173140005352961650415237381068695227213259968177079609988261909751155065778307292246540890868873037114905155736542145758702338048000000000000000000000 : Int) = (103568351931011749827177064104137689963368254486046431340145445580950378110046968463719099754338740742969514299498676496263717884118478110939232201160370368352678964445325381503 : Int) * 167417840157683954561912173595228908505974231091615904182976333140742568782498858246103440558454348507108694549417722367438827531597577163200834062154125642039296 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P01LogY) * q11EdgeS004G010082P01LogP6) / ((1 : Rat) - (q11EdgeS004G010082P01LogY ^ 2))))) + ((q11EdgeS004G010082P01LogUp - q11EdgeS004G010082P01LogDown) / q11EdgeS004G010082P01LogDown)) + ((q11EdgeS004G010082P01LogK : Rat) * L2.hi)) = N3.frac (103568351931011749827177064104137689963368254486046431340145445580950378110046968463719099754338740742969514299498676496263717884118478110939232201160370368352678964445325381503) (79831047133295037537532889173140005352961650415237381068695227213259968177079609988261909751155065778307292246540890868873037114905155736542145758702338048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (79831047133295037537532889173140005352961650415237381068695227213259968177079609988261909751155065778307292246540890868873037114905155736542145758702338048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1426445115113 : Int) * 79831047133295037537532889173140005352961650415237381068695227213259968177079609988261909751155065778307292246540890868873037114905155736542145758702338048000000000000000000000 ≤ (103568351930932388822634003304275229877780595320728292496700800393232983164575683461308988044694648776437570919756288017494897495910776595200673350626283022702803481826846486657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12735084556702970367854299464314273242543389108933807073352708145972385020162926941931728206847889520324263816128695550317995160321977770187116958833299958076414721104734584832 rfl
  have hInt115 : (103568351930932388822634003304275229877780595320728292496700800393232983164575683461308988044694648776437570919756288017494897495910776595200673350626283022702803481826846486657 : Int) * 1099511627776 < ((1426445115113 : Int)+1) * 79831047133295037537532889173140005352961650415237381068695227213259968177079609988261909751155065778307292246540890868873037114905155736542145758702338048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67095962576592067169678589708825732110418261306303573995342519067287583156916683046330181544307176257983028430412195318555041954583177966355028799869038089923585278895265415167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P01LogY) * q11EdgeS004G010082P01LogP6) / ((1 : Rat) - (q11EdgeS004G010082P01LogY ^ 2))))) + ((q11EdgeS004G010082P01LogK : Rat) * L2.lo))) = N3.frac (1426445115113) 1099511627776 := root129_rdn_cert (1426445115113 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (79831047133295037537532889173140005352961650415237381068695227213259968177079609988261909751155065778307292246540890868873037114905155736542145758702338048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1426445115115 : Int)-1) * 79831047133295037537532889173140005352961650415237381068695227213259968177079609988261909751155065778307292246540890868873037114905155736542145758702338048000000000000000000000 < (103568351931011749827177064104137689963368254486046431340145445580950378110046968463719099754338740742969514299498676496263717884118478110939232201160370368352678964445325381503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20162384710487243972431455911489674286014063348292283302575479298119749309441325946443654198674802703237431406841926115071086794662146632750835590188706375633739170331731427327 rfl
  have hInt119 : (103568351931011749827177064104137689963368254486046431340145445580950378110046968463719099754338740742969514299498676496263717884118478110939232201160370368352678964445325381503 : Int) * 1099511627776 ≤ (1426445115115 : Int) * 79831047133295037537532889173140005352961650415237381068695227213259968177079609988261909751155065778307292246540890868873037114905155736542145758702338048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59668662422807793565101433261650331066947587066945097766119747915140218867638284041818255552480263075069860839698964753801950320243009103791310168513631672366260829668268572672 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P01LogY) * q11EdgeS004G010082P01LogP6) / ((1 : Rat) - (q11EdgeS004G010082P01LogY ^ 2))))) + ((q11EdgeS004G010082P01LogUp - q11EdgeS004G010082P01LogDown) / q11EdgeS004G010082P01LogDown)) + ((q11EdgeS004G010082P01LogK : Rat) * L2.hi))) = N3.frac (1426445115115) 1099511627776 := root129_rup_cert (1426445115115 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G010082P01LogPositive.lo = N3.frac (1426445115113) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G010082P01LogPositive.hi = N3.frac (1426445115115) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1426445115113 : Int) * 1099511627776 = (1426445115113 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P01LogY) * q11EdgeS004G010082P01LogP6) / ((1 : Rat) - (q11EdgeS004G010082P01LogY ^ 2))))) + ((q11EdgeS004G010082P01LogK : Rat) * L2.lo))) = q11EdgeS004G010082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1426445115115 : Int) * 1099511627776 = (1426445115115 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G010082P01LogY * q11EdgeS004G010082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P01LogY) * q11EdgeS004G010082P01LogP6) / ((1 : Rat) - (q11EdgeS004G010082P01LogY ^ 2))))) + ((q11EdgeS004G010082P01LogUp - q11EdgeS004G010082P01LogDown) / q11EdgeS004G010082P01LogDown)) + ((q11EdgeS004G010082P01LogK : Rat) * L2.hi))) = q11EdgeS004G010082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G010082P01LogValue : QI := ⟨((1426445115113 : Rat) / 1099511627776), ((1426445115115 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G010082P01LogValue_exact : logI q11EdgeS004G010082P01LogArgument = q11EdgeS004G010082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082P01LogArgument q11EdgeS004G010082P01LogK q11EdgeS004G010082P01LogPositive q11EdgeS004G010082P01LogValue q11EdgeS004G010082P01LogK_exact q11EdgeS004G010082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P01LogArgument = N3.frac (6787620605332849918247336480313434813329) (1854761616688896858673866200296506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1854761616688896858673866200296506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1854761616688896858673866200296506249999 rfl
  have hInt7 : (0 : Int) * 1854761616688896858673866200296506250000 < (6787620605332849918247336480313434813329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6787620605332849918247336480313434813328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P01LogPositive.lo = N3.frac (1426445115113) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G010082P01LogPositive.hi = N3.frac (1426445115115) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G010082P01LogValue.lo = N3.frac (1426445115113) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G010082P01LogValue.hi = N3.frac (1426445115115) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1426445115113 : Int) * 1099511627776 = (1426445115113 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G010082P01LogPositive.lo = q11EdgeS004G010082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1426445115115 : Int) * 1099511627776 = (1426445115115 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G010082P01LogPositive.hi = q11EdgeS004G010082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082P01AtanMagnitude : Rat := ((77248428808819651927 : Rat) / 28640894746875000000)
def q11EdgeS004G010082P01AtanReduced : Rat := ((28640894746875000000 : Rat) / 77248428808819651927)
def q11EdgeS004G010082P01AtanRatio : Rat := ((37315150178680348073 : Rat) / 337634609982153607708)
def q11EdgeS004G010082P01AtanDown : Rat := ((121517286145 : Rat) / 1099511627776)
def q11EdgeS004G010082P01AtanUp : Rat := ((60758643073 : Rat) / 549755813888)
def q11EdgeS004G010082P01AtanIndex : Nat := 1
theorem q11EdgeS004G010082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082P01AtanArgument = q11EdgeS004G010082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082P01AtanArgument = N3.frac (77248428808819651927) (28640894746875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (28640894746875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28640894746874999999 rfl
  have hInt5 : (0 : Int) * 28640894746875000000 ≤ (77248428808819651927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77248428808819651927 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082P01AtanMagnitude = N3.frac (77248428808819651927) (28640894746875000000) := rfl
  have hInt8 : (28640894746875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28640894746875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (77248428808819651927 : Int) * 28640894746875000000 = (77248428808819651927 : Int) * 28640894746875000000 := rfl
  have hBridge11 : q11EdgeS004G010082P01AtanArgument = q11EdgeS004G010082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082P01AtanMagnitude = q11EdgeS004G010082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G010082P01AtanMagnitude = N3.frac (77248428808819651927) (28640894746875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (28640894746875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28640894746874999999 rfl
  have hInt5 : (1 : Int) * 28640894746875000000 < (77248428808819651927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48607534061944651926 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G010082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (28640894746875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77248428808819651927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (77248428808819651927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 28640894746875000000 * (77248428808819651927 : Int) = (28640894746875000000 : Int) * 1 * (77248428808819651927 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G010082P01AtanMagnitude) = N3.frac (28640894746875000000) (77248428808819651927) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G010082P01AtanReduced = N3.frac (28640894746875000000) (77248428808819651927) := rfl
  have hInt14 : (77248428808819651927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (77248428808819651927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (28640894746875000000 : Int) * 77248428808819651927 = (28640894746875000000 : Int) * 77248428808819651927 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G010082P01AtanMagnitude) = q11EdgeS004G010082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G010082P01AtanIndex_exact : atIdx q11EdgeS004G010082P01AtanReduced = q11EdgeS004G010082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G010082P01AtanReduced = N3.frac (28640894746875000000) (77248428808819651927) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (77248428808819651927 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77248428808819651926 rfl
  have hInt12 : (1 : Int) * 77248428808819651927 ≤ (28640894746875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151878729166180348073 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (77248428808819651927 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77248428808819651926 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (28640894746875000000 : Int) * 8 < (3 : Int) * 77248428808819651927 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2618128451458955780 rfl
  have hBridge25 : q11EdgeS004G010082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G010082P01AtanIndex]
theorem q11EdgeS004G010082P01AtanRatio_exact : (q11EdgeS004G010082P01AtanReduced - (q11EdgeS004G010082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082P01AtanReduced * ((q11EdgeS004G010082P01AtanIndex : Rat) / 4)) = q11EdgeS004G010082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G010082P01AtanReduced = N3.frac (28640894746875000000) (77248428808819651927) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G010082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G010082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G010082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (77248428808819651927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (308993715235278607708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((28640894746875000000 : Int) * 4 - (1 : Int) * 77248428808819651927) * (308993715235278607708 : Int) = (37315150178680348073 : Int) * 77248428808819651927 * 4 := rfl
  have hBridge16 : (q11EdgeS004G010082P01AtanReduced - ((q11EdgeS004G010082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (37315150178680348073) (308993715235278607708) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (77248428808819651927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77248428808819651927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28640894746875000000 : Int) * (1 : Int) * (77248428808819651927 : Int) = (7160223686718750000 : Int) * 77248428808819651927 * 4 := rfl
  have hBridge22 : (q11EdgeS004G010082P01AtanReduced * ((q11EdgeS004G010082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (7160223686718750000) (77248428808819651927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77248428808819651927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77248428808819651927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 77248428808819651927 + (7160223686718750000 : Int) * 1) * (77248428808819651927 : Int) = (84408652495538401927 : Int) * 1 * 77248428808819651927 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082P01AtanReduced * ((q11EdgeS004G010082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (84408652495538401927) (77248428808819651927) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (308993715235278607708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77248428808819651927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (337634609982153607708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84408652495538401927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37315150178680348073 : Int) * 77248428808819651927 * (337634609982153607708 : Int) = (37315150178680348073 : Int) * 308993715235278607708 * (84408652495538401927 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082P01AtanReduced - ((q11EdgeS004G010082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P01AtanReduced * ((q11EdgeS004G010082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37315150178680348073) (337634609982153607708) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082P01AtanRatio = N3.frac (37315150178680348073) (337634609982153607708) := rfl
  have hInt35 : (337634609982153607708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (337634609982153607708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37315150178680348073 : Int) * 337634609982153607708 = (37315150178680348073 : Int) * 337634609982153607708 := rfl
  have hBridge38 : ((q11EdgeS004G010082P01AtanReduced - ((q11EdgeS004G010082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P01AtanReduced * ((q11EdgeS004G010082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082P01AtanDown_exact : rdn q11EdgeS004G010082P01AtanRatio = q11EdgeS004G010082P01AtanDown := by
  have hBridge1 : q11EdgeS004G010082P01AtanRatio = N3.frac (37315150178680348073) (337634609982153607708) := rfl
  have hInt2 : 0 < (337634609982153607708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (121517286145 : Int) * 337634609982153607708 ≤ (37315150178680348073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9893470129381269988 rfl
  have hInt4 : (37315150178680348073 : Int) * 1099511627776 < ((121517286145 : Int)+1) * 337634609982153607708 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327741139852772337719 rfl
  have hBridge5 : (rdn q11EdgeS004G010082P01AtanRatio) = N3.frac (121517286145) 1099511627776 := root129_rdn_cert (121517286145 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P01AtanDown = N3.frac (121517286145) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121517286145 : Int) * 1099511627776 = (121517286145 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082P01AtanRatio) = q11EdgeS004G010082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082P01AtanUp_exact : rup q11EdgeS004G010082P01AtanRatio = q11EdgeS004G010082P01AtanUp := by
  have hBridge1 : q11EdgeS004G010082P01AtanRatio = N3.frac (37315150178680348073) (337634609982153607708) := rfl
  have hInt2 : 0 < (337634609982153607708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((121517286146 : Int)-1) * 337634609982153607708 < (37315150178680348073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9893470129381269987 rfl
  have hInt4 : (37315150178680348073 : Int) * 1099511627776 ≤ (121517286146 : Int) * 337634609982153607708 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327741139852772337720 rfl
  have hBridge5 : (rup q11EdgeS004G010082P01AtanRatio) = N3.frac (121517286146) 1099511627776 := root129_rup_cert (121517286146 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P01AtanUp = N3.frac (60758643073) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121517286146 : Int) * 549755813888 = (60758643073 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082P01AtanRatio) = q11EdgeS004G010082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082P01AtanH0 : Rat := ((1782266141847574702183125557285186136545277428157210603334744902215502188254455105890930239787552273792245639207426389433793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G010082P01AtanH1 : Rat := ((489828175295583575111813073827879262469792883860421915732922507325540155346681957614135604797564991 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G010082P01AtanH2 : Rat := ((1213842799099340456173218570357701735313033129850389022945731918049418909893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G010082P01AtanH3 : Rat := ((143327830261210810268120757986842306202725141083199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G010082P01AtanH4 : Rat := ((13165285958272508641118711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G010082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P01AtanP1 : Rat := ((14766450832045808961025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G010082P01AtanP2 : Rat := ((218048070175226363765283432106510189969050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G010082P01AtanP3 : Rat := ((3219796107264954280558437598163269248274411014722427586036876890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G010082P01AtanP4 : Rat := ((47544960907140440894980249306004597246190846905238738619572242730733252377695363812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G010082P01AtanP5 : Rat := ((702070327546829423455658272089378473960443288008368775883206898401086133712109682345242797356477902033212890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G010082P01AtanP6 : Rat := ((10367086972358552971220287099923288615777939309130120657575500254851118593617711756859052187275648874966215849648169467562168212890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G010082P01AtanH6_exact : hsum (-q11EdgeS004G010082P01AtanDown ^ 2) 6 0 = q11EdgeS004G010082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G010082P01AtanDown = N3.frac (121517286145) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121517286145 : Int) * (121517286145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14766450832045808961025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P01AtanDown ^ 2) = (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) := pow_two q11EdgeS004G010082P01AtanDown
  have hBridge8 : (q11EdgeS004G010082P01AtanDown ^ 2) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P01AtanDown ^ 2)) = N3.frac (-14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082P01AtanH5_exact : hsum (-q11EdgeS004G010082P01AtanDown ^ 2) 5 1 = q11EdgeS004G010082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G010082P01AtanDown = N3.frac (121517286145) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121517286145 : Int) * (121517286145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14766450832045808961025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P01AtanDown ^ 2) = (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) := pow_two q11EdgeS004G010082P01AtanDown
  have hBridge8 : (q11EdgeS004G010082P01AtanDown ^ 2) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P01AtanDown ^ 2)) = N3.frac (-14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14766450832045808961025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH6)) = q11EdgeS004G010082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P01AtanDown ^ 2) 5 0 q11EdgeS004G010082P01AtanH6 q11EdgeS004G010082P01AtanH5 q11EdgeS004G010082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8fde0530f3c444b7 : q11EdgeS004G010082P01AtanH4 = N3.frac (13165285958272508641118711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P01AtanH4_exact : hsum (-q11EdgeS004G010082P01AtanDown ^ 2) 4 2 = q11EdgeS004G010082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G010082P01AtanDown = N3.frac (121517286145) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121517286145 : Int) * (121517286145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14766450832045808961025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P01AtanDown ^ 2) = (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) := pow_two q11EdgeS004G010082P01AtanDown
  have hBridge8 : (q11EdgeS004G010082P01AtanDown ^ 2) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P01AtanDown ^ 2)) = N3.frac (-14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P01AtanH4 = N3.frac (13165285958272508641118711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8fde0530f3c444b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14766450832045808961025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14766450832045808961025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH5) = N3.frac (-14766450832045808961025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14766450832045808961025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13165285958272508641118711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH5)) = N3.frac (13165285958272508641118711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13165285958272508641118711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13165285958272508641118711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH5)) = q11EdgeS004G010082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P01AtanDown ^ 2) 4 1 q11EdgeS004G010082P01AtanH5 q11EdgeS004G010082P01AtanH4 q11EdgeS004G010082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6119e056e8b67dc6 : q11EdgeS004G010082P01AtanH3 = N3.frac (143327830261210810268120757986842306202725141083199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P01AtanH3_exact : hsum (-q11EdgeS004G010082P01AtanDown ^ 2) 3 3 = q11EdgeS004G010082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G010082P01AtanDown = N3.frac (121517286145) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121517286145 : Int) * (121517286145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14766450832045808961025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P01AtanDown ^ 2) = (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) := pow_two q11EdgeS004G010082P01AtanDown
  have hBridge8 : (q11EdgeS004G010082P01AtanDown ^ 2) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P01AtanDown ^ 2)) = N3.frac (-14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P01AtanH3 = N3.frac (143327830261210810268120757986842306202725141083199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6119e056e8b67dc6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P01AtanH4 = N3.frac (13165285958272508641118711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8fde0530f3c444b7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14766450832045808961025 : Int) * (13165285958272508641118711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-194404547792654090577720064581387534744597238775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH4) = N3.frac (-194404547792654090577720064581387534744597238775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-194404547792654090577720064581387534744597238775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143327830261210810268120757986842306202725141083199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH4)) = N3.frac (143327830261210810268120757986842306202725141083199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143327830261210810268120757986842306202725141083199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143327830261210810268120757986842306202725141083199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH4)) = q11EdgeS004G010082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P01AtanDown ^ 2) 3 2 q11EdgeS004G010082P01AtanH4 q11EdgeS004G010082P01AtanH3 q11EdgeS004G010082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d97dc818dd508620 : q11EdgeS004G010082P01AtanH2 = N3.frac (1213842799099340456173218570357701735313033129850389022945731918049418909893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P01AtanH2_exact : hsum (-q11EdgeS004G010082P01AtanDown ^ 2) 2 4 = q11EdgeS004G010082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G010082P01AtanDown = N3.frac (121517286145) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121517286145 : Int) * (121517286145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14766450832045808961025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P01AtanDown ^ 2) = (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) := pow_two q11EdgeS004G010082P01AtanDown
  have hBridge8 : (q11EdgeS004G010082P01AtanDown ^ 2) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P01AtanDown ^ 2)) = N3.frac (-14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P01AtanH2 = N3.frac (1213842799099340456173218570357701735313033129850389022945731918049418909893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d97dc818dd508620
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P01AtanH3 = N3.frac (143327830261210810268120757986842306202725141083199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6119e056e8b67dc6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14766450832045808961025 : Int) * (143327830261210810268120757986842306202725141083199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2116443358415976845601319531428159231082642136882983006508235889273318975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH3) = N3.frac (-2116443358415976845601319531428159231082642136882983006508235889273318975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2116443358415976845601319531428159231082642136882983006508235889273318975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213842799099340456173218570357701735313033129850389022945731918049418909893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH3)) = N3.frac (1213842799099340456173218570357701735313033129850389022945731918049418909893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213842799099340456173218570357701735313033129850389022945731918049418909893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213842799099340456173218570357701735313033129850389022945731918049418909893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH3)) = q11EdgeS004G010082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P01AtanDown ^ 2) 2 3 q11EdgeS004G010082P01AtanH3 q11EdgeS004G010082P01AtanH2 q11EdgeS004G010082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5a9701ad6777ccd8 : q11EdgeS004G010082P01AtanH1 = N3.frac (489828175295583575111813073827879262469792883860421915732922507325540155346681957614135604797564991) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P01AtanH1_exact : hsum (-q11EdgeS004G010082P01AtanDown ^ 2) 1 5 = q11EdgeS004G010082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G010082P01AtanDown = N3.frac (121517286145) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121517286145 : Int) * (121517286145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14766450832045808961025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P01AtanDown ^ 2) = (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) := pow_two q11EdgeS004G010082P01AtanDown
  have hBridge8 : (q11EdgeS004G010082P01AtanDown ^ 2) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P01AtanDown ^ 2)) = N3.frac (-14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P01AtanH1 = N3.frac (489828175295583575111813073827879262469792883860421915732922507325540155346681957614135604797564991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a9701ad6777ccd8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P01AtanH2 = N3.frac (1213842799099340456173218570357701735313033129850389022945731918049418909893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d97dc818dd508620
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14766450832045808961025 : Int) * (1213842799099340456173218570357701735313033129850389022945731918049418909893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3584830002146653921436940297287276003431860803964874124844104081392601308646009441168637284784065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH2) = N3.frac (-3584830002146653921436940297287276003431860803964874124844104081392601308646009441168637284784065) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3584830002146653921436940297287276003431860803964874124844104081392601308646009441168637284784065 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489828175295583575111813073827879262469792883860421915732922507325540155346681957614135604797564991 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH2)) = N3.frac (489828175295583575111813073827879262469792883860421915732922507325540155346681957614135604797564991) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489828175295583575111813073827879262469792883860421915732922507325540155346681957614135604797564991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489828175295583575111813073827879262469792883860421915732922507325540155346681957614135604797564991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH2)) = q11EdgeS004G010082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P01AtanDown ^ 2) 1 4 q11EdgeS004G010082P01AtanH2 q11EdgeS004G010082P01AtanH1 q11EdgeS004G010082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d47b3f4dbf78e974 : q11EdgeS004G010082P01AtanH0 = N3.frac (1782266141847574702183125557285186136545277428157210603334744902215502188254455105890930239787552273792245639207426389433793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P01AtanH0_exact : hsum (-q11EdgeS004G010082P01AtanDown ^ 2) 0 6 = q11EdgeS004G010082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G010082P01AtanDown = N3.frac (121517286145) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121517286145 : Int) * (121517286145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14766450832045808961025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P01AtanDown ^ 2) = (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) := pow_two q11EdgeS004G010082P01AtanDown
  have hBridge8 : (q11EdgeS004G010082P01AtanDown ^ 2) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P01AtanDown ^ 2)) = N3.frac (-14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P01AtanH0 = N3.frac (1782266141847574702183125557285186136545277428157210603334744902215502188254455105890930239787552273792245639207426389433793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d47b3f4dbf78e974
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P01AtanH1 = N3.frac (489828175295583575111813073827879262469792883860421915732922507325540155346681957614135604797564991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a9701ad6777ccd8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14766450832045808961025 : Int) * (489828175295583575111813073827879262469792883860421915732922507325540155346681957614135604797564991 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-7233023666652950448426428912901092365208686273441291056902031867166613803215841987413990035583243392835258969687623475775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH1) = N3.frac (-7233023666652950448426428912901092365208686273441291056902031867166613803215841987413990035583243392835258969687623475775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-7233023666652950448426428912901092365208686273441291056902031867166613803215841987413990035583243392835258969687623475775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1782266141847574702183125557285186136545277428157210603334744902215502188254455105890930239787552273792245639207426389433793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH1)) = N3.frac (1782266141847574702183125557285186136545277428157210603334744902215502188254455105890930239787552273792245639207426389433793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1782266141847574702183125557285186136545277428157210603334744902215502188254455105890930239787552273792245639207426389433793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1782266141847574702183125557285186136545277428157210603334744902215502188254455105890930239787552273792245639207426389433793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P01AtanDown ^ 2)) * q11EdgeS004G010082P01AtanH1)) = q11EdgeS004G010082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P01AtanDown ^ 2) 0 5 q11EdgeS004G010082P01AtanH1 q11EdgeS004G010082P01AtanH0 q11EdgeS004G010082P01AtanH1_exact hBridge33
theorem q11EdgeS004G010082P01AtanP0_exact : (q11EdgeS004G010082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G010082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_461845a022414cc7 : q11EdgeS004G010082P01AtanP1 = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P01AtanP1_exact : (q11EdgeS004G010082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G010082P01AtanP1 = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_461845a022414cc7
  have hBridge2 : q11EdgeS004G010082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P01AtanDown = N3.frac (121517286145) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121517286145 : Int) * (121517286145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14766450832045808961025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P01AtanDown ^ 2) = (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) := pow_two q11EdgeS004G010082P01AtanDown
  have hBridge10 : (q11EdgeS004G010082P01AtanDown ^ 2) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14766450832045808961025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14766450832045808961025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P01AtanP0 * (q11EdgeS004G010082P01AtanDown ^ 2)) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14766450832045808961025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14766450832045808961025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P01AtanP0 * (q11EdgeS004G010082P01AtanDown ^ 2)) = q11EdgeS004G010082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P01AtanDown ^ 2) 0 q11EdgeS004G010082P01AtanP0 q11EdgeS004G010082P01AtanP1 q11EdgeS004G010082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5acef63c843110d0 : q11EdgeS004G010082P01AtanP2 = N3.frac (218048070175226363765283432106510189969050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P01AtanP2_exact : (q11EdgeS004G010082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G010082P01AtanP2 = N3.frac (218048070175226363765283432106510189969050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5acef63c843110d0
  have hBridge2 : q11EdgeS004G010082P01AtanP1 = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_461845a022414cc7
  have hBridge3 : q11EdgeS004G010082P01AtanDown = N3.frac (121517286145) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121517286145 : Int) * (121517286145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14766450832045808961025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P01AtanDown ^ 2) = (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) := pow_two q11EdgeS004G010082P01AtanDown
  have hBridge10 : (q11EdgeS004G010082P01AtanDown ^ 2) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14766450832045808961025 : Int) * (14766450832045808961025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (218048070175226363765283432106510189969050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P01AtanP1 * (q11EdgeS004G010082P01AtanDown ^ 2)) = N3.frac (218048070175226363765283432106510189969050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218048070175226363765283432106510189969050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (218048070175226363765283432106510189969050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P01AtanP1 * (q11EdgeS004G010082P01AtanDown ^ 2)) = q11EdgeS004G010082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P01AtanDown ^ 2) 1 q11EdgeS004G010082P01AtanP1 q11EdgeS004G010082P01AtanP2 q11EdgeS004G010082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_766b10326abf433b : q11EdgeS004G010082P01AtanP3 = N3.frac (3219796107264954280558437598163269248274411014722427586036876890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P01AtanP3_exact : (q11EdgeS004G010082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G010082P01AtanP3 = N3.frac (3219796107264954280558437598163269248274411014722427586036876890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_766b10326abf433b
  have hBridge2 : q11EdgeS004G010082P01AtanP2 = N3.frac (218048070175226363765283432106510189969050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5acef63c843110d0
  have hBridge3 : q11EdgeS004G010082P01AtanDown = N3.frac (121517286145) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121517286145 : Int) * (121517286145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14766450832045808961025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P01AtanDown ^ 2) = (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) := pow_two q11EdgeS004G010082P01AtanDown
  have hBridge10 : (q11EdgeS004G010082P01AtanDown ^ 2) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218048070175226363765283432106510189969050625 : Int) * (14766450832045808961025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3219796107264954280558437598163269248274411014722427586036876890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P01AtanP2 * (q11EdgeS004G010082P01AtanDown ^ 2)) = N3.frac (3219796107264954280558437598163269248274411014722427586036876890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3219796107264954280558437598163269248274411014722427586036876890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3219796107264954280558437598163269248274411014722427586036876890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P01AtanP2 * (q11EdgeS004G010082P01AtanDown ^ 2)) = q11EdgeS004G010082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P01AtanDown ^ 2) 2 q11EdgeS004G010082P01AtanP2 q11EdgeS004G010082P01AtanP3 q11EdgeS004G010082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b0bc89f72175642e : q11EdgeS004G010082P01AtanP4 = N3.frac (47544960907140440894980249306004597246190846905238738619572242730733252377695363812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P01AtanP4_exact : (q11EdgeS004G010082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G010082P01AtanP4 = N3.frac (47544960907140440894980249306004597246190846905238738619572242730733252377695363812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0bc89f72175642e
  have hBridge2 : q11EdgeS004G010082P01AtanP3 = N3.frac (3219796107264954280558437598163269248274411014722427586036876890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_766b10326abf433b
  have hBridge3 : q11EdgeS004G010082P01AtanDown = N3.frac (121517286145) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121517286145 : Int) * (121517286145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14766450832045808961025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P01AtanDown ^ 2) = (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) := pow_two q11EdgeS004G010082P01AtanDown
  have hBridge10 : (q11EdgeS004G010082P01AtanDown ^ 2) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3219796107264954280558437598163269248274411014722427586036876890625 : Int) * (14766450832045808961025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (47544960907140440894980249306004597246190846905238738619572242730733252377695363812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P01AtanP3 * (q11EdgeS004G010082P01AtanDown ^ 2)) = N3.frac (47544960907140440894980249306004597246190846905238738619572242730733252377695363812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47544960907140440894980249306004597246190846905238738619572242730733252377695363812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (47544960907140440894980249306004597246190846905238738619572242730733252377695363812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P01AtanP3 * (q11EdgeS004G010082P01AtanDown ^ 2)) = q11EdgeS004G010082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P01AtanDown ^ 2) 3 q11EdgeS004G010082P01AtanP3 q11EdgeS004G010082P01AtanP4 q11EdgeS004G010082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_db22ac5f34868b51 : q11EdgeS004G010082P01AtanP5 = N3.frac (702070327546829423455658272089378473960443288008368775883206898401086133712109682345242797356477902033212890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P01AtanP5_exact : (q11EdgeS004G010082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G010082P01AtanP5 = N3.frac (702070327546829423455658272089378473960443288008368775883206898401086133712109682345242797356477902033212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_db22ac5f34868b51
  have hBridge2 : q11EdgeS004G010082P01AtanP4 = N3.frac (47544960907140440894980249306004597246190846905238738619572242730733252377695363812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0bc89f72175642e
  have hBridge3 : q11EdgeS004G010082P01AtanDown = N3.frac (121517286145) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121517286145 : Int) * (121517286145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14766450832045808961025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P01AtanDown ^ 2) = (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) := pow_two q11EdgeS004G010082P01AtanDown
  have hBridge10 : (q11EdgeS004G010082P01AtanDown ^ 2) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47544960907140440894980249306004597246190846905238738619572242730733252377695363812890625 : Int) * (14766450832045808961025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (702070327546829423455658272089378473960443288008368775883206898401086133712109682345242797356477902033212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P01AtanP4 * (q11EdgeS004G010082P01AtanDown ^ 2)) = N3.frac (702070327546829423455658272089378473960443288008368775883206898401086133712109682345242797356477902033212890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (702070327546829423455658272089378473960443288008368775883206898401086133712109682345242797356477902033212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (702070327546829423455658272089378473960443288008368775883206898401086133712109682345242797356477902033212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P01AtanP4 * (q11EdgeS004G010082P01AtanDown ^ 2)) = q11EdgeS004G010082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P01AtanDown ^ 2) 4 q11EdgeS004G010082P01AtanP4 q11EdgeS004G010082P01AtanP5 q11EdgeS004G010082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5a66deb80bad18c9 : q11EdgeS004G010082P01AtanP6 = N3.frac (10367086972358552971220287099923288615777939309130120657575500254851118593617711756859052187275648874966215849648169467562168212890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P01AtanP6_exact : (q11EdgeS004G010082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G010082P01AtanP6 = N3.frac (10367086972358552971220287099923288615777939309130120657575500254851118593617711756859052187275648874966215849648169467562168212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5a66deb80bad18c9
  have hBridge2 : q11EdgeS004G010082P01AtanP5 = N3.frac (702070327546829423455658272089378473960443288008368775883206898401086133712109682345242797356477902033212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_db22ac5f34868b51
  have hBridge3 : q11EdgeS004G010082P01AtanDown = N3.frac (121517286145) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121517286145 : Int) * (121517286145 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14766450832045808961025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P01AtanDown ^ 2) = (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanDown) := pow_two q11EdgeS004G010082P01AtanDown
  have hBridge10 : (q11EdgeS004G010082P01AtanDown ^ 2) = N3.frac (14766450832045808961025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (702070327546829423455658272089378473960443288008368775883206898401086133712109682345242797356477902033212890625 : Int) * (14766450832045808961025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10367086972358552971220287099923288615777939309130120657575500254851118593617711756859052187275648874966215849648169467562168212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P01AtanP5 * (q11EdgeS004G010082P01AtanDown ^ 2)) = N3.frac (10367086972358552971220287099923288615777939309130120657575500254851118593617711756859052187275648874966215849648169467562168212890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10367086972358552971220287099923288615777939309130120657575500254851118593617711756859052187275648874966215849648169467562168212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10367086972358552971220287099923288615777939309130120657575500254851118593617711756859052187275648874966215849648169467562168212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P01AtanP5 * (q11EdgeS004G010082P01AtanDown ^ 2)) = q11EdgeS004G010082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P01AtanDown ^ 2) 5 q11EdgeS004G010082P01AtanP5 q11EdgeS004G010082P01AtanP6 q11EdgeS004G010082P01AtanP5_exact hBridge19
def q11EdgeS004G010082P01AtanSeries : QI := ⟨((3403718412838727162274452279725800078091426483966022376679211504347431655521777880287841921919352607623253277517839264378278512083138101298711020181837484116555 : Rat) / (9009 * 2 ^ 520)), ((3403718412868597050424165785376218382524840815846309748961029357202938979561247479913153557593129989051701759815147271533104074185579765257964928695179918718389 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G010082P01AtanShifted : QI := ⟨((5235226861714169650181946445419741754334947240073738187631545341910910112884590216632599944007555726603888946204898370631280516652891584285133971596210995487447237177290003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((5235226861728412722792591008985251058074345374390760341379198442627738631977485877476026741022272287350091711717377700332044230762201503170036134388050538756576742058612223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G010082P01AtanPositive : QI := ⟨((17926146116732084207180377618880147398855087439541166216508583884044878522207215775132579206677615064136585114280475394078184984697530592237067637590564405386908177673533789127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((17926146116746327279864747122411997557861857638804987972162036305243711968021248865813951177121855907545146330447364900158379544150103482821274896042958652421081274317487729721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G010082P01AtanValue : QI := ⟨((1336725815277 : Rat) / 1099511627776), ((1336725815279 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5a1394e048b543f2 : q11EdgeS004G010082P01AtanSeries.lo = N3.frac (3403718412838727162274452279725800078091426483966022376679211504347431655521777880287841921919352607623253277517839264378278512083138101298711020181837484116555) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33ead49ba5ecb081 : q11EdgeS004G010082P01AtanSeries.hi = N3.frac (3403718412868597050424165785376218382524840815846309748961029357202938979561247479913153557593129989051701759815147271533104074185579765257964928695179918718389) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P01AtanSeries_exact : atser q11EdgeS004G010082P01AtanRatio = q11EdgeS004G010082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082P01AtanRatio q11EdgeS004G010082P01AtanDown q11EdgeS004G010082P01AtanUp q11EdgeS004G010082P01AtanH0 q11EdgeS004G010082P01AtanP6 q11EdgeS004G010082P01AtanSeries
    q11EdgeS004G010082P01AtanDown_exact q11EdgeS004G010082P01AtanUp_exact q11EdgeS004G010082P01AtanH0_exact q11EdgeS004G010082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P01AtanDown = N3.frac (121517286145) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082P01AtanUp = N3.frac (60758643073) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G010082P01AtanH0 = N3.frac (1782266141847574702183125557285186136545277428157210603334744902215502188254455105890930239787552273792245639207426389433793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d47b3f4dbf78e974
  have hBridge7 : q11EdgeS004G010082P01AtanP6 = N3.frac (10367086972358552971220287099923288615777939309130120657575500254851118593617711756859052187275648874966215849648169467562168212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5a66deb80bad18c9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (121517286145 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121517286145 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G010082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (121517286145 : Int) * (1782266141847574702183125557285186136545277428157210603334744902215502188254455105890930239787552273792245639207426389433793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (216576144745436894059450024535086553124159518985789440930456287503101223864990279173604445108497453663557697621697263573850428513697985 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanH0) = N3.frac (216576144745436894059450024535086553124159518985789440930456287503101223864990279173604445108497453663557697621697263573850428513697985) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (121517286145 : Int) * (10367086972358552971220287099923288615777939309130120657575500254851118593617711756859052187275648874966215849648169467562168212890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1259780274110195986941915577350430470272908812806008482984977626410263802513973450298372111074663152329816978609530906765204290302453355712890625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanP6) = N3.frac (1259780274110195986941915577350430470272908812806008482984977626410263802513973450298372111074663152329816978609530906765204290302453355712890625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1259780274110195986941915577350430470272908812806008482984977626410263802513973450298372111074663152329816978609530906765204290302453355712890625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1259780274110195986941915577350430470272908812806008482984977626410263802513973450298372111074663152329816978609530906765204290302453355712890625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanP6) / (13 : Rat)) = N3.frac (1259780274110195986941915577350430470272908812806008482984977626410263802513973450298372111074663152329816978609530906765204290302453355712890625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((216576144745436894059450024535086553124159518985789440930456287503101223864990279173604445108497453663557697621697263573850428513697985 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1259780274110195986941915577350430470272908812806008482984977626410263802513973450298372111074663152329816978609530906765204290302453355712890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3403718412838727162274452279725800078091426483966022376679211504347431655521777880287841921919352607623253277517839264378278512083138101298711020181837484116555 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanH0) - ((q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanP6) / (13 : Rat))) = N3.frac (3403718412838727162274452279725800078091426483966022376679211504347431655521777880287841921919352607623253277517839264378278512083138101298711020181837484116555) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((216576144745436894059450024535086553124159518985789440930456287503101223864990279173604445108497453663557697621697263573850428513697985 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1259780274110195986941915577350430470272908812806008482984977626410263802513973450298372111074663152329816978609530906765204290302453355712890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3403718412840473217734369011363701573081634180597820628293760632104848834511982505918126289121466151369202760646968390710631321919914674445070220532855550522805 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanH0) + ((q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanP6) / (13 : Rat))) = N3.frac (3403718412840473217734369011363701573081634180597820628293760632104848834511982505918126289121466151369202760646968390710631321919914674445070220532855550522805) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60758643073 : Int) * 1099511627776 - (121517286145 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G010082P01AtanUp - q11EdgeS004G010082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3403718412840473217734369011363701573081634180597820628293760632104848834511982505918126289121466151369202760646968390710631321919914674445070220532855550522805 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3403718412868597050424165785376218382524840815846309748961029357202938979561247479913153557593129989051701759815147271533104074185579765257964928695179918718389 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanH0) + ((q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P01AtanUp - q11EdgeS004G010082P01AtanDown)) = N3.frac (3403718412868597050424165785376218382524840815846309748961029357202938979561247479913153557593129989051701759815147271533104074185579765257964928695179918718389) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G010082P01AtanSeries.lo = N3.frac (3403718412838727162274452279725800078091426483966022376679211504347431655521777880287841921919352607623253277517839264378278512083138101298711020181837484116555) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a1394e048b543f2
  have hBridge52 : q11EdgeS004G010082P01AtanSeries.hi = N3.frac (3403718412868597050424165785376218382524840815846309748961029357202938979561247479913153557593129989051701759815147271533104074185579765257964928695179918718389) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33ead49ba5ecb081
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3403718412838727162274452279725800078091426483966022376679211504347431655521777880287841921919352607623253277517839264378278512083138101298711020181837484116555 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3403718412838727162274452279725800078091426483966022376679211504347431655521777880287841921919352607623253277517839264378278512083138101298711020181837484116555 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanH0) - ((q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanP6) / (13 : Rat))) = q11EdgeS004G010082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3403718412868597050424165785376218382524840815846309748961029357202938979561247479913153557593129989051701759815147271533104074185579765257964928695179918718389 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3403718412868597050424165785376218382524840815846309748961029357202938979561247479913153557593129989051701759815147271533104074185579765257964928695179918718389 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanH0) + ((q11EdgeS004G010082P01AtanDown * q11EdgeS004G010082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P01AtanUp - q11EdgeS004G010082P01AtanDown)) = q11EdgeS004G010082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dd8b6484bb4a73de : q11EdgeS004G010082P01AtanShifted.lo = N3.frac (5235226861714169650181946445419741754334947240073738187631545341910910112884590216632599944007555726603888946204898370631280516652891584285133971596210995487447237177290003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e50a72e88ca27964 : q11EdgeS004G010082P01AtanShifted.hi = N3.frac (5235226861728412722792591008985251058074345374390760341379198442627738631977485877476026741022272287350091711717377700332044230762201503170036134388050538756576742058612223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P01AtanShifted_exact : atanS q11EdgeS004G010082P01AtanReduced = q11EdgeS004G010082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082P01AtanReduced q11EdgeS004G010082P01AtanRatio q11EdgeS004G010082P01AtanIndex q11EdgeS004G010082P01AtanSeries q11EdgeS004G010082P01AtanShifted
    q11EdgeS004G010082P01AtanIndex_exact q11EdgeS004G010082P01AtanRatio_exact q11EdgeS004G010082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G010082P01AtanSeries.lo = N3.frac (3403718412838727162274452279725800078091426483966022376679211504347431655521777880287841921919352607623253277517839264378278512083138101298711020181837484116555) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a1394e048b543f2
  have hBridge9 : q11EdgeS004G010082P01AtanSeries.hi = N3.frac (3403718412868597050424165785376218382524840815846309748961029357202938979561247479913153557593129989051701759815147271533104074185579765257964928695179918718389) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33ead49ba5ecb081
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3403718412838727162274452279725800078091426483966022376679211504347431655521777880287841921919352607623253277517839264378278512083138101298711020181837484116555 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5235226861714169650181946445419741754334947240073738187631545341910910112884590216632599944007555726603888946204898370631280516652891584285133971596210995487447237177290003399 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G010082P01AtanSeries.lo) = N3.frac (5235226861714169650181946445419741754334947240073738187631545341910910112884590216632599944007555726603888946204898370631280516652891584285133971596210995487447237177290003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3403718412868597050424165785376218382524840815846309748961029357202938979561247479913153557593129989051701759815147271533104074185579765257964928695179918718389 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5235226861728412722792591008985251058074345374390760341379198442627738631977485877476026741022272287350091711717377700332044230762201503170036134388050538756576742058612223033 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G010082P01AtanSeries.hi) = N3.frac (5235226861728412722792591008985251058074345374390760341379198442627738631977485877476026741022272287350091711717377700332044230762201503170036134388050538756576742058612223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G010082P01AtanShifted.lo = N3.frac (5235226861714169650181946445419741754334947240073738187631545341910910112884590216632599944007555726603888946204898370631280516652891584285133971596210995487447237177290003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd8b6484bb4a73de
  have hBridge21 : q11EdgeS004G010082P01AtanShifted.hi = N3.frac (5235226861728412722792591008985251058074345374390760341379198442627738631977485877476026741022272287350091711717377700332044230762201503170036134388050538756576742058612223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e50a72e88ca27964
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5235226861714169650181946445419741754334947240073738187631545341910910112884590216632599944007555726603888946204898370631280516652891584285133971596210995487447237177290003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5235226861714169650181946445419741754334947240073738187631545341910910112884590216632599944007555726603888946204898370631280516652891584285133971596210995487447237177290003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G010082P01AtanSeries.lo) = q11EdgeS004G010082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (5235226861728412722792591008985251058074345374390760341379198442627738631977485877476026741022272287350091711717377700332044230762201503170036134388050538756576742058612223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5235226861728412722792591008985251058074345374390760341379198442627738631977485877476026741022272287350091711717377700332044230762201503170036134388050538756576742058612223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G010082P01AtanSeries.hi) = q11EdgeS004G010082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G010082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5078e0ab1c834c4e : q11EdgeS004G010082P01AtanPositive.lo = N3.frac (17926146116732084207180377618880147398855087439541166216508583884044878522207215775132579206677615064136585114280475394078184984697530592237067637590564405386908177673533789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fdab843cc2e4508d : q11EdgeS004G010082P01AtanPositive.hi = N3.frac (17926146116746327279864747122411997557861857638804987972162036305243711968021248865813951177121855907545146330447364900158379544150103482821274896042958652421081274317487729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P01AtanPositive_exact : atanP q11EdgeS004G010082P01AtanMagnitude = q11EdgeS004G010082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082P01AtanMagnitude q11EdgeS004G010082P01AtanReduced q11EdgeS004G010082P01AtanShifted q11EdgeS004G010082P01AtanPositive
    q11EdgeS004G010082P01AtanReduced_exact q11EdgeS004G010082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P01AtanMagnitude = N3.frac (77248428808819651927) (28640894746875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28640894746875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28640894746874999999 rfl
  have hInt7 : (1 : Int) * 28640894746875000000 < (77248428808819651927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48607534061944651926 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G010082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G010082P01AtanShifted.lo = N3.frac (5235226861714169650181946445419741754334947240073738187631545341910910112884590216632599944007555726603888946204898370631280516652891584285133971596210995487447237177290003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd8b6484bb4a73de
  have hBridge24 : q11EdgeS004G010082P01AtanShifted.hi = N3.frac (5235226861728412722792591008985251058074345374390760341379198442627738631977485877476026741022272287350091711717377700332044230762201503170036134388050538756576742058612223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e50a72e88ca27964
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5235226861728412722792591008985251058074345374390760341379198442627738631977485877476026741022272287350091711717377700332044230762201503170036134388050538756576742058612223033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17926146116732084207180377618880147398855087439541166216508583884044878522207215775132579206677615064136585114280475394078184984697530592237067637590564405386908177673533789127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P01AtanShifted.hi) = N3.frac (17926146116732084207180377618880147398855087439541166216508583884044878522207215775132579206677615064136585114280475394078184984697530592237067637590564405386908177673533789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5235226861714169650181946445419741754334947240073738187631545341910910112884590216632599944007555726603888946204898370631280516652891584285133971596210995487447237177290003399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17926146116746327279864747122411997557861857638804987972162036305243711968021248865813951177121855907545146330447364900158379544150103482821274896042958652421081274317487729721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P01AtanShifted.lo) = N3.frac (17926146116746327279864747122411997557861857638804987972162036305243711968021248865813951177121855907545146330447364900158379544150103482821274896042958652421081274317487729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G010082P01AtanPositive.lo = N3.frac (17926146116732084207180377618880147398855087439541166216508583884044878522207215775132579206677615064136585114280475394078184984697530592237067637590564405386908177673533789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5078e0ab1c834c4e
  have hBridge46 : q11EdgeS004G010082P01AtanPositive.hi = N3.frac (17926146116746327279864747122411997557861857638804987972162036305243711968021248865813951177121855907545146330447364900158379544150103482821274896042958652421081274317487729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdab843cc2e4508d
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (17926146116732084207180377618880147398855087439541166216508583884044878522207215775132579206677615064136585114280475394078184984697530592237067637590564405386908177673533789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17926146116732084207180377618880147398855087439541166216508583884044878522207215775132579206677615064136585114280475394078184984697530592237067637590564405386908177673533789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P01AtanShifted.hi) = q11EdgeS004G010082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17926146116746327279864747122411997557861857638804987972162036305243711968021248865813951177121855907545146330447364900158379544150103482821274896042958652421081274317487729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17926146116746327279864747122411997557861857638804987972162036305243711968021248865813951177121855907545146330447364900158379544150103482821274896042958652421081274317487729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P01AtanShifted.lo) = q11EdgeS004G010082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G010082P01AtanValue_exact : atanI q11EdgeS004G010082P01AtanArgument = q11EdgeS004G010082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082P01AtanArgument q11EdgeS004G010082P01AtanMagnitude q11EdgeS004G010082P01AtanPositive q11EdgeS004G010082P01AtanValue
    q11EdgeS004G010082P01AtanMagnitude_exact q11EdgeS004G010082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P01AtanArgument = N3.frac (77248428808819651927) (28640894746875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28640894746875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28640894746874999999 rfl
  have hInt7 : (0 : Int) * 28640894746875000000 ≤ (77248428808819651927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77248428808819651927 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P01AtanPositive.lo = N3.frac (17926146116732084207180377618880147398855087439541166216508583884044878522207215775132579206677615064136585114280475394078184984697530592237067637590564405386908177673533789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5078e0ab1c834c4e
  have hBridge10 : q11EdgeS004G010082P01AtanPositive.hi = N3.frac (17926146116746327279864747122411997557861857638804987972162036305243711968021248865813951177121855907545146330447364900158379544150103482821274896042958652421081274317487729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdab843cc2e4508d
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1336725815277 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (17926146116732084207180377618880147398855087439541166216508583884044878522207215775132579206677615064136585114280475394078184984697530592237067637590564405386908177673533789127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7543077171722756320131518872241584256591597506117644045295230386636212466948531617951828758342372053597530726143825293331264401112217022562583314011132329672957197164899991552 rfl
  have hInt13 : (17926146116732084207180377618880147398855087439541166216508583884044878522207215775132579206677615064136585114280475394078184984697530592237067637590564405386908177673533789127 : Int) * 1099511627776 < ((1336725815277 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7201910821545414733342894117118336124568266590283341298932255580952822218956324914519861372539663222288638342508769046529754730998723730446135038515211862327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G010082P01AtanPositive.lo) = N3.frac (1336725815277) 1099511627776 := root129_rdn_cert (1336725815277 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1336725815279 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17926146116746327279864747122411997557861857638804987972162036305243711968021248865813951177121855907545146330447364900158379544150103482821274896042958652421081274317487729721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8458513210177579967214655273339993072364268834966260887565475778345794699647187269567950208190599779510249762458600211947871666532542609100198122526309926813317128443444330495 rfl
  have hInt17 : (17926146116746327279864747122411997557861857638804987972162036305243711968021248865813951177121855907545146330447364900158379544150103482821274896042958652421081274317487729721 : Int) * 1099511627776 ≤ (1336725815279 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6286474783090591086259757716019927308795595261434724456662010189243239986257669262903739922691435496375919306193994127913147465578398143908520230000034265186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G010082P01AtanPositive.hi) = N3.frac (1336725815279) 1099511627776 := root129_rup_cert (1336725815279 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082P01AtanValue.lo = N3.frac (1336725815277) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G010082P01AtanValue.hi = N3.frac (1336725815279) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1336725815277 : Int) * 1099511627776 = (1336725815277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082P01AtanPositive.lo) = q11EdgeS004G010082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1336725815279 : Int) * 1099511627776 = (1336725815279 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082P01AtanPositive.hi) = q11EdgeS004G010082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082P01 : EV := ⟨⟨((196085418817 : Rat) / 1099511627776), ((196085418821 : Rat) / 1099511627776)⟩, ⟨((1426445115113 : Rat) / 2199023255552), ((1426445115115 : Rat) / 2199023255552)⟩, ⟨((1336725815277 : Rat) / 1099511627776), ((1336725815279 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G010082P01AtU_exact : edge q11EdgeS004G010082P01U q11EdgeS004G010082Y = q11EdgeS004G010082P01 := by
  refine q11Edge082_exact q11EdgeS004G010082P01U q11EdgeS004G010082Y q11EdgeS004G010082P01LogArgument q11EdgeS004G010082P01AtanArgument q11EdgeS004G010082P01LogValue q11EdgeS004G010082P01AtanValue q11EdgeS004G010082P01
    q11EdgeS004G010082P01LogArgument_exact q11EdgeS004G010082P01AtanArgument_exact q11EdgeS004G010082P01LogValue_exact q11EdgeS004G010082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P01U = N3.frac (77248428808819651927) (43066943433321302500) := rfl
  have hBridge5 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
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
  have hInt17 : 0 < (43066943433321302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43066943433321302499 rfl
  have hInt18 : (0 : Int) * 43066943433321302500 ≤ (77248428808819651927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77248428808819651927 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082P01LogValue.lo = N3.frac (1426445115113) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G010082P01LogValue.hi = N3.frac (1426445115115) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1426445115113 : Int) * (2199023255552 : Int) = (1426445115113 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P01LogValue.lo) = N3.frac (1426445115113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1426445115115 : Int) * (2199023255552 : Int) = (1426445115115 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P01LogValue.hi) = N3.frac (1426445115115) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082P01AtanValue.lo = N3.frac (1336725815277) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G010082P01AtanValue.hi = N3.frac (1336725815279) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1426445115113 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-772578140439 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P01LogValue.lo) - (1 : Rat)) = N3.frac (-772578140439) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5570894715024472874093117440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77248428808819651927 : Int) * (-772578140439 : Int) * (5570894715024472874093117440000 : Int) = (-3510614557703080148722406057409 : Int) * 43066943433321302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3510614557703080148722406057409) (5570894715024472874093117440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (1336725815277 : Int) * (1183815126942700485744787456 : Int) = (957125584519480773075234375 : Int) * 17226777373328521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082P01AtanValue.lo) = N3.frac (957125584519480773075234375) (1183815126942700485744787456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5570894715024472874093117440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3510614557703080148722406057409 : Int) * 1183815126942700485744787456 + (957125584519480773075234375 : Int) * 5570894715024472874093117440000) * (94705210155416038859582996480000 : Int) = (16889599280606099317737847024047 : Int) * 5570894715024472874093117440000 * 1183815126942700485744787456 := rfl
  have hBridge57 : ((q11EdgeS004G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P01AtanValue.lo)) = N3.frac (16889599280606099317737847024047) (94705210155416038859582996480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1426445115115 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-772578140437 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P01LogValue.hi) - (1 : Rat)) = N3.frac (-772578140437) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (77248428808819651927 : Int) * (-772578140437 : Int) * (94705210155416038859582996480000 : Int) = (-59680447480797865670663263672099 : Int) * 43066943433321302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P01LogValue.hi) - (1 : Rat))) = N3.frac (-59680447480797865670663263672099) (94705210155416038859582996480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (1336725815279 : Int) * (1183815126942700485744787456 : Int) = (957125584520912817812578125 : Int) * 17226777373328521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082P01AtanValue.hi) = N3.frac (957125584520912817812578125) (1183815126942700485744787456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5570894715024472874093117440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-59680447480797865670663263672099 : Int) * 1183815126942700485744787456 + (957125584520912817812578125 : Int) * 94705210155416038859582996480000) * (5570894715024472874093117440000 : Int) = (993505840051479985549587431053 : Int) * 94705210155416038859582996480000 * 1183815126942700485744787456 := rfl
  have hBridge77 : ((q11EdgeS004G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P01AtanValue.hi)) = N3.frac (993505840051479985549587431053) (5570894715024472874093117440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (94705210155416038859582996480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (196085418817 : Int) * 94705210155416038859582996480000 ≤ (16889599280606099317737847024047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26815208059384292698957620969472 rfl
  have hInt80 : (16889599280606099317737847024047 : Int) * 1099511627776 < ((196085418817 : Int)+1) * 94705210155416038859582996480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67890002096031746160625375510527 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P01AtanValue.lo))) = N3.frac (196085418817) 1099511627776 := root129_rdn_cert (196085418817 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5570894715024472874093117440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((196085418821 : Int)-1) * 5570894715024472874093117440000 < (993505840051479985549587431053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2266744483233773380467978928127 rfl
  have hInt84 : (993505840051479985549587431053 : Int) * 1099511627776 ≤ (196085418821 : Int) * 5570894715024472874093117440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3304150231790699493625138511872 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P01AtanValue.hi))) = N3.frac (196085418821) 1099511627776 := root129_rup_cert (196085418821 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082P01.g.lo = N3.frac (196085418817) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (196085418817 : Int) * 1099511627776 = (196085418817 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P01AtanValue.lo))) = q11EdgeS004G010082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082P01.g.hi = N3.frac (196085418821) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (196085418821 : Int) * 1099511627776 = (196085418821 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P01AtanValue.hi))) = q11EdgeS004G010082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082P01.l.lo = N3.frac (1426445115113) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1426445115113 : Int) * 2199023255552 = (1426445115113 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P01LogValue.lo) = q11EdgeS004G010082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082P01.l.hi = N3.frac (1426445115115) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1426445115115 : Int) * 2199023255552 = (1426445115115 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P01LogValue.hi) = q11EdgeS004G010082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082P01.a.lo = N3.frac (1336725815277) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1336725815277 : Int) * 1099511627776 = (1336725815277 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G010082P01AtanValue.lo = q11EdgeS004G010082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082P01.a.hi = N3.frac (1336725815279) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1336725815279 : Int) * 1099511627776 = (1336725815279 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G010082P01AtanValue.hi = q11EdgeS004G010082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082P01_exact : edge (q11EdgeS004G010082X - pinnedEdge 1) q11EdgeS004G010082Y = q11EdgeS004G010082P01 := by
  rw [q11EdgeS004G010082P01U_exact]
  exact q11EdgeS004G010082P01AtU_exact

end Li2Lean.P0.Q11Data
end
