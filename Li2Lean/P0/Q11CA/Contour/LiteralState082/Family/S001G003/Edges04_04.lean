/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G003.Coordinates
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
def q11EdgeS001G003082P04U : Rat := ((517311621077417889811 : Rat) / 312848121442548445000)
def q11EdgeS001G003082P04LogArgument : Rat := ((268181808194517333033705366924788137615721 : Rat) / 97873947090131540135292816171918025000000)
def q11EdgeS001G003082P04AtanArgument : Rat := ((517311621077417889811 : Rat) / 23885034912500000000)
theorem q11EdgeS001G003082P04U_exact : q11EdgeS001G003082X - pinnedEdge 4 = q11EdgeS001G003082P04U := by
  have hBridge1 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751947712159329223561 : Int) * 32 - (24 : Int) * 312848121442548445000) * (312848121442548445000 : Int) = (517311621077417889811 : Int) * 312848121442548445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G003082X - pinnedEdge 4) = N3.frac (517311621077417889811) (312848121442548445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G003082P04U = N3.frac (517311621077417889811) (312848121442548445000) := rfl
  have hInt9 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (517311621077417889811 : Int) * 312848121442548445000 = (517311621077417889811 : Int) * 312848121442548445000 := rfl
  have hBridge12 : (q11EdgeS001G003082X - pinnedEdge 4) = q11EdgeS001G003082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G003082P04LogArgument_exact : q11EdgeS001G003082P04U ^ 2 + q11EdgeS001G003082Y ^ 2 = q11EdgeS001G003082P04LogArgument := by
  have hBridge1 : q11EdgeS001G003082P04U = N3.frac (517311621077417889811) (312848121442548445000) := rfl
  have hInt2 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517311621077417889811 : Int) * (517311621077417889811 : Int) * (97873947090131540135292816171918025000000 : Int) = (267611313301745989151049116924788137615721 : Int) * 312848121442548445000 * 312848121442548445000 := rfl
  have hBridge6 : (q11EdgeS001G003082P04U * q11EdgeS001G003082P04U) = N3.frac (267611313301745989151049116924788137615721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P04U ^ 2) = (q11EdgeS001G003082P04U * q11EdgeS001G003082P04U) := pow_two q11EdgeS001G003082P04U
  have hBridge8 : (q11EdgeS001G003082P04U ^ 2) = N3.frac (267611313301745989151049116924788137615721) (97873947090131540135292816171918025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt10 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4777006982500000 : Int) * (4777006982500000 : Int) * (3914957883605261605411712646876721 : Int) = (22819795710853755306250000000000 : Int) * 62569624288509689 * 62569624288509689 := rfl
  have hBridge14 : (q11EdgeS001G003082Y * q11EdgeS001G003082Y) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G003082Y ^ 2) = (q11EdgeS001G003082Y * q11EdgeS001G003082Y) := pow_two q11EdgeS001G003082Y
  have hBridge16 : (q11EdgeS001G003082Y ^ 2) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := hBridge15.trans hBridge14
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((267611313301745989151049116924788137615721 : Int) * 3914957883605261605411712646876721 + (22819795710853755306250000000000 : Int) * 97873947090131540135292816171918025000000) * (97873947090131540135292816171918025000000 : Int) = (268181808194517333033705366924788137615721 : Int) * 97873947090131540135292816171918025000000 * 3914957883605261605411712646876721 := rfl
  have hBridge21 : ((q11EdgeS001G003082P04U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = N3.frac (268181808194517333033705366924788137615721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G003082P04LogArgument = N3.frac (268181808194517333033705366924788137615721) (97873947090131540135292816171918025000000) := rfl
  have hInt23 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268181808194517333033705366924788137615721 : Int) * 97873947090131540135292816171918025000000 = (268181808194517333033705366924788137615721 : Int) * 97873947090131540135292816171918025000000 := rfl
  have hBridge26 : ((q11EdgeS001G003082P04U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = q11EdgeS001G003082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G003082P04AtanArgument_exact : q11EdgeS001G003082P04U / q11EdgeS001G003082Y = q11EdgeS001G003082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G003082P04U = N3.frac (517311621077417889811) (312848121442548445000) := rfl
  have hBridge2 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777006982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (517311621077417889811 : Int) * 62569624288509689 * (23885034912500000000 : Int) = (517311621077417889811 : Int) * 312848121442548445000 * (4777006982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G003082P04U / q11EdgeS001G003082Y) = N3.frac (517311621077417889811) (23885034912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G003082P04AtanArgument = N3.frac (517311621077417889811) (23885034912500000000) := rfl
  have hInt10 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (517311621077417889811 : Int) * 23885034912500000000 = (517311621077417889811 : Int) * 23885034912500000000 := rfl
  have hBridge13 : (q11EdgeS001G003082P04U / q11EdgeS001G003082Y) = q11EdgeS001G003082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G003082P04LogK : Int := 2
def q11EdgeS001G003082P04LogDown : Rat := ((376592833479 : Rat) / 549755813888)
def q11EdgeS001G003082P04LogUp : Rat := ((753185666959 : Rat) / 1099511627776)
def q11EdgeS001G003082P04LogY : Rat := ((-173162980409 : Rat) / 926348647367)
theorem q11EdgeS001G003082P04LogK_exact : logRed q11EdgeS001G003082P04LogArgument = q11EdgeS001G003082P04LogK := by
  have hBridge1 : q11EdgeS001G003082P04LogArgument = N3.frac (268181808194517333033705366924788137615721) (97873947090131540135292816171918025000000) := rfl
  have hInt2 : (97873947090131540135292816171918025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-15373981315756782782323111992364038385319 : Int) * 268181808194517333033705366924788137615721 + (42125838703649215420186107357917189261894 : Int) * 97873947090131540135292816171918025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G003082P04LogArgument.num = (268181808194517333033705366924788137615721 : Int) ∧ q11EdgeS001G003082P04LogArgument.den = (97873947090131540135292816171918025000000 : Nat) := N3.canonical hInt2 (-15373981315756782782323111992364038385319) (42125838703649215420186107357917189261894) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 268181808194517333033705366924788137615721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (268181808194517333033705366924788137615721 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 268181808194517333033705366924788137615721 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97873947090131540135292816171918025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97873947090131540135292816171918025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97873947090131540135292816171918025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195747894180263080270585632343836050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268181808194517333033705366924788137615721 : Int) * 1 * (195747894180263080270585632343836050000000 : Int) = (268181808194517333033705366924788137615721 : Int) * 97873947090131540135292816171918025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G003082P04LogArgument / pow2z (1 : Int)) = N3.frac (268181808194517333033705366924788137615721) (195747894180263080270585632343836050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195747894180263080270585632343836050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195747894180263080270585632343836049999999 rfl
  have hInt41 : (4 : Int) * 195747894180263080270585632343836050000000 < (268181808194517333033705366924788137615721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21553847862499678018773571399020212847162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G003082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G003082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G003082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 268181808194517333033705366924788137615721 : Int) - (Nat.log2 97873947090131540135292816171918025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G003082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G003082P04LogDown_exact : rdn (q11EdgeS001G003082P04LogArgument / pow2z q11EdgeS001G003082P04LogK) = q11EdgeS001G003082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G003082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P04LogArgument = N3.frac (268181808194517333033705366924788137615721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391495788360526160541171264687672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268181808194517333033705366924788137615721 : Int) * 1 * (391495788360526160541171264687672100000000 : Int) = (268181808194517333033705366924788137615721 : Int) * 97873947090131540135292816171918025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P04LogArgument / pow2z q11EdgeS001G003082P04LogK) = N3.frac (268181808194517333033705366924788137615721) (391495788360526160541171264687672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391495788360526160541171264687672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753185666958 : Int) * 391495788360526160541171264687672100000000 ≤ (268181808194517333033705366924788137615721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293858895526623047972492354888420477866496 rfl
  have hInt18 : (268181808194517333033705366924788137615721 : Int) * 1099511627776 < ((753185666958 : Int)+1) * 391495788360526160541171264687672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97636892833903112568678909799251622133503 rfl
  have hBridge19 : (rdn (q11EdgeS001G003082P04LogArgument / pow2z q11EdgeS001G003082P04LogK)) = N3.frac (753185666958) 1099511627776 := root129_rdn_cert (753185666958 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P04LogDown = N3.frac (376592833479) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753185666958 : Int) * 549755813888 = (376592833479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G003082P04LogArgument / pow2z q11EdgeS001G003082P04LogK)) = q11EdgeS001G003082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P04LogUp_exact : rup (q11EdgeS001G003082P04LogArgument / pow2z q11EdgeS001G003082P04LogK) = q11EdgeS001G003082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G003082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P04LogArgument = N3.frac (268181808194517333033705366924788137615721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391495788360526160541171264687672100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268181808194517333033705366924788137615721 : Int) * 1 * (391495788360526160541171264687672100000000 : Int) = (268181808194517333033705366924788137615721 : Int) * 97873947090131540135292816171918025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P04LogArgument / pow2z q11EdgeS001G003082P04LogK) = N3.frac (268181808194517333033705366924788137615721) (391495788360526160541171264687672100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391495788360526160541171264687672100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753185666959 : Int)-1) * 391495788360526160541171264687672100000000 < (268181808194517333033705366924788137615721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293858895526623047972492354888420477866495 rfl
  have hInt18 : (268181808194517333033705366924788137615721 : Int) * 1099511627776 ≤ (753185666959 : Int) * 391495788360526160541171264687672100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97636892833903112568678909799251622133504 rfl
  have hBridge19 : (rup (q11EdgeS001G003082P04LogArgument / pow2z q11EdgeS001G003082P04LogK)) = N3.frac (753185666959) 1099511627776 := root129_rup_cert (753185666959 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P04LogUp = N3.frac (753185666959) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753185666959 : Int) * 1099511627776 = (753185666959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G003082P04LogArgument / pow2z q11EdgeS001G003082P04LogK)) = q11EdgeS001G003082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P04LogY_exact : logCoordinate q11EdgeS001G003082P04LogDown = q11EdgeS001G003082P04LogY := by
  have hBridge1 : q11EdgeS001G003082P04LogDown = N3.frac (376592833479) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376592833479 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-173162980409 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082P04LogDown - (1 : Rat)) = N3.frac (-173162980409) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376592833479 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926348647367 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G003082P04LogDown + (1 : Rat)) = N3.frac (926348647367) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-173162980409 : Int) * 549755813888 * (926348647367 : Int) = (-173162980409 : Int) * 549755813888 * (926348647367 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G003082P04LogDown - (1 : Rat)) / (q11EdgeS001G003082P04LogDown + (1 : Rat))) = N3.frac (-173162980409) (926348647367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G003082P04LogDown = ((q11EdgeS001G003082P04LogDown - (1 : Rat)) / (q11EdgeS001G003082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G003082P04LogDown = N3.frac (-173162980409) (926348647367) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G003082P04LogY = N3.frac (-173162980409) (926348647367) := rfl
  have hInt23 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-173162980409 : Int) * 926348647367 = (-173162980409 : Int) * 926348647367 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G003082P04LogDown = q11EdgeS001G003082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G003082P04LogH0 : Rat := ((1631491303126077971125308855868899527310540755011136120571535100137982585644849517064388277039260401337056195990875385799852 : Rat) / 1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785)
def q11EdgeS001G003082P04LogH1 : Rat := ((639760955107282404116706164865663085908951277009507524566191337012974590031624668927961678068035107 : Rat) / 1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065)
def q11EdgeS001G003082P04LogH2 : Rat := ((449140529536437805049104899372319634248719479027087836668444141621157616992 : Rat) / 2189525810876229295810996684788598141426111920500006522620527741575475234585)
def q11EdgeS001G003082P04LogH3 : Rat := ((74938874902981680216778749855613519972783569180815 : Rat) / 510306524978240585269092631062776002458308783509653)
def q11EdgeS001G003082P04LogH4 : Rat := ((9709208741322525136625108 : Rat) / 84954059831388381087236211)
def q11EdgeS001G003082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P04LogP1 : Rat := ((29985417784127717807281 : Rat) / 858121816478670516032689)
def q11EdgeS001G003082P04LogP2 : Rat := ((899125279688682814275570676008904666656612961 : Rat) / 736373051916653081196381863005448776996116570721)
def q11EdgeS001G003082P04LogP3 : Rat := ((26960647151735837951906620440496696185150594278430249264757204769041 : Rat) / 631897780916660691431745074975064398679974580230882113310397616616298769)
def q11EdgeS001G003082P04LogP4 : Rat := ((808426268575252096530339352579970203079386958765903315401018788154528666649092632553187521 : Rat) / 542245271589045854058513756511593331673192867226795289670285603819475875565741997456964994459841)
def q11EdgeS001G003082P04LogP5 : Rat := ((24240999410892374987954914312117137899809080221734407542793558195277198697894090169518205122978218414789332140401 : Rat) / 465312497432962057959776969591534088774712077983678305374146115557846965580336604555098543636273359838155961451853742449)
def q11EdgeS001G003082P04LogP6 : Rat := ((726876494840401751564879260285697363914547449586862684452839044759421079071487766145241944155130340241977887580523719533906434152059681 : Rat) / 399294805527400112698236292021478456477204224100846541715300921260502045471733638226939455738046732596264961496000660453116587662493580670915361)
theorem q11EdgeS001G003082P04LogH6_exact : hsum (q11EdgeS001G003082P04LogY ^ 2) 6 0 = q11EdgeS001G003082P04LogH6 := by
  have hBridge1 : q11EdgeS001G003082P04LogY = N3.frac (-173162980409) (926348647367) := rfl
  have hInt2 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173162980409 : Int) * (-173162980409 : Int) * (858121816478670516032689 : Int) = (29985417784127717807281 : Int) * 926348647367 * 926348647367 := rfl
  have hBridge6 : (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) = N3.frac (29985417784127717807281) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P04LogY ^ 2) = (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) := pow_two q11EdgeS001G003082P04LogY
  have hBridge8 : (q11EdgeS001G003082P04LogY ^ 2) = N3.frac (29985417784127717807281) (858121816478670516032689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G003082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G003082P04LogH5_exact : hsum (q11EdgeS001G003082P04LogY ^ 2) 5 1 = q11EdgeS001G003082P04LogH5 := by
  have hBridge1 : q11EdgeS001G003082P04LogY = N3.frac (-173162980409) (926348647367) := rfl
  have hInt2 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173162980409 : Int) * (-173162980409 : Int) * (858121816478670516032689 : Int) = (29985417784127717807281 : Int) * 926348647367 * 926348647367 := rfl
  have hBridge6 : (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) = N3.frac (29985417784127717807281) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P04LogY ^ 2) = (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) := pow_two q11EdgeS001G003082P04LogY
  have hBridge8 : (q11EdgeS001G003082P04LogY ^ 2) = N3.frac (29985417784127717807281) (858121816478670516032689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29985417784127717807281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 858121816478670516032689 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH6)) = q11EdgeS001G003082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P04LogY ^ 2) 5 0 q11EdgeS001G003082P04LogH6 q11EdgeS001G003082P04LogH5 q11EdgeS001G003082P04LogH6_exact hBridge32
theorem q11EdgeS001G003082P04LogH4_exact : hsum (q11EdgeS001G003082P04LogY ^ 2) 4 2 = q11EdgeS001G003082P04LogH4 := by
  have hBridge1 : q11EdgeS001G003082P04LogY = N3.frac (-173162980409) (926348647367) := rfl
  have hInt2 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173162980409 : Int) * (-173162980409 : Int) * (858121816478670516032689 : Int) = (29985417784127717807281 : Int) * 926348647367 * 926348647367 := rfl
  have hBridge6 : (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) = N3.frac (29985417784127717807281) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P04LogY ^ 2) = (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) := pow_two q11EdgeS001G003082P04LogY
  have hBridge8 : (q11EdgeS001G003082P04LogY ^ 2) = N3.frac (29985417784127717807281) (858121816478670516032689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P04LogH4 = N3.frac (9709208741322525136625108) (84954059831388381087236211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9439339981265375676359579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29985417784127717807281 : Int) * (1 : Int) * (9439339981265375676359579 : Int) = (29985417784127717807281 : Int) * 858121816478670516032689 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH5) = N3.frac (29985417784127717807281) (9439339981265375676359579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9439339981265375676359579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84954059831388381087236211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9439339981265375676359579 + (29985417784127717807281 : Int) * 9) * (84954059831388381087236211 : Int) = (9709208741322525136625108 : Int) * 9 * 9439339981265375676359579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH5)) = N3.frac (9709208741322525136625108) (84954059831388381087236211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84954059831388381087236211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84954059831388381087236211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9709208741322525136625108 : Int) * 84954059831388381087236211 = (9709208741322525136625108 : Int) * 84954059831388381087236211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH5)) = q11EdgeS001G003082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P04LogY ^ 2) 4 1 q11EdgeS001G003082P04LogH5 q11EdgeS001G003082P04LogH4 q11EdgeS001G003082P04LogH5_exact hBridge32
theorem q11EdgeS001G003082P04LogH3_exact : hsum (q11EdgeS001G003082P04LogY ^ 2) 3 3 = q11EdgeS001G003082P04LogH3 := by
  have hBridge1 : q11EdgeS001G003082P04LogY = N3.frac (-173162980409) (926348647367) := rfl
  have hInt2 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173162980409 : Int) * (-173162980409 : Int) * (858121816478670516032689 : Int) = (29985417784127717807281 : Int) * 926348647367 * 926348647367 := rfl
  have hBridge6 : (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) = N3.frac (29985417784127717807281) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P04LogY ^ 2) = (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) := pow_two q11EdgeS001G003082P04LogY
  have hBridge8 : (q11EdgeS001G003082P04LogY ^ 2) = N3.frac (29985417784127717807281) (858121816478670516032689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P04LogH3 = N3.frac (74938874902981680216778749855613519972783569180815) (510306524978240585269092631062776002458308783509653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P04LogH4 = N3.frac (9709208741322525136625108) (84954059831388381087236211) := rfl
  have hInt19 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84954059831388381087236211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72900932139748655038441804437539428922615540501379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29985417784127717807281 : Int) * (9709208741322525136625108 : Int) * (72900932139748655038441804437539428922615540501379 : Int) = (291134680461860739762420774010584435738289811348 : Int) * 858121816478670516032689 * 84954059831388381087236211 := rfl
  have hBridge23 : ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH4) = N3.frac (291134680461860739762420774010584435738289811348) (72900932139748655038441804437539428922615540501379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72900932139748655038441804437539428922615540501379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (510306524978240585269092631062776002458308783509653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72900932139748655038441804437539428922615540501379 + (291134680461860739762420774010584435738289811348 : Int) * 7) * (510306524978240585269092631062776002458308783509653 : Int) = (74938874902981680216778749855613519972783569180815 : Int) * 7 * 72900932139748655038441804437539428922615540501379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH4)) = N3.frac (74938874902981680216778749855613519972783569180815) (510306524978240585269092631062776002458308783509653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (510306524978240585269092631062776002458308783509653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (510306524978240585269092631062776002458308783509653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74938874902981680216778749855613519972783569180815 : Int) * 510306524978240585269092631062776002458308783509653 = (74938874902981680216778749855613519972783569180815 : Int) * 510306524978240585269092631062776002458308783509653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH4)) = q11EdgeS001G003082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P04LogY ^ 2) 3 2 q11EdgeS001G003082P04LogH4 q11EdgeS001G003082P04LogH3 q11EdgeS001G003082P04LogH4_exact hBridge32
theorem q11EdgeS001G003082P04LogH2_exact : hsum (q11EdgeS001G003082P04LogY ^ 2) 2 4 = q11EdgeS001G003082P04LogH2 := by
  have hBridge1 : q11EdgeS001G003082P04LogY = N3.frac (-173162980409) (926348647367) := rfl
  have hInt2 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173162980409 : Int) * (-173162980409 : Int) * (858121816478670516032689 : Int) = (29985417784127717807281 : Int) * 926348647367 * 926348647367 := rfl
  have hBridge6 : (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) = N3.frac (29985417784127717807281) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P04LogY ^ 2) = (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) := pow_two q11EdgeS001G003082P04LogY
  have hBridge8 : (q11EdgeS001G003082P04LogY ^ 2) = N3.frac (29985417784127717807281) (858121816478670516032689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P04LogH2 = N3.frac (449140529536437805049104899372319634248719479027087836668444141621157616992) (2189525810876229295810996684788598141426111920500006522620527741575475234585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P04LogH3 = N3.frac (74938874902981680216778749855613519972783569180815) (510306524978240585269092631062776002458308783509653) := rfl
  have hInt19 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (510306524978240585269092631062776002458308783509653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (437905162175245859162199336957719628285222384100001304524105548315095046917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29985417784127717807281 : Int) * (74938874902981680216778749855613519972783569180815 : Int) * (437905162175245859162199336957719628285222384100001304524105548315095046917 : Int) = (2247073472238389177381112482920001192699418985417306428867718661212514015 : Int) * 858121816478670516032689 * 510306524978240585269092631062776002458308783509653 := rfl
  have hBridge23 : ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH3) = N3.frac (2247073472238389177381112482920001192699418985417306428867718661212514015) (437905162175245859162199336957719628285222384100001304524105548315095046917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (437905162175245859162199336957719628285222384100001304524105548315095046917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2189525810876229295810996684788598141426111920500006522620527741575475234585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 437905162175245859162199336957719628285222384100001304524105548315095046917 + (2247073472238389177381112482920001192699418985417306428867718661212514015 : Int) * 5) * (2189525810876229295810996684788598141426111920500006522620527741575475234585 : Int) = (449140529536437805049104899372319634248719479027087836668444141621157616992 : Int) * 5 * 437905162175245859162199336957719628285222384100001304524105548315095046917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH3)) = N3.frac (449140529536437805049104899372319634248719479027087836668444141621157616992) (2189525810876229295810996684788598141426111920500006522620527741575475234585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2189525810876229295810996684788598141426111920500006522620527741575475234585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2189525810876229295810996684788598141426111920500006522620527741575475234585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (449140529536437805049104899372319634248719479027087836668444141621157616992 : Int) * 2189525810876229295810996684788598141426111920500006522620527741575475234585 = (449140529536437805049104899372319634248719479027087836668444141621157616992 : Int) * 2189525810876229295810996684788598141426111920500006522620527741575475234585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH3)) = q11EdgeS001G003082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P04LogY ^ 2) 2 3 q11EdgeS001G003082P04LogH3 q11EdgeS001G003082P04LogH2 q11EdgeS001G003082P04LogH3_exact hBridge32
theorem q11EdgeS001G003082P04LogH1_exact : hsum (q11EdgeS001G003082P04LogY ^ 2) 1 5 = q11EdgeS001G003082P04LogH1 := by
  have hBridge1 : q11EdgeS001G003082P04LogY = N3.frac (-173162980409) (926348647367) := rfl
  have hInt2 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173162980409 : Int) * (-173162980409 : Int) * (858121816478670516032689 : Int) = (29985417784127717807281 : Int) * 926348647367 * 926348647367 := rfl
  have hBridge6 : (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) = N3.frac (29985417784127717807281) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P04LogY ^ 2) = (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) := pow_two q11EdgeS001G003082P04LogY
  have hBridge8 : (q11EdgeS001G003082P04LogY ^ 2) = N3.frac (29985417784127717807281) (858121816478670516032689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P04LogH1 = N3.frac (639760955107282404116706164865663085908951277009507524566191337012974590031624668927961678068035107) (1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P04LogH2 = N3.frac (449140529536437805049104899372319634248719479027087836668444141621157616992) (2189525810876229295810996684788598141426111920500006522620527741575475234585) := rfl
  have hInt19 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2189525810876229295810996684788598141426111920500006522620527741575475234585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29985417784127717807281 : Int) * (449140529536437805049104899372319634248719479027087836668444141621157616992 : Int) * (1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065 : Int) = (13467666421934442679122776094772787826413515362558964997011464601479953753192661865167109466918752 : Int) * 858121816478670516032689 * 2189525810876229295810996684788598141426111920500006522620527741575475234585 := rfl
  have hBridge23 : ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH2) = N3.frac (13467666421934442679122776094772787826413515362558964997011464601479953753192661865167109466918752) (1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065 + (13467666421934442679122776094772787826413515362558964997011464601479953753192661865167109466918752 : Int) * 3) * (1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065 : Int) = (639760955107282404116706164865663085908951277009507524566191337012974590031624668927961678068035107 : Int) * 3 * 1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH2)) = N3.frac (639760955107282404116706164865663085908951277009507524566191337012974590031624668927961678068035107) (1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (639760955107282404116706164865663085908951277009507524566191337012974590031624668927961678068035107 : Int) * 1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065 = (639760955107282404116706164865663085908951277009507524566191337012974590031624668927961678068035107 : Int) * 1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH2)) = q11EdgeS001G003082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P04LogY ^ 2) 1 4 q11EdgeS001G003082P04LogH2 q11EdgeS001G003082P04LogH1 q11EdgeS001G003082P04LogH2_exact hBridge32
theorem q11EdgeS001G003082P04LogH0_exact : hsum (q11EdgeS001G003082P04LogY ^ 2) 0 6 = q11EdgeS001G003082P04LogH0 := by
  have hBridge1 : q11EdgeS001G003082P04LogY = N3.frac (-173162980409) (926348647367) := rfl
  have hInt2 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173162980409 : Int) * (-173162980409 : Int) * (858121816478670516032689 : Int) = (29985417784127717807281 : Int) * 926348647367 * 926348647367 := rfl
  have hBridge6 : (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) = N3.frac (29985417784127717807281) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P04LogY ^ 2) = (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) := pow_two q11EdgeS001G003082P04LogY
  have hBridge8 : (q11EdgeS001G003082P04LogY ^ 2) = N3.frac (29985417784127717807281) (858121816478670516032689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P04LogH0 = N3.frac (1631491303126077971125308855868899527310540755011136120571535100137982585644849517064388277039260401337056195990875385799852) (1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P04LogH1 = N3.frac (639760955107282404116706164865663085908951277009507524566191337012974590031624668927961678068035107) (1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065) := rfl
  have hInt19 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29985417784127717807281 : Int) * (639760955107282404116706164865663085908951277009507524566191337012974590031624668927961678068035107 : Int) * (1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785 : Int) = (19183499520864440294681656234233909706163404797690792450118809730042849908983182280971823339573209497845789560202168214067 : Int) * 858121816478670516032689 * 1878879866056043884312750166312670894247613284940845678707539617234483908835296021188383705803349065 := rfl
  have hBridge23 : ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH1) = N3.frac (19183499520864440294681656234233909706163404797690792450118809730042849908983182280971823339573209497845789560202168214067) (1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785 + (19183499520864440294681656234233909706163404797690792450118809730042849908983182280971823339573209497845789560202168214067 : Int) * 1) * (1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785 : Int) = (1631491303126077971125308855868899527310540755011136120571535100137982585644849517064388277039260401337056195990875385799852 : Int) * 1 * 1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH1)) = N3.frac (1631491303126077971125308855868899527310540755011136120571535100137982585644849517064388277039260401337056195990875385799852) (1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1631491303126077971125308855868899527310540755011136120571535100137982585644849517064388277039260401337056195990875385799852 : Int) * 1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785 = (1631491303126077971125308855868899527310540755011136120571535100137982585644849517064388277039260401337056195990875385799852 : Int) * 1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P04LogY ^ 2) * q11EdgeS001G003082P04LogH1)) = q11EdgeS001G003082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P04LogY ^ 2) 0 5 q11EdgeS001G003082P04LogH1 q11EdgeS001G003082P04LogH0 q11EdgeS001G003082P04LogH1_exact hBridge32
theorem q11EdgeS001G003082P04LogP0_exact : (q11EdgeS001G003082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P04LogP0 := by
  have hBridge1 : q11EdgeS001G003082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G003082P04LogP1_exact : (q11EdgeS001G003082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P04LogP1 := by
  have hBridge1 : q11EdgeS001G003082P04LogP1 = N3.frac (29985417784127717807281) (858121816478670516032689) := rfl
  have hBridge2 : q11EdgeS001G003082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P04LogY = N3.frac (-173162980409) (926348647367) := rfl
  have hInt4 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173162980409 : Int) * (-173162980409 : Int) * (858121816478670516032689 : Int) = (29985417784127717807281 : Int) * 926348647367 * 926348647367 := rfl
  have hBridge8 : (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) = N3.frac (29985417784127717807281) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P04LogY ^ 2) = (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) := pow_two q11EdgeS001G003082P04LogY
  have hBridge10 : (q11EdgeS001G003082P04LogY ^ 2) = N3.frac (29985417784127717807281) (858121816478670516032689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29985417784127717807281 : Int) * (858121816478670516032689 : Int) = (29985417784127717807281 : Int) * 1 * 858121816478670516032689 := rfl
  have hBridge15 : (q11EdgeS001G003082P04LogP0 * (q11EdgeS001G003082P04LogY ^ 2)) = N3.frac (29985417784127717807281) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29985417784127717807281 : Int) * 858121816478670516032689 = (29985417784127717807281 : Int) * 858121816478670516032689 := rfl
  have hBridge19 : (q11EdgeS001G003082P04LogP0 * (q11EdgeS001G003082P04LogY ^ 2)) = q11EdgeS001G003082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P04LogY ^ 2) 0 q11EdgeS001G003082P04LogP0 q11EdgeS001G003082P04LogP1 q11EdgeS001G003082P04LogP0_exact hBridge19
theorem q11EdgeS001G003082P04LogP2_exact : (q11EdgeS001G003082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P04LogP2 := by
  have hBridge1 : q11EdgeS001G003082P04LogP2 = N3.frac (899125279688682814275570676008904666656612961) (736373051916653081196381863005448776996116570721) := rfl
  have hBridge2 : q11EdgeS001G003082P04LogP1 = N3.frac (29985417784127717807281) (858121816478670516032689) := rfl
  have hBridge3 : q11EdgeS001G003082P04LogY = N3.frac (-173162980409) (926348647367) := rfl
  have hInt4 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173162980409 : Int) * (-173162980409 : Int) * (858121816478670516032689 : Int) = (29985417784127717807281 : Int) * 926348647367 * 926348647367 := rfl
  have hBridge8 : (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) = N3.frac (29985417784127717807281) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P04LogY ^ 2) = (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) := pow_two q11EdgeS001G003082P04LogY
  have hBridge10 : (q11EdgeS001G003082P04LogY ^ 2) = N3.frac (29985417784127717807281) (858121816478670516032689) := hBridge9.trans hBridge8
  have hInt11 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (736373051916653081196381863005448776996116570721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29985417784127717807281 : Int) * (29985417784127717807281 : Int) * (736373051916653081196381863005448776996116570721 : Int) = (899125279688682814275570676008904666656612961 : Int) * 858121816478670516032689 * 858121816478670516032689 := rfl
  have hBridge15 : (q11EdgeS001G003082P04LogP1 * (q11EdgeS001G003082P04LogY ^ 2)) = N3.frac (899125279688682814275570676008904666656612961) (736373051916653081196381863005448776996116570721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (736373051916653081196381863005448776996116570721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (736373051916653081196381863005448776996116570721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (899125279688682814275570676008904666656612961 : Int) * 736373051916653081196381863005448776996116570721 = (899125279688682814275570676008904666656612961 : Int) * 736373051916653081196381863005448776996116570721 := rfl
  have hBridge19 : (q11EdgeS001G003082P04LogP1 * (q11EdgeS001G003082P04LogY ^ 2)) = q11EdgeS001G003082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P04LogY ^ 2) 1 q11EdgeS001G003082P04LogP1 q11EdgeS001G003082P04LogP2 q11EdgeS001G003082P04LogP1_exact hBridge19
theorem q11EdgeS001G003082P04LogP3_exact : (q11EdgeS001G003082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P04LogP3 := by
  have hBridge1 : q11EdgeS001G003082P04LogP3 = N3.frac (26960647151735837951906620440496696185150594278430249264757204769041) (631897780916660691431745074975064398679974580230882113310397616616298769) := rfl
  have hBridge2 : q11EdgeS001G003082P04LogP2 = N3.frac (899125279688682814275570676008904666656612961) (736373051916653081196381863005448776996116570721) := rfl
  have hBridge3 : q11EdgeS001G003082P04LogY = N3.frac (-173162980409) (926348647367) := rfl
  have hInt4 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173162980409 : Int) * (-173162980409 : Int) * (858121816478670516032689 : Int) = (29985417784127717807281 : Int) * 926348647367 * 926348647367 := rfl
  have hBridge8 : (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) = N3.frac (29985417784127717807281) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P04LogY ^ 2) = (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) := pow_two q11EdgeS001G003082P04LogY
  have hBridge10 : (q11EdgeS001G003082P04LogY ^ 2) = N3.frac (29985417784127717807281) (858121816478670516032689) := hBridge9.trans hBridge8
  have hInt11 : (736373051916653081196381863005448776996116570721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (631897780916660691431745074975064398679974580230882113310397616616298769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (899125279688682814275570676008904666656612961 : Int) * (29985417784127717807281 : Int) * (631897780916660691431745074975064398679974580230882113310397616616298769 : Int) = (26960647151735837951906620440496696185150594278430249264757204769041 : Int) * 736373051916653081196381863005448776996116570721 * 858121816478670516032689 := rfl
  have hBridge15 : (q11EdgeS001G003082P04LogP2 * (q11EdgeS001G003082P04LogY ^ 2)) = N3.frac (26960647151735837951906620440496696185150594278430249264757204769041) (631897780916660691431745074975064398679974580230882113310397616616298769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (631897780916660691431745074975064398679974580230882113310397616616298769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (631897780916660691431745074975064398679974580230882113310397616616298769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26960647151735837951906620440496696185150594278430249264757204769041 : Int) * 631897780916660691431745074975064398679974580230882113310397616616298769 = (26960647151735837951906620440496696185150594278430249264757204769041 : Int) * 631897780916660691431745074975064398679974580230882113310397616616298769 := rfl
  have hBridge19 : (q11EdgeS001G003082P04LogP2 * (q11EdgeS001G003082P04LogY ^ 2)) = q11EdgeS001G003082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P04LogY ^ 2) 2 q11EdgeS001G003082P04LogP2 q11EdgeS001G003082P04LogP3 q11EdgeS001G003082P04LogP2_exact hBridge19
theorem q11EdgeS001G003082P04LogP4_exact : (q11EdgeS001G003082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P04LogP4 := by
  have hBridge1 : q11EdgeS001G003082P04LogP4 = N3.frac (808426268575252096530339352579970203079386958765903315401018788154528666649092632553187521) (542245271589045854058513756511593331673192867226795289670285603819475875565741997456964994459841) := rfl
  have hBridge2 : q11EdgeS001G003082P04LogP3 = N3.frac (26960647151735837951906620440496696185150594278430249264757204769041) (631897780916660691431745074975064398679974580230882113310397616616298769) := rfl
  have hBridge3 : q11EdgeS001G003082P04LogY = N3.frac (-173162980409) (926348647367) := rfl
  have hInt4 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173162980409 : Int) * (-173162980409 : Int) * (858121816478670516032689 : Int) = (29985417784127717807281 : Int) * 926348647367 * 926348647367 := rfl
  have hBridge8 : (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) = N3.frac (29985417784127717807281) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P04LogY ^ 2) = (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) := pow_two q11EdgeS001G003082P04LogY
  have hBridge10 : (q11EdgeS001G003082P04LogY ^ 2) = N3.frac (29985417784127717807281) (858121816478670516032689) := hBridge9.trans hBridge8
  have hInt11 : (631897780916660691431745074975064398679974580230882113310397616616298769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (542245271589045854058513756511593331673192867226795289670285603819475875565741997456964994459841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26960647151735837951906620440496696185150594278430249264757204769041 : Int) * (29985417784127717807281 : Int) * (542245271589045854058513756511593331673192867226795289670285603819475875565741997456964994459841 : Int) = (808426268575252096530339352579970203079386958765903315401018788154528666649092632553187521 : Int) * 631897780916660691431745074975064398679974580230882113310397616616298769 * 858121816478670516032689 := rfl
  have hBridge15 : (q11EdgeS001G003082P04LogP3 * (q11EdgeS001G003082P04LogY ^ 2)) = N3.frac (808426268575252096530339352579970203079386958765903315401018788154528666649092632553187521) (542245271589045854058513756511593331673192867226795289670285603819475875565741997456964994459841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (542245271589045854058513756511593331673192867226795289670285603819475875565741997456964994459841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (542245271589045854058513756511593331673192867226795289670285603819475875565741997456964994459841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (808426268575252096530339352579970203079386958765903315401018788154528666649092632553187521 : Int) * 542245271589045854058513756511593331673192867226795289670285603819475875565741997456964994459841 = (808426268575252096530339352579970203079386958765903315401018788154528666649092632553187521 : Int) * 542245271589045854058513756511593331673192867226795289670285603819475875565741997456964994459841 := rfl
  have hBridge19 : (q11EdgeS001G003082P04LogP3 * (q11EdgeS001G003082P04LogY ^ 2)) = q11EdgeS001G003082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P04LogY ^ 2) 3 q11EdgeS001G003082P04LogP3 q11EdgeS001G003082P04LogP4 q11EdgeS001G003082P04LogP3_exact hBridge19
theorem q11EdgeS001G003082P04LogP5_exact : (q11EdgeS001G003082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P04LogP5 := by
  have hBridge1 : q11EdgeS001G003082P04LogP5 = N3.frac (24240999410892374987954914312117137899809080221734407542793558195277198697894090169518205122978218414789332140401) (465312497432962057959776969591534088774712077983678305374146115557846965580336604555098543636273359838155961451853742449) := rfl
  have hBridge2 : q11EdgeS001G003082P04LogP4 = N3.frac (808426268575252096530339352579970203079386958765903315401018788154528666649092632553187521) (542245271589045854058513756511593331673192867226795289670285603819475875565741997456964994459841) := rfl
  have hBridge3 : q11EdgeS001G003082P04LogY = N3.frac (-173162980409) (926348647367) := rfl
  have hInt4 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173162980409 : Int) * (-173162980409 : Int) * (858121816478670516032689 : Int) = (29985417784127717807281 : Int) * 926348647367 * 926348647367 := rfl
  have hBridge8 : (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) = N3.frac (29985417784127717807281) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P04LogY ^ 2) = (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) := pow_two q11EdgeS001G003082P04LogY
  have hBridge10 : (q11EdgeS001G003082P04LogY ^ 2) = N3.frac (29985417784127717807281) (858121816478670516032689) := hBridge9.trans hBridge8
  have hInt11 : (542245271589045854058513756511593331673192867226795289670285603819475875565741997456964994459841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (465312497432962057959776969591534088774712077983678305374146115557846965580336604555098543636273359838155961451853742449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (808426268575252096530339352579970203079386958765903315401018788154528666649092632553187521 : Int) * (29985417784127717807281 : Int) * (465312497432962057959776969591534088774712077983678305374146115557846965580336604555098543636273359838155961451853742449 : Int) = (24240999410892374987954914312117137899809080221734407542793558195277198697894090169518205122978218414789332140401 : Int) * 542245271589045854058513756511593331673192867226795289670285603819475875565741997456964994459841 * 858121816478670516032689 := rfl
  have hBridge15 : (q11EdgeS001G003082P04LogP4 * (q11EdgeS001G003082P04LogY ^ 2)) = N3.frac (24240999410892374987954914312117137899809080221734407542793558195277198697894090169518205122978218414789332140401) (465312497432962057959776969591534088774712077983678305374146115557846965580336604555098543636273359838155961451853742449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (465312497432962057959776969591534088774712077983678305374146115557846965580336604555098543636273359838155961451853742449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (465312497432962057959776969591534088774712077983678305374146115557846965580336604555098543636273359838155961451853742449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24240999410892374987954914312117137899809080221734407542793558195277198697894090169518205122978218414789332140401 : Int) * 465312497432962057959776969591534088774712077983678305374146115557846965580336604555098543636273359838155961451853742449 = (24240999410892374987954914312117137899809080221734407542793558195277198697894090169518205122978218414789332140401 : Int) * 465312497432962057959776969591534088774712077983678305374146115557846965580336604555098543636273359838155961451853742449 := rfl
  have hBridge19 : (q11EdgeS001G003082P04LogP4 * (q11EdgeS001G003082P04LogY ^ 2)) = q11EdgeS001G003082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P04LogY ^ 2) 4 q11EdgeS001G003082P04LogP4 q11EdgeS001G003082P04LogP5 q11EdgeS001G003082P04LogP4_exact hBridge19
theorem q11EdgeS001G003082P04LogP6_exact : (q11EdgeS001G003082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P04LogP6 := by
  have hBridge1 : q11EdgeS001G003082P04LogP6 = N3.frac (726876494840401751564879260285697363914547449586862684452839044759421079071487766145241944155130340241977887580523719533906434152059681) (399294805527400112698236292021478456477204224100846541715300921260502045471733638226939455738046732596264961496000660453116587662493580670915361) := rfl
  have hBridge2 : q11EdgeS001G003082P04LogP5 = N3.frac (24240999410892374987954914312117137899809080221734407542793558195277198697894090169518205122978218414789332140401) (465312497432962057959776969591534088774712077983678305374146115557846965580336604555098543636273359838155961451853742449) := rfl
  have hBridge3 : q11EdgeS001G003082P04LogY = N3.frac (-173162980409) (926348647367) := rfl
  have hInt4 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173162980409 : Int) * (-173162980409 : Int) * (858121816478670516032689 : Int) = (29985417784127717807281 : Int) * 926348647367 * 926348647367 := rfl
  have hBridge8 : (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) = N3.frac (29985417784127717807281) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P04LogY ^ 2) = (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) := pow_two q11EdgeS001G003082P04LogY
  have hBridge10 : (q11EdgeS001G003082P04LogY ^ 2) = N3.frac (29985417784127717807281) (858121816478670516032689) := hBridge9.trans hBridge8
  have hInt11 : (465312497432962057959776969591534088774712077983678305374146115557846965580336604555098543636273359838155961451853742449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (399294805527400112698236292021478456477204224100846541715300921260502045471733638226939455738046732596264961496000660453116587662493580670915361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24240999410892374987954914312117137899809080221734407542793558195277198697894090169518205122978218414789332140401 : Int) * (29985417784127717807281 : Int) * (399294805527400112698236292021478456477204224100846541715300921260502045471733638226939455738046732596264961496000660453116587662493580670915361 : Int) = (726876494840401751564879260285697363914547449586862684452839044759421079071487766145241944155130340241977887580523719533906434152059681 : Int) * 465312497432962057959776969591534088774712077983678305374146115557846965580336604555098543636273359838155961451853742449 * 858121816478670516032689 := rfl
  have hBridge15 : (q11EdgeS001G003082P04LogP5 * (q11EdgeS001G003082P04LogY ^ 2)) = N3.frac (726876494840401751564879260285697363914547449586862684452839044759421079071487766145241944155130340241977887580523719533906434152059681) (399294805527400112698236292021478456477204224100846541715300921260502045471733638226939455738046732596264961496000660453116587662493580670915361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (399294805527400112698236292021478456477204224100846541715300921260502045471733638226939455738046732596264961496000660453116587662493580670915361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (399294805527400112698236292021478456477204224100846541715300921260502045471733638226939455738046732596264961496000660453116587662493580670915361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (726876494840401751564879260285697363914547449586862684452839044759421079071487766145241944155130340241977887580523719533906434152059681 : Int) * 399294805527400112698236292021478456477204224100846541715300921260502045471733638226939455738046732596264961496000660453116587662493580670915361 = (726876494840401751564879260285697363914547449586862684452839044759421079071487766145241944155130340241977887580523719533906434152059681 : Int) * 399294805527400112698236292021478456477204224100846541715300921260502045471733638226939455738046732596264961496000660453116587662493580670915361 := rfl
  have hBridge19 : (q11EdgeS001G003082P04LogP5 * (q11EdgeS001G003082P04LogY ^ 2)) = q11EdgeS001G003082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P04LogY ^ 2) 5 q11EdgeS001G003082P04LogP5 q11EdgeS001G003082P04LogP6 q11EdgeS001G003082P04LogP5_exact hBridge19
def q11EdgeS001G003082P04LogPositive : QI := ⟨((1108290944547 : Rat) / 1099511627776), ((1108290946101 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G003082P04LogPositive_exact : logPos q11EdgeS001G003082P04LogArgument q11EdgeS001G003082P04LogK = q11EdgeS001G003082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G003082P04LogArgument q11EdgeS001G003082P04LogK q11EdgeS001G003082P04LogDown q11EdgeS001G003082P04LogUp q11EdgeS001G003082P04LogY q11EdgeS001G003082P04LogH0 q11EdgeS001G003082P04LogP6 q11EdgeS001G003082P04LogPositive
    q11EdgeS001G003082P04LogDown_exact q11EdgeS001G003082P04LogUp_exact q11EdgeS001G003082P04LogY_exact q11EdgeS001G003082P04LogH0_exact q11EdgeS001G003082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P04LogDown = N3.frac (376592833479) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G003082P04LogUp = N3.frac (753185666959) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082P04LogY = N3.frac (-173162980409) (926348647367) := rfl
  have hBridge7 : q11EdgeS001G003082P04LogH0 = N3.frac (1631491303126077971125308855868899527310540755011136120571535100137982585644849517064388277039260401337056195990875385799852) (1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785) := rfl
  have hBridge8 : q11EdgeS001G003082P04LogP6 = N3.frac (726876494840401751564879260285697363914547449586862684452839044759421079071487766145241944155130340241977887580523719533906434152059681) (399294805527400112698236292021478456477204224100846541715300921260502045471733638226939455738046732596264961496000660453116587662493580670915361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376592833479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376592833478 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G003082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926348647367 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926348647366 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-173162980409 : Int) * 1 < (0 : Int) * 926348647367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173162980408 rfl
  have hBridge16 : q11EdgeS001G003082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G003082P04LogY) = N3.frac (173162980409) (926348647367) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-173162980409) (926348647367))
  have hInt18 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1493559153008948240354157658357811571431156621308476728442079467763713830836171211614529814787757212991267200950364453569785612036878095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-173162980409 : Int) * (1631491303126077971125308855868899527310540755011136120571535100137982585644849517064388277039260401337056195990875385799852 : Int) * (1493559153008948240354157658357811571431156621308476728442079467763713830836171211614529814787757212991267200950364453569785612036878095 : Int) = (-282513896560674920170978325092900453520064529219189432623360994428249331674802241555173778408518713400578139472100018774020088671099468 : Int) * 926348647367 * 1612307803605213530830627199634665617604377350213445328121416290407939735735866334783416453699687191839210406430673217585785 := rfl
  have hBridge22 : (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogH0) = N3.frac (-282513896560674920170978325092900453520064529219189432623360994428249331674802241555173778408518713400578139472100018774020088671099468) (1493559153008948240354157658357811571431156621308476728442079467763713830836171211614529814787757212991267200950364453569785612036878095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1493559153008948240354157658357811571431156621308476728442079467763713830836171211614529814787757212991267200950364453569785612036878095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1493559153008948240354157658357811571431156621308476728442079467763713830836171211614529814787757212991267200950364453569785612036878095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-282513896560674920170978325092900453520064529219189432623360994428249331674802241555173778408518713400578139472100018774020088671099468 : Int) * (1493559153008948240354157658357811571431156621308476728442079467763713830836171211614529814787757212991267200950364453569785612036878095 : Int) = (-565027793121349840341956650185800907040129058438378865246721988856498663349604483110347556817037426801156278944200037548040177342198936 : Int) * 1 * 1493559153008948240354157658357811571431156621308476728442079467763713830836171211614529814787757212991267200950364453569785612036878095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogH0)) = N3.frac (-565027793121349840341956650185800907040129058438378865246721988856498663349604483110347556817037426801156278944200037548040177342198936) (1493559153008948240354157658357811571431156621308476728442079467763713830836171211614529814787757212991267200950364453569785612036878095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (399294805527400112698236292021478456477204224100846541715300921260502045471733638226939455738046732596264961496000660453116587662493580670915361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (369886203000976409454214549760646182269189112865637935717608748417035042466077183204039089003142757419183995198156548590883200300701608772822941020092504487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173162980409 : Int) * (726876494840401751564879260285697363914547449586862684452839044759421079071487766145241944155130340241977887580523719533906434152059681 : Int) * (369886203000976409454214549760646182269189112865637935717608748417035042466077183204039089003142757419183995198156548590883200300701608772822941020092504487 : Int) = (125868100235811078087918472441302624370437723562910818171680116392105906433437675959491704224299907164163121266517433255609650468312159068001789529 : Int) * 926348647367 * 399294805527400112698236292021478456477204224100846541715300921260502045471733638226939455738046732596264961496000660453116587662493580670915361 := rfl
  have hBridge32 : ((-q11EdgeS001G003082P04LogY) * q11EdgeS001G003082P04LogP6) = N3.frac (125868100235811078087918472441302624370437723562910818171680116392105906433437675959491704224299907164163121266517433255609650468312159068001789529) (369886203000976409454214549760646182269189112865637935717608748417035042466077183204039089003142757419183995198156548590883200300701608772822941020092504487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926348647367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-173162980409 : Int) * (-173162980409 : Int) * (858121816478670516032689 : Int) = (29985417784127717807281 : Int) * 926348647367 * 926348647367 := rfl
  have hBridge37 : (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) = N3.frac (29985417784127717807281) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G003082P04LogY ^ 2) = (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogY) := pow_two q11EdgeS001G003082P04LogY
  have hBridge39 : (q11EdgeS001G003082P04LogY ^ 2) = N3.frac (29985417784127717807281) (858121816478670516032689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 858121816478670516032689 - (29985417784127717807281 : Int) * 1) * (858121816478670516032689 : Int) = (828136398694542798225408 : Int) * 1 * 858121816478670516032689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G003082P04LogY ^ 2)) = N3.frac (828136398694542798225408) (858121816478670516032689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (369886203000976409454214549760646182269189112865637935717608748417035042466077183204039089003142757419183995198156548590883200300701608772822941020092504487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (858121816478670516032689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (356961240464675905045118493209450749165492136443850487616686245844025472974049353797312763458835702265461885309637069133088150741230997619883358304247742464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (828136398694542798225408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (125868100235811078087918472441302624370437723562910818171680116392105906433437675959491704224299907164163121266517433255609650468312159068001789529 : Int) * 858121816478670516032689 * (356961240464675905045118493209450749165492136443850487616686245844025472974049353797312763458835702265461885309637069133088150741230997619883358304247742464 : Int) = (125868100235811078087918472441302624370437723562910818171680116392105906433437675959491704224299907164163121266517433255609650468312159068001789529 : Int) * 369886203000976409454214549760646182269189112865637935717608748417035042466077183204039089003142757419183995198156548590883200300701608772822941020092504487 * (828136398694542798225408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G003082P04LogY) * q11EdgeS001G003082P04LogP6) / ((1 : Rat) - (q11EdgeS001G003082P04LogY ^ 2))) = N3.frac (125868100235811078087918472441302624370437723562910818171680116392105906433437675959491704224299907164163121266517433255609650468312159068001789529) (356961240464675905045118493209450749165492136443850487616686245844025472974049353797312763458835702265461885309637069133088150741230997619883358304247742464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (356961240464675905045118493209450749165492136443850487616686245844025472974049353797312763458835702265461885309637069133088150741230997619883358304247742464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (178480620232337952522559246604725374582746068221925243808343122922012736487024676898656381729417851132730942654818534566544075370615498809941679152123871232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (125868100235811078087918472441302624370437723562910818171680116392105906433437675959491704224299907164163121266517433255609650468312159068001789529 : Int) * (178480620232337952522559246604725374582746068221925243808343122922012736487024676898656381729417851132730942654818534566544075370615498809941679152123871232 : Int) = (125868100235811078087918472441302624370437723562910818171680116392105906433437675959491704224299907164163121266517433255609650468312159068001789529 : Int) * 1 * 356961240464675905045118493209450749165492136443850487616686245844025472974049353797312763458835702265461885309637069133088150741230997619883358304247742464 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G003082P04LogY) * q11EdgeS001G003082P04LogP6) / ((1 : Rat) - (q11EdgeS001G003082P04LogY ^ 2)))) = N3.frac (125868100235811078087918472441302624370437723562910818171680116392105906433437675959491704224299907164163121266517433255609650468312159068001789529) (178480620232337952522559246604725374582746068221925243808343122922012736487024676898656381729417851132730942654818534566544075370615498809941679152123871232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G003082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G003082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G003082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G003082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753185666959 : Int) * 549755813888 - (376592833479 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G003082P04LogUp - q11EdgeS001G003082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753185666958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376592833479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (753185666958 : Int) = (1 : Int) * 1099511627776 * (376592833479 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G003082P04LogUp - q11EdgeS001G003082P04LogDown) / q11EdgeS001G003082P04LogDown) = N3.frac (1) (753185666958) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1493559153008948240354157658357811571431156621308476728442079467763713830836171211614529814787757212991267200950364453569785612036878095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (178480620232337952522559246604725374582746068221925243808343122922012736487024676898656381729417851132730942654818534566544075370615498809941679152123871232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-565027793121349840341956650185800907040129058438378865246721988856498663349604483110347556817037426801156278944200037548040177342198936 : Int) * 178480620232337952522559246604725374582746068221925243808343122922012736487024676898656381729417851132730942654818534566544075370615498809941679152123871232 - (125868100235811078087918472441302624370437723562910818171680116392105906433437675959491704224299907164163121266517433255609650468312159068001789529 : Int) * 1493559153008948240354157658357811571431156621308476728442079467763713830836171211614529814787757212991267200950364453569785612036878095) * (206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960 : Int) = (-77986680438350958803743849357690546891020942208182358016453046257626917046916752523606359538491902021633825049298922729505461893233307375861913852944284533643 : Int) * 1493559153008948240354157658357811571431156621308476728442079467763713830836171211614529814787757212991267200950364453569785612036878095 * 178480620232337952522559246604725374582746068221925243808343122922012736487024676898656381729417851132730942654818534566544075370615498809941679152123871232 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P04LogY) * q11EdgeS001G003082P04LogP6) / ((1 : Rat) - (q11EdgeS001G003082P04LogY ^ 2))))) = N3.frac (-77986680438350958803743849357690546891020942208182358016453046257626917046916752523606359538491902021633825049298922729505461893233307375861913852944284533643) (206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G003082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19659530293307336346011727316709309353167696838028302821982985208027335228206014806551754083392869764166282536155262701450195985132303345249427740164096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-77986680438350958803743849357690546891020942208182358016453046257626917046916752523606359538491902021633825049298922729505461893233307375861913852944284533643 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960) * (19659530293307336346011727316709309353167696838028302821982985208027335228206014806551754083392869764166282536155262701450195985132303345249427740164096000000000000000000000 : Int) = (19816506572293927695938321423156951923570266193102076226936911663564719402320911025282640317381073306923975894309626770843408466100961218926922253532074981166297365650137189 : Int) * 206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P04LogY) * q11EdgeS001G003082P04LogP6) / ((1 : Rat) - (q11EdgeS001G003082P04LogY ^ 2))))) + ((q11EdgeS001G003082P04LogK : Rat) * L2.lo)) = N3.frac (19816506572293927695938321423156951923570266193102076226936911663564719402320911025282640317381073306923975894309626770843408466100961218926922253532074981166297365650137189) (19659530293307336346011727316709309353167696838028302821982985208027335228206014806551754083392869764166282536155262701450195985132303345249427740164096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1493559153008948240354157658357811571431156621308476728442079467763713830836171211614529814787757212991267200950364453569785612036878095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (178480620232337952522559246604725374582746068221925243808343122922012736487024676898656381729417851132730942654818534566544075370615498809941679152123871232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-565027793121349840341956650185800907040129058438378865246721988856498663349604483110347556817037426801156278944200037548040177342198936 : Int) * 178480620232337952522559246604725374582746068221925243808343122922012736487024676898656381729417851132730942654818534566544075370615498809941679152123871232 + (125868100235811078087918472441302624370437723562910818171680116392105906433437675959491704224299907164163121266517433255609650468312159068001789529 : Int) * 1493559153008948240354157658357811571431156621308476728442079467763713830836171211614529814787757212991267200950364453569785612036878095) * (206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960 : Int) = (-77986680147595647259020258974598875551611879912471216586129056281045848181152108662365328072066065263501039500082112603850191072775014794060826405860150721653 : Int) * 1493559153008948240354157658357811571431156621308476728442079467763713830836171211614529814787757212991267200950364453569785612036878095 * 178480620232337952522559246604725374582746068221925243808343122922012736487024676898656381729417851132730942654818534566544075370615498809941679152123871232 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P04LogY) * q11EdgeS001G003082P04LogP6) / ((1 : Rat) - (q11EdgeS001G003082P04LogY ^ 2))))) = N3.frac (-77986680147595647259020258974598875551611879912471216586129056281045848181152108662365328072066065263501039500082112603850191072775014794060826405860150721653) (206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753185666958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-77986680147595647259020258974598875551611879912471216586129056281045848181152108662365328072066065263501039500082112603850191072775014794060826405860150721653 : Int) * 753185666958 + (1 : Int) * 206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960) * (206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960 : Int) = (-77986680147321949649769490219924620422000157597146323333692842338593120529129570543583707520055778291216011045213393714818541987020854168677157696997696060533 : Int) * 206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960 * 753185666958 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P04LogY) * q11EdgeS001G003082P04LogP6) / ((1 : Rat) - (q11EdgeS001G003082P04LogY ^ 2))))) + ((q11EdgeS001G003082P04LogUp - q11EdgeS001G003082P04LogDown) / q11EdgeS001G003082P04LogDown)) = N3.frac (-77986680147321949649769490219924620422000157597146323333692842338593120529129570543583707520055778291216011045213393714818541987020854168677157696997696060533) (206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G003082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19659530293307336346011727316709309353167696838028302821982985208027335228206014806551754083392869764166282536155262701450195985132303345249427740164096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-77986680147321949649769490219924620422000157597146323333692842338593120529129570543583707520055778291216011045213393714818541987020854168677157696997696060533 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960) * (19659530293307336346011727316709309353167696838028302821982985208027335228206014806551754083392869764166282536155262701450195985132303345249427740164096000000000000000000000 : Int) = (19816506600048616831908117543848501905578999605910775863209947412678416819674012240070362088594714543615804645480785013145685876965322411824096418309135516154792742126559131 : Int) * 206145116368350335163555929828457807643071708796323656598636306974924710642513501817948120897477618058304238766315407424358407053060901125482639420703071272960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P04LogY) * q11EdgeS001G003082P04LogP6) / ((1 : Rat) - (q11EdgeS001G003082P04LogY ^ 2))))) + ((q11EdgeS001G003082P04LogUp - q11EdgeS001G003082P04LogDown) / q11EdgeS001G003082P04LogDown)) + ((q11EdgeS001G003082P04LogK : Rat) * L2.hi)) = N3.frac (19816506600048616831908117543848501905578999605910775863209947412678416819674012240070362088594714543615804645480785013145685876965322411824096418309135516154792742126559131) (19659530293307336346011727316709309353167696838028302821982985208027335228206014806551754083392869764166282536155262701450195985132303345249427740164096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19659530293307336346011727316709309353167696838028302821982985208027335228206014806551754083392869764166282536155262701450195985132303345249427740164096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108290944547 : Int) * 19659530293307336346011727316709309353167696838028302821982985208027335228206014806551754083392869764166282536155262701450195985132303345249427740164096000000000000000000000 ≤ (19816506572293927695938321423156951923570266193102076226936911663564719402320911025282640317381073306923975894309626770843408466100961218926922253532074981166297365650137189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16750911795632087497630831365069388384353571509767849897020054106702767471869928715641339577157581068976289321906003922179542512373271513160283352655647456843009195102961664 rfl
  have hInt115 : (19816506572293927695938321423156951923570266193102076226936911663564719402320911025282640317381073306923975894309626770843408466100961218926922253532074981166297365650137189 : Int) * 1099511627776 < ((1108290944547 : Int)+1) * 19659530293307336346011727316709309353167696838028302821982985208027335228206014806551754083392869764166282536155262701450195985132303345249427740164096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2908618497675248848380895951639920968814125328260452924962931101324567756336086090910414506235288695189993214249258779270653472759031832089144387508448543156990804897038335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P04LogY) * q11EdgeS001G003082P04LogP6) / ((1 : Rat) - (q11EdgeS001G003082P04LogY ^ 2))))) + ((q11EdgeS001G003082P04LogK : Rat) * L2.lo))) = N3.frac (1108290944547) 1099511627776 := root129_rdn_cert (1108290944547 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19659530293307336346011727316709309353167696838028302821982985208027335228206014806551754083392869764166282536155262701450195985132303345249427740164096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108290946101 : Int)-1) * 19659530293307336346011727316709309353167696838028302821982985208027335228206014806551754083392869764166282536155262701450195985132303345249427740164096000000000000000000000 < (19816506600048616831908117543848501905578999605910775863209947412678416819674012240070362088594714543615804645480785013145685876965322411824096418309135516154792742126559131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2103796596352267173834584042397951880253487224238237842485022692086704100859901106471783279141164797176976049839086421413699950683271645398075847504512279483637927726022655 rfl
  have hInt119 : (19816506600048616831908117543848501905578999605910775863209947412678416819674012240070362088594714543615804645480785013145685876965322411824096418309135516154792742126559131 : Int) * 1099511627776 ≤ (1108290946101 : Int) * 19659530293307336346011727316709309353167696838028302821982985208027335228206014806551754083392869764166282536155262701450195985132303345249427740164096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17555733696955069172177143274311357472914209613790064979497962515940631127346113700079970804251704966989306486316176280036496034449031699851351892659583720516362072273977344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P04LogY) * q11EdgeS001G003082P04LogP6) / ((1 : Rat) - (q11EdgeS001G003082P04LogY ^ 2))))) + ((q11EdgeS001G003082P04LogUp - q11EdgeS001G003082P04LogDown) / q11EdgeS001G003082P04LogDown)) + ((q11EdgeS001G003082P04LogK : Rat) * L2.hi))) = N3.frac (1108290946101) 1099511627776 := root129_rup_cert (1108290946101 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G003082P04LogPositive.lo = N3.frac (1108290944547) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G003082P04LogPositive.hi = N3.frac (1108290946101) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108290944547 : Int) * 1099511627776 = (1108290944547 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P04LogY) * q11EdgeS001G003082P04LogP6) / ((1 : Rat) - (q11EdgeS001G003082P04LogY ^ 2))))) + ((q11EdgeS001G003082P04LogK : Rat) * L2.lo))) = q11EdgeS001G003082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108290946101 : Int) * 1099511627776 = (1108290946101 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G003082P04LogY * q11EdgeS001G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P04LogY) * q11EdgeS001G003082P04LogP6) / ((1 : Rat) - (q11EdgeS001G003082P04LogY ^ 2))))) + ((q11EdgeS001G003082P04LogUp - q11EdgeS001G003082P04LogDown) / q11EdgeS001G003082P04LogDown)) + ((q11EdgeS001G003082P04LogK : Rat) * L2.hi))) = q11EdgeS001G003082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G003082P04LogValue : QI := ⟨((1108290944547 : Rat) / 1099511627776), ((1108290946101 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G003082P04LogValue_exact : logI q11EdgeS001G003082P04LogArgument = q11EdgeS001G003082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G003082P04LogArgument q11EdgeS001G003082P04LogK q11EdgeS001G003082P04LogPositive q11EdgeS001G003082P04LogValue q11EdgeS001G003082P04LogK_exact q11EdgeS001G003082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P04LogArgument = N3.frac (268181808194517333033705366924788137615721) (97873947090131540135292816171918025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97873947090131540135292816171918025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97873947090131540135292816171918024999999 rfl
  have hInt7 : (0 : Int) * 97873947090131540135292816171918025000000 < (268181808194517333033705366924788137615721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268181808194517333033705366924788137615720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G003082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P04LogPositive.lo = N3.frac (1108290944547) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G003082P04LogPositive.hi = N3.frac (1108290946101) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G003082P04LogValue.lo = N3.frac (1108290944547) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G003082P04LogValue.hi = N3.frac (1108290946101) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1108290944547 : Int) * 1099511627776 = (1108290944547 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G003082P04LogPositive.lo = q11EdgeS001G003082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1108290946101 : Int) * 1099511627776 = (1108290946101 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G003082P04LogPositive.hi = q11EdgeS001G003082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G003082P04AtanMagnitude : Rat := ((517311621077417889811 : Rat) / 23885034912500000000)
def q11EdgeS001G003082P04AtanReduced : Rat := ((23885034912500000000 : Rat) / 517311621077417889811)
def q11EdgeS001G003082P04AtanRatio : Rat := ((23885034912500000000 : Rat) / 517311621077417889811)
def q11EdgeS001G003082P04AtanDown : Rat := ((12691515397 : Rat) / 274877906944)
def q11EdgeS001G003082P04AtanUp : Rat := ((50766061589 : Rat) / 1099511627776)
def q11EdgeS001G003082P04AtanIndex : Nat := 0
theorem q11EdgeS001G003082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G003082P04AtanArgument = q11EdgeS001G003082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G003082P04AtanArgument = N3.frac (517311621077417889811) (23885034912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (0 : Int) * 23885034912500000000 ≤ (517311621077417889811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517311621077417889811 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G003082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G003082P04AtanMagnitude = N3.frac (517311621077417889811) (23885034912500000000) := rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517311621077417889811 : Int) * 23885034912500000000 = (517311621077417889811 : Int) * 23885034912500000000 := rfl
  have hBridge11 : q11EdgeS001G003082P04AtanArgument = q11EdgeS001G003082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G003082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G003082P04AtanMagnitude = q11EdgeS001G003082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G003082P04AtanMagnitude = N3.frac (517311621077417889811) (23885034912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (1 : Int) * 23885034912500000000 < (517311621077417889811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 493426586164917889810 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G003082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (517311621077417889811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517311621077417889811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 23885034912500000000 * (517311621077417889811 : Int) = (23885034912500000000 : Int) * 1 * (517311621077417889811 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G003082P04AtanMagnitude) = N3.frac (23885034912500000000) (517311621077417889811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G003082P04AtanReduced = N3.frac (23885034912500000000) (517311621077417889811) := rfl
  have hInt14 : (517311621077417889811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (517311621077417889811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (23885034912500000000 : Int) * 517311621077417889811 = (23885034912500000000 : Int) * 517311621077417889811 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G003082P04AtanMagnitude) = q11EdgeS001G003082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G003082P04AtanIndex_exact : atIdx q11EdgeS001G003082P04AtanReduced = q11EdgeS001G003082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G003082P04AtanReduced = N3.frac (23885034912500000000) (517311621077417889811) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (517311621077417889811 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517311621077417889810 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (23885034912500000000 : Int) * 8 < (1 : Int) * 517311621077417889811 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326231341777417889810 rfl
  have hBridge13 : q11EdgeS001G003082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G003082P04AtanIndex]
theorem q11EdgeS001G003082P04AtanRatio_exact : (q11EdgeS001G003082P04AtanReduced - (q11EdgeS001G003082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G003082P04AtanReduced * ((q11EdgeS001G003082P04AtanIndex : Rat) / 4)) = q11EdgeS001G003082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G003082P04AtanReduced = N3.frac (23885034912500000000) (517311621077417889811) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G003082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G003082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G003082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G003082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (517311621077417889811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (517311621077417889811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((23885034912500000000 : Int) * 1 - (0 : Int) * 517311621077417889811) * (517311621077417889811 : Int) = (23885034912500000000 : Int) * 517311621077417889811 * 1 := rfl
  have hBridge16 : (q11EdgeS001G003082P04AtanReduced - ((q11EdgeS001G003082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (23885034912500000000) (517311621077417889811) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (517311621077417889811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23885034912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 517311621077417889811 * 1 := rfl
  have hBridge22 : (q11EdgeS001G003082P04AtanReduced * ((q11EdgeS001G003082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G003082P04AtanReduced * ((q11EdgeS001G003082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (517311621077417889811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (517311621077417889811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23885034912500000000 : Int) * 1 * (517311621077417889811 : Int) = (23885034912500000000 : Int) * 517311621077417889811 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P04AtanReduced - ((q11EdgeS001G003082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P04AtanReduced * ((q11EdgeS001G003082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23885034912500000000) (517311621077417889811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G003082P04AtanRatio = N3.frac (23885034912500000000) (517311621077417889811) := rfl
  have hInt35 : (517311621077417889811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (517311621077417889811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23885034912500000000 : Int) * 517311621077417889811 = (23885034912500000000 : Int) * 517311621077417889811 := rfl
  have hBridge38 : ((q11EdgeS001G003082P04AtanReduced - ((q11EdgeS001G003082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P04AtanReduced * ((q11EdgeS001G003082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G003082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G003082P04AtanDown_exact : rdn q11EdgeS001G003082P04AtanRatio = q11EdgeS001G003082P04AtanDown := by
  have hBridge1 : q11EdgeS001G003082P04AtanRatio = N3.frac (23885034912500000000) (517311621077417889811) := rfl
  have hInt2 : 0 < (517311621077417889811 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50766061588 : Int) * 517311621077417889811 ≤ (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325149219441776320132 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 < ((50766061588 : Int)+1) * 517311621077417889811 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192162401635641569678 rfl
  have hBridge5 : (rdn q11EdgeS001G003082P04AtanRatio) = N3.frac (50766061588) 1099511627776 := root129_rdn_cert (50766061588 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P04AtanDown = N3.frac (12691515397) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50766061588 : Int) * 274877906944 = (12691515397 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G003082P04AtanRatio) = q11EdgeS001G003082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G003082P04AtanUp_exact : rup q11EdgeS001G003082P04AtanRatio = q11EdgeS001G003082P04AtanUp := by
  have hBridge1 : q11EdgeS001G003082P04AtanRatio = N3.frac (23885034912500000000) (517311621077417889811) := rfl
  have hInt2 : 0 < (517311621077417889811 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50766061589 : Int)-1) * 517311621077417889811 < (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325149219441776320131 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 ≤ (50766061589 : Int) * 517311621077417889811 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192162401635641569679 rfl
  have hBridge5 : (rup q11EdgeS001G003082P04AtanRatio) = N3.frac (50766061589) 1099511627776 := root129_rup_cert (50766061589 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P04AtanUp = N3.frac (50766061589) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50766061589 : Int) * 1099511627776 = (50766061589 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G003082P04AtanRatio) = q11EdgeS001G003082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G003082P04AtanH0 : Rat := ((775176468329545900345255223866892891811399540990728109862828650865432006356106363291214277217832914419784660860680183 : Rat) / (315 * 2 ^ 380))
def q11EdgeS001G003082P04AtanH1 : Rat := ((3417849792479892617260647215879190991759843047171961697752240291344876414366049450195604092273 : Rat) / (315 * 2 ^ 304))
def q11EdgeS001G003082P04AtanH2 : Rat := ((27134313939330821277915639080820336046176770440923544140715189593531623 : Rat) / (315 * 2 ^ 228))
def q11EdgeS001G003082P04AtanH3 : Rat := ((51295872382386333284057062553662247900689003469 : Rat) / (63 * 2 ^ 152))
def q11EdgeS001G003082P04AtanH4 : Rat := ((75426075447036996818365 : Rat) / (9 * 2 ^ 76))
def q11EdgeS001G003082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P04AtanP1 : Rat := ((161074563072288067609 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G003082P04AtanP2 : Rat := ((25945014868928506805693824452643354976881 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G003082P04AtanP3 : Rat := ((4179081933916676500931272858865654405941442441336360359947529 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G003082P04AtanP4 : Rat := ((673143796548921303182393049847447363030149585572631103483375770614701552044488161 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G003082P04AtanP5 : Rat := ((108426342913938671307001833838884016311367682435534880101050218205173836984735708375297835358168077049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G003082P04AtanP6 : Rat := ((17464725810388748896735375965717032294670653164852162306691646935275447056869350858597058413192908959100609271103633205841 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G003082P04AtanH6_exact : hsum (-q11EdgeS001G003082P04AtanDown ^ 2) 6 0 = q11EdgeS001G003082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G003082P04AtanDown = N3.frac (12691515397) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12691515397 : Int) * (12691515397 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (161074563072288067609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P04AtanDown ^ 2) = (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) := pow_two q11EdgeS001G003082P04AtanDown
  have hBridge8 : (q11EdgeS001G003082P04AtanDown ^ 2) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P04AtanDown ^ 2)) = N3.frac (-161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G003082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G003082P04AtanH5_exact : hsum (-q11EdgeS001G003082P04AtanDown ^ 2) 5 1 = q11EdgeS001G003082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G003082P04AtanDown = N3.frac (12691515397) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12691515397 : Int) * (12691515397 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (161074563072288067609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P04AtanDown ^ 2) = (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) := pow_two q11EdgeS001G003082P04AtanDown
  have hBridge8 : (q11EdgeS001G003082P04AtanDown ^ 2) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P04AtanDown ^ 2)) = N3.frac (-161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-161074563072288067609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH6)) = q11EdgeS001G003082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P04AtanDown ^ 2) 5 0 q11EdgeS001G003082P04AtanH6 q11EdgeS001G003082P04AtanH5 q11EdgeS001G003082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c0f070cab8fca766 : q11EdgeS001G003082P04AtanH4 = N3.frac (75426075447036996818365) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P04AtanH4_exact : hsum (-q11EdgeS001G003082P04AtanDown ^ 2) 4 2 = q11EdgeS001G003082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G003082P04AtanDown = N3.frac (12691515397) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12691515397 : Int) * (12691515397 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (161074563072288067609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P04AtanDown ^ 2) = (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) := pow_two q11EdgeS001G003082P04AtanDown
  have hBridge8 : (q11EdgeS001G003082P04AtanDown ^ 2) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P04AtanDown ^ 2)) = N3.frac (-161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P04AtanH4 = N3.frac (75426075447036996818365) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c0f070cab8fca766
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-161074563072288067609 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-14643142097480733419 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH5) = N3.frac (-14643142097480733419) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-14643142097480733419 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75426075447036996818365 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH5)) = N3.frac (75426075447036996818365) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75426075447036996818365 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75426075447036996818365 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH5)) = q11EdgeS001G003082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P04AtanDown ^ 2) 4 1 q11EdgeS001G003082P04AtanH5 q11EdgeS001G003082P04AtanH4 q11EdgeS001G003082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0bc3a80be15069bd : q11EdgeS001G003082P04AtanH3 = N3.frac (51295872382386333284057062553662247900689003469) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P04AtanH3_exact : hsum (-q11EdgeS001G003082P04AtanDown ^ 2) 3 3 = q11EdgeS001G003082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G003082P04AtanDown = N3.frac (12691515397) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12691515397 : Int) * (12691515397 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (161074563072288067609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P04AtanDown ^ 2) = (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) := pow_two q11EdgeS001G003082P04AtanDown
  have hBridge8 : (q11EdgeS001G003082P04AtanDown ^ 2) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P04AtanDown ^ 2)) = N3.frac (-161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P04AtanH3 = N3.frac (51295872382386333284057062553662247900689003469) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0bc3a80be15069bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P04AtanH4 = N3.frac (75426075447036996818365) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c0f070cab8fca766
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-161074563072288067609 : Int) * (75426075447036996818365 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-12149222146888919148747478074225287012839285 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH4) = N3.frac (-12149222146888919148747478074225287012839285) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-12149222146888919148747478074225287012839285 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51295872382386333284057062553662247900689003469 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH4)) = N3.frac (51295872382386333284057062553662247900689003469) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51295872382386333284057062553662247900689003469 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51295872382386333284057062553662247900689003469 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH4)) = q11EdgeS001G003082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P04AtanDown ^ 2) 3 2 q11EdgeS001G003082P04AtanH4 q11EdgeS001G003082P04AtanH3 q11EdgeS001G003082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_91cd5040c7bc5886 : q11EdgeS001G003082P04AtanH2 = N3.frac (27134313939330821277915639080820336046176770440923544140715189593531623) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P04AtanH2_exact : hsum (-q11EdgeS001G003082P04AtanDown ^ 2) 2 4 = q11EdgeS001G003082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G003082P04AtanDown = N3.frac (12691515397) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12691515397 : Int) * (12691515397 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (161074563072288067609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P04AtanDown ^ 2) = (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) := pow_two q11EdgeS001G003082P04AtanDown
  have hBridge8 : (q11EdgeS001G003082P04AtanDown ^ 2) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P04AtanDown ^ 2)) = N3.frac (-161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P04AtanH2 = N3.frac (27134313939330821277915639080820336046176770440923544140715189593531623) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_91cd5040c7bc5886
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P04AtanH3 = N3.frac (51295872382386333284057062553662247900689003469) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0bc3a80be15069bd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-161074563072288067609 : Int) * (51295872382386333284057062553662247900689003469 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-8262460231404727021742425379090334569894227399470584047449907535621 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH3) = N3.frac (-8262460231404727021742425379090334569894227399470584047449907535621) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-8262460231404727021742425379090334569894227399470584047449907535621 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27134313939330821277915639080820336046176770440923544140715189593531623 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH3)) = N3.frac (27134313939330821277915639080820336046176770440923544140715189593531623) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27134313939330821277915639080820336046176770440923544140715189593531623 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27134313939330821277915639080820336046176770440923544140715189593531623 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH3)) = q11EdgeS001G003082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P04AtanDown ^ 2) 2 3 q11EdgeS001G003082P04AtanH3 q11EdgeS001G003082P04AtanH2 q11EdgeS001G003082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_78acb24418fcef7b : q11EdgeS001G003082P04AtanH1 = N3.frac (3417849792479892617260647215879190991759843047171961697752240291344876414366049450195604092273) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P04AtanH1_exact : hsum (-q11EdgeS001G003082P04AtanDown ^ 2) 1 5 = q11EdgeS001G003082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G003082P04AtanDown = N3.frac (12691515397) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12691515397 : Int) * (12691515397 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (161074563072288067609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P04AtanDown ^ 2) = (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) := pow_two q11EdgeS001G003082P04AtanDown
  have hBridge8 : (q11EdgeS001G003082P04AtanDown ^ 2) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P04AtanDown ^ 2)) = N3.frac (-161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P04AtanH1 = N3.frac (3417849792479892617260647215879190991759843047171961697752240291344876414366049450195604092273) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_78acb24418fcef7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P04AtanH2 = N3.frac (27134313939330821277915639080820336046176770440923544140715189593531623) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_91cd5040c7bc5886
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-161074563072288067609 : Int) * (27134313939330821277915639080820336046176770440923544140715189593531623 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-4370647762044007670341540648564318806623854186811203316475663570484169236356216192503499407 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH2) = N3.frac (-4370647762044007670341540648564318806623854186811203316475663570484169236356216192503499407) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-4370647762044007670341540648564318806623854186811203316475663570484169236356216192503499407 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3417849792479892617260647215879190991759843047171961697752240291344876414366049450195604092273 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH2)) = N3.frac (3417849792479892617260647215879190991759843047171961697752240291344876414366049450195604092273) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3417849792479892617260647215879190991759843047171961697752240291344876414366049450195604092273 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3417849792479892617260647215879190991759843047171961697752240291344876414366049450195604092273 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH2)) = q11EdgeS001G003082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P04AtanDown ^ 2) 1 4 q11EdgeS001G003082P04AtanH2 q11EdgeS001G003082P04AtanH1 q11EdgeS001G003082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_211b9150315b3fbc : q11EdgeS001G003082P04AtanH0 = N3.frac (775176468329545900345255223866892891811399540990728109862828650865432006356106363291214277217832914419784660860680183) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P04AtanH0_exact : hsum (-q11EdgeS001G003082P04AtanDown ^ 2) 0 6 = q11EdgeS001G003082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G003082P04AtanDown = N3.frac (12691515397) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12691515397 : Int) * (12691515397 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (161074563072288067609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P04AtanDown ^ 2) = (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) := pow_two q11EdgeS001G003082P04AtanDown
  have hBridge8 : (q11EdgeS001G003082P04AtanDown ^ 2) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P04AtanDown ^ 2)) = N3.frac (-161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P04AtanH0 = N3.frac (775176468329545900345255223866892891811399540990728109862828650865432006356106363291214277217832914419784660860680183) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_211b9150315b3fbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P04AtanH1 = N3.frac (3417849792479892617260647215879190991759843047171961697752240291344876414366049450195604092273) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_78acb24418fcef7b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-161074563072288067609 : Int) * (3417849792479892617260647215879190991759843047171961697752240291344876414366049450195604092273 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-550528661970409146488378104684504976107825896560371412403375530655641020244970621004089675213862258595827698485257 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH1) = N3.frac (-550528661970409146488378104684504976107825896560371412403375530655641020244970621004089675213862258595827698485257) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-550528661970409146488378104684504976107825896560371412403375530655641020244970621004089675213862258595827698485257 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (775176468329545900345255223866892891811399540990728109862828650865432006356106363291214277217832914419784660860680183 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH1)) = N3.frac (775176468329545900345255223866892891811399540990728109862828650865432006356106363291214277217832914419784660860680183) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (775176468329545900345255223866892891811399540990728109862828650865432006356106363291214277217832914419784660860680183 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (775176468329545900345255223866892891811399540990728109862828650865432006356106363291214277217832914419784660860680183 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P04AtanDown ^ 2)) * q11EdgeS001G003082P04AtanH1)) = q11EdgeS001G003082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P04AtanDown ^ 2) 0 5 q11EdgeS001G003082P04AtanH1 q11EdgeS001G003082P04AtanH0 q11EdgeS001G003082P04AtanH1_exact hBridge33
theorem q11EdgeS001G003082P04AtanP0_exact : (q11EdgeS001G003082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G003082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8d0ab14657f63b8c : q11EdgeS001G003082P04AtanP1 = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P04AtanP1_exact : (q11EdgeS001G003082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G003082P04AtanP1 = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8d0ab14657f63b8c
  have hBridge2 : q11EdgeS001G003082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P04AtanDown = N3.frac (12691515397) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12691515397 : Int) * (12691515397 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (161074563072288067609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P04AtanDown ^ 2) = (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) := pow_two q11EdgeS001G003082P04AtanDown
  have hBridge10 : (q11EdgeS001G003082P04AtanDown ^ 2) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (161074563072288067609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (161074563072288067609 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P04AtanP0 * (q11EdgeS001G003082P04AtanDown ^ 2)) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161074563072288067609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (161074563072288067609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P04AtanP0 * (q11EdgeS001G003082P04AtanDown ^ 2)) = q11EdgeS001G003082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P04AtanDown ^ 2) 0 q11EdgeS001G003082P04AtanP0 q11EdgeS001G003082P04AtanP1 q11EdgeS001G003082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_996b0fb8630900b2 : q11EdgeS001G003082P04AtanP2 = N3.frac (25945014868928506805693824452643354976881) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P04AtanP2_exact : (q11EdgeS001G003082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G003082P04AtanP2 = N3.frac (25945014868928506805693824452643354976881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_996b0fb8630900b2
  have hBridge2 : q11EdgeS001G003082P04AtanP1 = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8d0ab14657f63b8c
  have hBridge3 : q11EdgeS001G003082P04AtanDown = N3.frac (12691515397) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12691515397 : Int) * (12691515397 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (161074563072288067609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P04AtanDown ^ 2) = (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) := pow_two q11EdgeS001G003082P04AtanDown
  have hBridge10 : (q11EdgeS001G003082P04AtanDown ^ 2) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161074563072288067609 : Int) * (161074563072288067609 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (25945014868928506805693824452643354976881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P04AtanP1 * (q11EdgeS001G003082P04AtanDown ^ 2)) = N3.frac (25945014868928506805693824452643354976881) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25945014868928506805693824452643354976881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (25945014868928506805693824452643354976881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P04AtanP1 * (q11EdgeS001G003082P04AtanDown ^ 2)) = q11EdgeS001G003082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P04AtanDown ^ 2) 1 q11EdgeS001G003082P04AtanP1 q11EdgeS001G003082P04AtanP2 q11EdgeS001G003082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_17907998eea59c11 : q11EdgeS001G003082P04AtanP3 = N3.frac (4179081933916676500931272858865654405941442441336360359947529) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P04AtanP3_exact : (q11EdgeS001G003082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G003082P04AtanP3 = N3.frac (4179081933916676500931272858865654405941442441336360359947529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_17907998eea59c11
  have hBridge2 : q11EdgeS001G003082P04AtanP2 = N3.frac (25945014868928506805693824452643354976881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_996b0fb8630900b2
  have hBridge3 : q11EdgeS001G003082P04AtanDown = N3.frac (12691515397) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12691515397 : Int) * (12691515397 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (161074563072288067609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P04AtanDown ^ 2) = (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) := pow_two q11EdgeS001G003082P04AtanDown
  have hBridge10 : (q11EdgeS001G003082P04AtanDown ^ 2) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25945014868928506805693824452643354976881 : Int) * (161074563072288067609 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (4179081933916676500931272858865654405941442441336360359947529 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P04AtanP2 * (q11EdgeS001G003082P04AtanDown ^ 2)) = N3.frac (4179081933916676500931272858865654405941442441336360359947529) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4179081933916676500931272858865654405941442441336360359947529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (4179081933916676500931272858865654405941442441336360359947529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P04AtanP2 * (q11EdgeS001G003082P04AtanDown ^ 2)) = q11EdgeS001G003082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P04AtanDown ^ 2) 2 q11EdgeS001G003082P04AtanP2 q11EdgeS001G003082P04AtanP3 q11EdgeS001G003082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7444f0def1fcee99 : q11EdgeS001G003082P04AtanP4 = N3.frac (673143796548921303182393049847447363030149585572631103483375770614701552044488161) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P04AtanP4_exact : (q11EdgeS001G003082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G003082P04AtanP4 = N3.frac (673143796548921303182393049847447363030149585572631103483375770614701552044488161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7444f0def1fcee99
  have hBridge2 : q11EdgeS001G003082P04AtanP3 = N3.frac (4179081933916676500931272858865654405941442441336360359947529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_17907998eea59c11
  have hBridge3 : q11EdgeS001G003082P04AtanDown = N3.frac (12691515397) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12691515397 : Int) * (12691515397 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (161074563072288067609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P04AtanDown ^ 2) = (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) := pow_two q11EdgeS001G003082P04AtanDown
  have hBridge10 : (q11EdgeS001G003082P04AtanDown ^ 2) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4179081933916676500931272858865654405941442441336360359947529 : Int) * (161074563072288067609 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (673143796548921303182393049847447363030149585572631103483375770614701552044488161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P04AtanP3 * (q11EdgeS001G003082P04AtanDown ^ 2)) = N3.frac (673143796548921303182393049847447363030149585572631103483375770614701552044488161) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (673143796548921303182393049847447363030149585572631103483375770614701552044488161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (673143796548921303182393049847447363030149585572631103483375770614701552044488161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P04AtanP3 * (q11EdgeS001G003082P04AtanDown ^ 2)) = q11EdgeS001G003082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P04AtanDown ^ 2) 3 q11EdgeS001G003082P04AtanP3 q11EdgeS001G003082P04AtanP4 q11EdgeS001G003082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_06eae3735ddff979 : q11EdgeS001G003082P04AtanP5 = N3.frac (108426342913938671307001833838884016311367682435534880101050218205173836984735708375297835358168077049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P04AtanP5_exact : (q11EdgeS001G003082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G003082P04AtanP5 = N3.frac (108426342913938671307001833838884016311367682435534880101050218205173836984735708375297835358168077049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_06eae3735ddff979
  have hBridge2 : q11EdgeS001G003082P04AtanP4 = N3.frac (673143796548921303182393049847447363030149585572631103483375770614701552044488161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7444f0def1fcee99
  have hBridge3 : q11EdgeS001G003082P04AtanDown = N3.frac (12691515397) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12691515397 : Int) * (12691515397 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (161074563072288067609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P04AtanDown ^ 2) = (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) := pow_two q11EdgeS001G003082P04AtanDown
  have hBridge10 : (q11EdgeS001G003082P04AtanDown ^ 2) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (673143796548921303182393049847447363030149585572631103483375770614701552044488161 : Int) * (161074563072288067609 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (108426342913938671307001833838884016311367682435534880101050218205173836984735708375297835358168077049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P04AtanP4 * (q11EdgeS001G003082P04AtanDown ^ 2)) = N3.frac (108426342913938671307001833838884016311367682435534880101050218205173836984735708375297835358168077049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108426342913938671307001833838884016311367682435534880101050218205173836984735708375297835358168077049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (108426342913938671307001833838884016311367682435534880101050218205173836984735708375297835358168077049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P04AtanP4 * (q11EdgeS001G003082P04AtanDown ^ 2)) = q11EdgeS001G003082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P04AtanDown ^ 2) 4 q11EdgeS001G003082P04AtanP4 q11EdgeS001G003082P04AtanP5 q11EdgeS001G003082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1b8ff22e096424ca : q11EdgeS001G003082P04AtanP6 = N3.frac (17464725810388748896735375965717032294670653164852162306691646935275447056869350858597058413192908959100609271103633205841) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P04AtanP6_exact : (q11EdgeS001G003082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G003082P04AtanP6 = N3.frac (17464725810388748896735375965717032294670653164852162306691646935275447056869350858597058413192908959100609271103633205841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1b8ff22e096424ca
  have hBridge2 : q11EdgeS001G003082P04AtanP5 = N3.frac (108426342913938671307001833838884016311367682435534880101050218205173836984735708375297835358168077049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_06eae3735ddff979
  have hBridge3 : q11EdgeS001G003082P04AtanDown = N3.frac (12691515397) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12691515397 : Int) * (12691515397 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (161074563072288067609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P04AtanDown ^ 2) = (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanDown) := pow_two q11EdgeS001G003082P04AtanDown
  have hBridge10 : (q11EdgeS001G003082P04AtanDown ^ 2) = N3.frac (161074563072288067609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108426342913938671307001833838884016311367682435534880101050218205173836984735708375297835358168077049 : Int) * (161074563072288067609 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (17464725810388748896735375965717032294670653164852162306691646935275447056869350858597058413192908959100609271103633205841 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P04AtanP5 * (q11EdgeS001G003082P04AtanDown ^ 2)) = N3.frac (17464725810388748896735375965717032294670653164852162306691646935275447056869350858597058413192908959100609271103633205841) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17464725810388748896735375965717032294670653164852162306691646935275447056869350858597058413192908959100609271103633205841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (17464725810388748896735375965717032294670653164852162306691646935275447056869350858597058413192908959100609271103633205841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P04AtanP5 * (q11EdgeS001G003082P04AtanDown ^ 2)) = q11EdgeS001G003082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P04AtanDown ^ 2) 5 q11EdgeS001G003082P04AtanP5 q11EdgeS001G003082P04AtanP6 q11EdgeS001G003082P04AtanP5_exact hBridge19
def q11EdgeS001G003082P04AtanSeries : QI := ⟨((9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713 : Rat) / (4095 * 2 ^ 494)), ((9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS001G003082P04AtanShifted : QI := ⟨((9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713 : Rat) / (4095 * 2 ^ 494)), ((9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS001G003082P04AtanPositive : QI := ⟨((6090797742225360216842027890029047544910242968188520479058739240456231783764316202681090326587923977040029837284171826627827550512616772958418369931414954484453233733 : Rat) / (78105926513671875 * 2 ^ 494)), ((6090797742228993525892636313771874370592629367001701190680949882867394060421323094366446368493915942289670176780719372282976835689386955656997929474709969409088793531 : Rat) / (78105926513671875 * 2 ^ 494))⟩
def q11EdgeS001G003082P04AtanValue : QI := ⟨((838189396475 : Rat) / 549755813888), ((209547349119 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_d4d59e8a875d677f : q11EdgeS001G003082P04AtanSeries.lo = N3.frac (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9e2d29a2a6c48d9 : q11EdgeS001G003082P04AtanSeries.hi = N3.frac (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P04AtanSeries_exact : atser q11EdgeS001G003082P04AtanRatio = q11EdgeS001G003082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G003082P04AtanRatio q11EdgeS001G003082P04AtanDown q11EdgeS001G003082P04AtanUp q11EdgeS001G003082P04AtanH0 q11EdgeS001G003082P04AtanP6 q11EdgeS001G003082P04AtanSeries
    q11EdgeS001G003082P04AtanDown_exact q11EdgeS001G003082P04AtanUp_exact q11EdgeS001G003082P04AtanH0_exact q11EdgeS001G003082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P04AtanDown = N3.frac (12691515397) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G003082P04AtanUp = N3.frac (50766061589) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082P04AtanH0 = N3.frac (775176468329545900345255223866892891811399540990728109862828650865432006356106363291214277217832914419784660860680183) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_211b9150315b3fbc
  have hBridge7 : q11EdgeS001G003082P04AtanP6 = N3.frac (17464725810388748896735375965717032294670653164852162306691646935275447056869350858597058413192908959100609271103633205841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1b8ff22e096424ca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (12691515397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12691515397 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G003082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (12691515397 : Int) * (775176468329545900345255223866892891811399540990728109862828650865432006356106363291214277217832914419784660860680183 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (9838164083196514664250034289601353014974232494602558440564797380431367683725125774680121594136352756332080344737745814437277651 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanH0) = N3.frac (9838164083196514664250034289601353014974232494602558440564797380431367683725125774680121594136352756332080344737745814437277651) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12691515397 : Int) * (17464725810388748896735375965717032294670653164852162306691646935275447056869350858597058413192908959100609271103633205841 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (221653836526932109178483787103481459512958835685767997144120073210336198758315701039279736669946191985644625836292708014571521833877 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanP6) = N3.frac (221653836526932109178483787103481459512958835685767997144120073210336198758315701039279736669946191985644625836292708014571521833877) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (221653836526932109178483787103481459512958835685767997144120073210336198758315701039279736669946191985644625836292708014571521833877 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (221653836526932109178483787103481459512958835685767997144120073210336198758315701039279736669946191985644625836292708014571521833877 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanP6) / (13 : Rat)) = N3.frac (221653836526932109178483787103481459512958835685767997144120073210336198758315701039279736669946191985644625836292708014571521833877) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((9838164083196514664250034289601353014974232494602558440564797380431367683725125774680121594136352756332080344737745814437277651 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (221653836526932109178483787103481459512958835685767997144120073210336198758315701039279736669946191985644625836292708014571521833877 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanH0) - ((q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanP6) / (13 : Rat))) = N3.frac (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((9838164083196514664250034289601353014974232494602558440564797380431367683725125774680121594136352756332080344737745814437277651 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (221653836526932109178483787103481459512958835685767997144120073210336198758315701039279736669946191985644625836292708014571521833877 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (9663558594447512125667145333003406102495281348061888331531329660238508498645214293708044823833304939246552699202951676395867853915218795282844398555223 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanH0) + ((q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanP6) / (13 : Rat))) = N3.frac (9663558594447512125667145333003406102495281348061888331531329660238508498645214293708044823833304939246552699202951676395867853915218795282844398555223) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50766061589 : Int) * 274877906944 - (12691515397 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G003082P04AtanUp - q11EdgeS001G003082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((9663558594447512125667145333003406102495281348061888331531329660238508498645214293708044823833304939246552699202951676395867853915218795282844398555223 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanH0) + ((q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P04AtanUp - q11EdgeS001G003082P04AtanDown)) = N3.frac (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G003082P04AtanSeries.lo = N3.frac (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d4d59e8a875d677f
  have hBridge52 : q11EdgeS001G003082P04AtanSeries.hi = N3.frac (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b9e2d29a2a6c48d9
  have hInt53 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanH0) - ((q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanP6) / (13 : Rat))) = q11EdgeS001G003082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanH0) + ((q11EdgeS001G003082P04AtanDown * q11EdgeS001G003082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P04AtanUp - q11EdgeS001G003082P04AtanDown)) = q11EdgeS001G003082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2ecc6d5113ed5074 : q11EdgeS001G003082P04AtanShifted.lo = N3.frac (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ca172c6d1172d43 : q11EdgeS001G003082P04AtanShifted.hi = N3.frac (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P04AtanShifted_exact : atanS q11EdgeS001G003082P04AtanReduced = q11EdgeS001G003082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G003082P04AtanReduced q11EdgeS001G003082P04AtanRatio q11EdgeS001G003082P04AtanIndex q11EdgeS001G003082P04AtanSeries q11EdgeS001G003082P04AtanShifted
    q11EdgeS001G003082P04AtanIndex_exact q11EdgeS001G003082P04AtanRatio_exact q11EdgeS001G003082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P04AtanSeries.lo = N3.frac (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d4d59e8a875d677f
  have hBridge5 : q11EdgeS001G003082P04AtanSeries.hi = N3.frac (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b9e2d29a2a6c48d9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G003082P04AtanSeries.lo) = N3.frac (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G003082P04AtanSeries.hi) = N3.frac (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G003082P04AtanShifted.lo = N3.frac (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2ecc6d5113ed5074
  have hBridge17 : q11EdgeS001G003082P04AtanShifted.hi = N3.frac (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6ca172c6d1172d43
  have hInt18 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G003082P04AtanSeries.lo) = q11EdgeS001G003082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G003082P04AtanSeries.hi) = q11EdgeS001G003082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G003082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3794e1fef639a52f : q11EdgeS001G003082P04AtanPositive.lo = N3.frac (6090797742225360216842027890029047544910242968188520479058739240456231783764316202681090326587923977040029837284171826627827550512616772958418369931414954484453233733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2e0f196242687fe : q11EdgeS001G003082P04AtanPositive.hi = N3.frac (6090797742228993525892636313771874370592629367001701190680949882867394060421323094366446368493915942289670176780719372282976835689386955656997929474709969409088793531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G003082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P04AtanPositive_exact : atanP q11EdgeS001G003082P04AtanMagnitude = q11EdgeS001G003082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G003082P04AtanMagnitude q11EdgeS001G003082P04AtanReduced q11EdgeS001G003082P04AtanShifted q11EdgeS001G003082P04AtanPositive
    q11EdgeS001G003082P04AtanReduced_exact q11EdgeS001G003082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P04AtanMagnitude = N3.frac (517311621077417889811) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (1 : Int) * 23885034912500000000 < (517311621077417889811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 493426586164917889810 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G003082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G003082P04AtanShifted.lo = N3.frac (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2ecc6d5113ed5074
  have hBridge24 : q11EdgeS001G003082P04AtanShifted.hi = N3.frac (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6ca172c6d1172d43
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (9663558594638002018530537986878572886066569576425290659340261977477081450046476238336804151578633089817615854465116318058438093828039543677671727599703 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6090797742225360216842027890029047544910242968188520479058739240456231783764316202681090326587923977040029837284171826627827550512616772958418369931414954484453233733 : Int) * 100000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P04AtanShifted.hi) = N3.frac (6090797742225360216842027890029047544910242968188520479058739240456231783764316202681090326587923977040029837284171826627827550512616772958418369931414954484453233733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (9663558594447511986025228321036177320050495472868568838367263178204670297849568171196239606094413284500318597136850725439753577050812746102785643212713 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (6090797742228993525892636313771874370592629367001701190680949882867394060421323094366446368493915942289670176780719372282976835689386955656997929474709969409088793531 : Int) * 200000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P04AtanShifted.lo) = N3.frac (6090797742228993525892636313771874370592629367001701190680949882867394060421323094366446368493915942289670176780719372282976835689386955656997929474709969409088793531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G003082P04AtanPositive.lo = N3.frac (6090797742225360216842027890029047544910242968188520479058739240456231783764316202681090326587923977040029837284171826627827550512616772958418369931414954484453233733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3794e1fef639a52f
  have hBridge46 : q11EdgeS001G003082P04AtanPositive.hi = N3.frac (6090797742228993525892636313771874370592629367001701190680949882867394060421323094366446368493915942289670176780719372282976835689386955656997929474709969409088793531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c2e0f196242687fe
  have hInt47 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (6090797742225360216842027890029047544910242968188520479058739240456231783764316202681090326587923977040029837284171826627827550512616772958418369931414954484453233733 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6090797742225360216842027890029047544910242968188520479058739240456231783764316202681090326587923977040029837284171826627827550512616772958418369931414954484453233733 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P04AtanShifted.hi) = q11EdgeS001G003082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (6090797742228993525892636313771874370592629367001701190680949882867394060421323094366446368493915942289670176780719372282976835689386955656997929474709969409088793531 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (6090797742228993525892636313771874370592629367001701190680949882867394060421323094366446368493915942289670176780719372282976835689386955656997929474709969409088793531 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P04AtanShifted.lo) = q11EdgeS001G003082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G003082P04AtanValue_exact : atanI q11EdgeS001G003082P04AtanArgument = q11EdgeS001G003082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G003082P04AtanArgument q11EdgeS001G003082P04AtanMagnitude q11EdgeS001G003082P04AtanPositive q11EdgeS001G003082P04AtanValue
    q11EdgeS001G003082P04AtanMagnitude_exact q11EdgeS001G003082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P04AtanArgument = N3.frac (517311621077417889811) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (0 : Int) * 23885034912500000000 ≤ (517311621077417889811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517311621077417889811 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G003082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P04AtanPositive.lo = N3.frac (6090797742225360216842027890029047544910242968188520479058739240456231783764316202681090326587923977040029837284171826627827550512616772958418369931414954484453233733) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3794e1fef639a52f
  have hBridge10 : q11EdgeS001G003082P04AtanPositive.hi = N3.frac (6090797742228993525892636313771874370592629367001701190680949882867394060421323094366446368493915942289670176780719372282976835689386955656997929474709969409088793531) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c2e0f196242687fe
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1676378792950 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) ≤ (6090797742225360216842027890029047544910242968188520479058739240456231783764316202681090326587923977040029837284171826627827550512616772958418369931414954484453233733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1593193615706380673165607718476542807986694611626653163772708936079819414903423419301089841361736979670271456888711418574943107404860448711237764110125907117822967808 rfl
  have hInt13 : (6090797742225360216842027890029047544910242968188520479058739240456231783764316202681090326587923977040029837284171826627827550512616772958418369931414954484453233733 : Int) * 1099511627776 < ((1676378792950 : Int)+1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2401668982276115635430529986524399698900964574064927105842368485690773482117495397696614374902325402173319569030713619161575473972228778891655445489874092882177032191 rfl
  have hBridge14 : (rdn q11EdgeS001G003082P04AtanPositive.lo) = N3.frac (1676378792950) 1099511627776 := root129_rdn_cert (1676378792950 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1676378792952 : Int)-1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) < (6090797742228993525892636313771874370592629367001701190680949882867394060421323094366446368493915942289670176780719372282976835689386955656997929474709969409088793531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1593196566171625517222559523195271632382074185717937887205327793540921630898446260477080904706950476228936686440153281831836007203895097597761560882384224189788717055 rfl
  have hInt17 : (6090797742228993525892636313771874370592629367001701190680949882867394060421323094366446368493915942289670176780719372282976835689386955656997929474709969409088793531 : Int) * 1099511627776 ≤ (1676378792952 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2401666031810870791373578181805670874505584999973642382409749628229671266122472556520623311557111905614654339479271755904682574173194130005131648717615775810211282944 rfl
  have hBridge18 : (rup q11EdgeS001G003082P04AtanPositive.hi) = N3.frac (1676378792952) 1099511627776 := root129_rup_cert (1676378792952 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G003082P04AtanValue.lo = N3.frac (838189396475) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G003082P04AtanValue.hi = N3.frac (209547349119) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676378792950 : Int) * 549755813888 = (838189396475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G003082P04AtanPositive.lo) = q11EdgeS001G003082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676378792952 : Int) * 137438953472 = (209547349119 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G003082P04AtanPositive.hi) = q11EdgeS001G003082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G003082P04 : EV := ⟨⟨((-773806417221 : Rat) / 1099511627776), ((-773806415935 : Rat) / 1099511627776)⟩, ⟨((1108290944547 : Rat) / 2199023255552), ((1108290946101 : Rat) / 2199023255552)⟩, ⟨((838189396475 : Rat) / 549755813888), ((209547349119 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G003082P04AtU_exact : edge q11EdgeS001G003082P04U q11EdgeS001G003082Y = q11EdgeS001G003082P04 := by
  refine q11Edge082_exact q11EdgeS001G003082P04U q11EdgeS001G003082Y q11EdgeS001G003082P04LogArgument q11EdgeS001G003082P04AtanArgument q11EdgeS001G003082P04LogValue q11EdgeS001G003082P04AtanValue q11EdgeS001G003082P04
    q11EdgeS001G003082P04LogArgument_exact q11EdgeS001G003082P04AtanArgument_exact q11EdgeS001G003082P04LogValue_exact q11EdgeS001G003082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P04U = N3.frac (517311621077417889811) (312848121442548445000) := rfl
  have hBridge5 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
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
  have hInt17 : 0 < (312848121442548445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312848121442548444999 rfl
  have hInt18 : (0 : Int) * 312848121442548445000 ≤ (517311621077417889811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517311621077417889811 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G003082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62569624288509689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62569624288509688 rfl
  have hInt22 : (0 : Int) * 62569624288509689 ≤ (4777006982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4777006982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G003082P04LogValue.lo = N3.frac (1108290944547) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G003082P04LogValue.hi = N3.frac (1108290946101) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1108290944547 : Int) * (2199023255552 : Int) = (1108290944547 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P04LogValue.lo) = N3.frac (1108290944547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1108290946101 : Int) * (2199023255552 : Int) = (1108290946101 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P04LogValue.hi) = N3.frac (1108290946101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G003082P04AtanValue.lo = N3.frac (838189396475) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G003082P04AtanValue.hi = N3.frac (209547349119) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1108290944547 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090732311005 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1090732311005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137592058901584068011075043328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (517311621077417889811 : Int) * (-1090732311005 : Int) * (137592058901584068011075043328000 : Int) = (-112849699993502976594336494534011 : Int) * 312848121442548445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P04LogValue.lo) - (1 : Rat))) = N3.frac (-112849699993502976594336494534011) (137592058901584068011075043328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074937960168625531336523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4777006982500000 : Int) * (838189396475 : Int) * (1074937960168625531336523776 : Int) = (125126143738079246458984375 : Int) * 62569624288509689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G003082Y * q11EdgeS001G003082P04AtanValue.lo) = N3.frac (125126143738079246458984375) (1074937960168625531336523776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137592058901584068011075043328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074937960168625531336523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137592058901584068011075043328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-112849699993502976594336494534011 : Int) * 1074937960168625531336523776 + (125126143738079246458984375 : Int) * 137592058901584068011075043328000) * (137592058901584068011075043328000 : Int) = (-96833553595028833047586494534011 : Int) * 137592058901584068011075043328000 * 1074937960168625531336523776 := rfl
  have hBridge57 : ((q11EdgeS001G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P04AtanValue.lo)) = N3.frac (-96833553595028833047586494534011) (137592058901584068011075043328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1108290946101 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090732309451 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1090732309451) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (517311621077417889811 : Int) * (-1090732309451 : Int) * (687960294507920340055375216640000 : Int) = (-564248499163612623817375071903761 : Int) * 312848121442548445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P04LogValue.hi) - (1 : Rat))) = N3.frac (-564248499163612623817375071903761) (687960294507920340055375216640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268734490042156382834130944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4777006982500000 : Int) * (209547349119 : Int) * (268734490042156382834130944 : Int) = (31281535934557131981796875 : Int) * 62569624288509689 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G003082Y * q11EdgeS001G003082P04AtanValue.hi) = N3.frac (31281535934557131981796875) (268734490042156382834130944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268734490042156382834130944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687960294507920340055375216640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-564248499163612623817375071903761 : Int) * 268734490042156382834130944 + (31281535934557131981796875 : Int) * 687960294507920340055375216640000) * (687960294507920340055375216640000 : Int) = (-484167767171146365943975071903761 : Int) * 687960294507920340055375216640000 * 268734490042156382834130944 := rfl
  have hBridge77 : ((q11EdgeS001G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P04AtanValue.hi)) = N3.frac (-484167767171146365943975071903761) (687960294507920340055375216640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137592058901584068011075043328000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-773806417221 : Int) * 137592058901584068011075043328000 ≤ (-96833553595028833047586494534011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90879383378805152962859147198464 rfl
  have hInt80 : (-96833553595028833047586494534011 : Int) * 1099511627776 < ((-773806417221 : Int)+1) * 137592058901584068011075043328000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46712675522778915048215896129535 rfl
  have hBridge81 : (rdn ((q11EdgeS001G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P04AtanValue.lo))) = N3.frac (-773806417221) 1099511627776 := root129_rdn_cert (-773806417221 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687960294507920340055375216640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-773806415935 : Int)-1) * 687960294507920340055375216640000 < (-484167767171146365943975071903761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430347504237234031007048048574463 rfl
  have hInt84 : (-484167767171146365943975071903761 : Int) * 1099511627776 ≤ (-773806415935 : Int) * 687960294507920340055375216640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257612790270686309048327168065536 rfl
  have hBridge85 : (rup ((q11EdgeS001G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P04AtanValue.hi))) = N3.frac (-773806415935) 1099511627776 := root129_rup_cert (-773806415935 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G003082P04.g.lo = N3.frac (-773806417221) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-773806417221 : Int) * 1099511627776 = (-773806417221 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P04AtanValue.lo))) = q11EdgeS001G003082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G003082P04.g.hi = N3.frac (-773806415935) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-773806415935 : Int) * 1099511627776 = (-773806415935 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P04AtanValue.hi))) = q11EdgeS001G003082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G003082P04.l.lo = N3.frac (1108290944547) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1108290944547 : Int) * 2199023255552 = (1108290944547 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P04LogValue.lo) = q11EdgeS001G003082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G003082P04.l.hi = N3.frac (1108290946101) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1108290946101 : Int) * 2199023255552 = (1108290946101 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P04LogValue.hi) = q11EdgeS001G003082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G003082P04.a.lo = N3.frac (838189396475) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (838189396475 : Int) * 549755813888 = (838189396475 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G003082P04AtanValue.lo = q11EdgeS001G003082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G003082P04.a.hi = N3.frac (209547349119) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (209547349119 : Int) * 137438953472 = (209547349119 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G003082P04AtanValue.hi = q11EdgeS001G003082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G003082P04_exact : edge (q11EdgeS001G003082X - pinnedEdge 4) q11EdgeS001G003082Y = q11EdgeS001G003082P04 := by
  rw [q11EdgeS001G003082P04U_exact]
  exact q11EdgeS001G003082P04AtU_exact

end Li2Lean.P0.Q11Data
end
