/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G012.Coordinates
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
def q11EdgeS001G012082P05U : Rat := ((3824339776255905909173 : Rat) / 2504057963074613822500)
def q11EdgeS001G012082P05LogArgument : Rat := ((14678775634652028337223607164845659725543929 : Rat) / 6270306282437384041767554357508061506250000)
def q11EdgeS001G012082P05AtanArgument : Rat := ((3824339776255905909173 : Rat) / 230653225425000000000)
theorem q11EdgeS001G012082P05U_exact : q11EdgeS001G012082X - pinnedEdge 5 = q11EdgeS001G012082P05U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030780987892386007721 : Int) * 32 - (28 : Int) * 5008115926149227645000) * (2504057963074613822500 : Int) = (3824339776255905909173 : Int) * 5008115926149227645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G012082X - pinnedEdge 5) = N3.frac (3824339776255905909173) (2504057963074613822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082P05U = N3.frac (3824339776255905909173) (2504057963074613822500) := rfl
  have hInt9 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3824339776255905909173 : Int) * 2504057963074613822500 = (3824339776255905909173 : Int) * 2504057963074613822500 := rfl
  have hBridge12 : (q11EdgeS001G012082X - pinnedEdge 5) = q11EdgeS001G012082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G012082P05LogArgument_exact : q11EdgeS001G012082P05U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082P05LogArgument := by
  have hBridge1 : q11EdgeS001G012082P05U = N3.frac (3824339776255905909173) (2504057963074613822500) := rfl
  have hInt2 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3824339776255905909173 : Int) * (3824339776255905909173 : Int) * (6270306282437384041767554357508061506250000 : Int) = (14625574724253072470792982164845659725543929 : Int) * 2504057963074613822500 * 2504057963074613822500 := rfl
  have hBridge6 : (q11EdgeS001G012082P05U * q11EdgeS001G012082P05U) = N3.frac (14625574724253072470792982164845659725543929) (6270306282437384041767554357508061506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P05U ^ 2) = (q11EdgeS001G012082P05U * q11EdgeS001G012082P05U) := pow_two q11EdgeS001G012082P05U
  have hBridge8 : (q11EdgeS001G012082P05U ^ 2) = N3.frac (14625574724253072470792982164845659725543929) (6270306282437384041767554357508061506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt10 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003249005189981446682808697201289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92261290170000000 : Int) * (92261290170000000 : Int) * (1003249005189981446682808697201289841 : Int) = (8512145663832938628900000000000000 : Int) * 1001623185229845529 * 1001623185229845529 := rfl
  have hBridge14 : (q11EdgeS001G012082Y * q11EdgeS001G012082Y) = N3.frac (8512145663832938628900000000000000) (1003249005189981446682808697201289841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G012082Y ^ 2) = (q11EdgeS001G012082Y * q11EdgeS001G012082Y) := pow_two q11EdgeS001G012082Y
  have hBridge16 : (q11EdgeS001G012082Y ^ 2) = N3.frac (8512145663832938628900000000000000) (1003249005189981446682808697201289841) := hBridge15.trans hBridge14
  have hInt17 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003249005189981446682808697201289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14625574724253072470792982164845659725543929 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 6270306282437384041767554357508061506250000) * (6270306282437384041767554357508061506250000 : Int) = (14678775634652028337223607164845659725543929 : Int) * 6270306282437384041767554357508061506250000 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082P05U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (14678775634652028337223607164845659725543929) (6270306282437384041767554357508061506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082P05LogArgument = N3.frac (14678775634652028337223607164845659725543929) (6270306282437384041767554357508061506250000) := rfl
  have hInt23 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14678775634652028337223607164845659725543929 : Int) * 6270306282437384041767554357508061506250000 = (14678775634652028337223607164845659725543929 : Int) * 6270306282437384041767554357508061506250000 := rfl
  have hBridge26 : ((q11EdgeS001G012082P05U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082P05AtanArgument_exact : q11EdgeS001G012082P05U / q11EdgeS001G012082Y = q11EdgeS001G012082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G012082P05U = N3.frac (3824339776255905909173) (2504057963074613822500) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230653225425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3824339776255905909173 : Int) * 1001623185229845529 * (230653225425000000000 : Int) = (3824339776255905909173 : Int) * 2504057963074613822500 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082P05U / q11EdgeS001G012082Y) = N3.frac (3824339776255905909173) (230653225425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082P05AtanArgument = N3.frac (3824339776255905909173) (230653225425000000000) := rfl
  have hInt10 : (230653225425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (230653225425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3824339776255905909173 : Int) * 230653225425000000000 = (3824339776255905909173 : Int) * 230653225425000000000 := rfl
  have hBridge13 : (q11EdgeS001G012082P05U / q11EdgeS001G012082Y) = q11EdgeS001G012082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082P05LogK : Int := 1
def q11EdgeS001G012082P05LogDown : Rat := ((321744340803 : Rat) / 274877906944)
def q11EdgeS001G012082P05LogUp : Rat := ((1286977363213 : Rat) / 1099511627776)
def q11EdgeS001G012082P05LogY : Rat := ((46866433859 : Rat) / 596622247747)
theorem q11EdgeS001G012082P05LogK_exact : logRed q11EdgeS001G012082P05LogArgument = q11EdgeS001G012082P05LogK := by
  have hBridge1 : q11EdgeS001G012082P05LogArgument = N3.frac (14678775634652028337223607164845659725543929) (6270306282437384041767554357508061506250000) := rfl
  have hInt2 : (6270306282437384041767554357508061506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1034910028552123583091410847853349959905831 : Int) * 14678775634652028337223607164845659725543929 + (2422722499811100368905915731061571716584895 : Int) * 6270306282437384041767554357508061506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082P05LogArgument.num = (14678775634652028337223607164845659725543929 : Int) ∧ q11EdgeS001G012082P05LogArgument.den = (6270306282437384041767554357508061506250000 : Nat) := N3.canonical hInt2 (-1034910028552123583091410847853349959905831) (2422722499811100368905915731061571716584895) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14678775634652028337223607164845659725543929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14678775634652028337223607164845659725543929 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14678775634652028337223607164845659725543929 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6270306282437384041767554357508061506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6270306282437384041767554357508061506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6270306282437384041767554357508061506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12540612564874768083535108715016123012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14678775634652028337223607164845659725543929 : Int) * 1 * (12540612564874768083535108715016123012500000 : Int) = (14678775634652028337223607164845659725543929 : Int) * 6270306282437384041767554357508061506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G012082P05LogArgument / pow2z (1 : Int)) = N3.frac (14678775634652028337223607164845659725543929) (12540612564874768083535108715016123012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12540612564874768083535108715016123012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12540612564874768083535108715016123012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14678775634652028337223607164845659725543929 : Int) * 3 ≤ (4 : Int) * 12540612564874768083535108715016123012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6126123355542987322469613365527512873368213 rfl
  have hBridge42 : (q11EdgeS001G012082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12540612564874768083535108715016123012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12540612564874768083535108715016123012499999 rfl
  have hInt45 : (2 : Int) * 12540612564874768083535108715016123012500000 ≤ (14678775634652028337223607164845659725543929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18955101774206548844600604064504733151631787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G012082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G012082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14678775634652028337223607164845659725543929 : Int) - (Nat.log2 6270306282437384041767554357508061506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G012082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G012082P05LogDown_exact : rdn (q11EdgeS001G012082P05LogArgument / pow2z q11EdgeS001G012082P05LogK) = q11EdgeS001G012082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G012082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P05LogArgument = N3.frac (14678775634652028337223607164845659725543929) (6270306282437384041767554357508061506250000) := rfl
  have hInt10 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12540612564874768083535108715016123012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14678775634652028337223607164845659725543929 : Int) * 1 * (12540612564874768083535108715016123012500000 : Int) = (14678775634652028337223607164845659725543929 : Int) * 6270306282437384041767554357508061506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P05LogArgument / pow2z q11EdgeS001G012082P05LogK) = N3.frac (14678775634652028337223607164845659725543929) (12540612564874768083535108715016123012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12540612564874768083535108715016123012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1286977363212 : Int) * 12540612564874768083535108715016123012500000 ≤ (14678775634652028337223607164845659725543929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9133831262778200634616143947126665634571904 rfl
  have hInt18 : (14678775634652028337223607164845659725543929 : Int) * 1099511627776 < ((1286977363212 : Int)+1) * 12540612564874768083535108715016123012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3406781302096567448918964767889457377928095 rfl
  have hBridge19 : (rdn (q11EdgeS001G012082P05LogArgument / pow2z q11EdgeS001G012082P05LogK)) = N3.frac (1286977363212) 1099511627776 := root129_rdn_cert (1286977363212 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P05LogDown = N3.frac (321744340803) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286977363212 : Int) * 274877906944 = (321744340803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G012082P05LogArgument / pow2z q11EdgeS001G012082P05LogK)) = q11EdgeS001G012082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P05LogUp_exact : rup (q11EdgeS001G012082P05LogArgument / pow2z q11EdgeS001G012082P05LogK) = q11EdgeS001G012082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G012082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P05LogArgument = N3.frac (14678775634652028337223607164845659725543929) (6270306282437384041767554357508061506250000) := rfl
  have hInt10 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12540612564874768083535108715016123012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14678775634652028337223607164845659725543929 : Int) * 1 * (12540612564874768083535108715016123012500000 : Int) = (14678775634652028337223607164845659725543929 : Int) * 6270306282437384041767554357508061506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P05LogArgument / pow2z q11EdgeS001G012082P05LogK) = N3.frac (14678775634652028337223607164845659725543929) (12540612564874768083535108715016123012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12540612564874768083535108715016123012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1286977363213 : Int)-1) * 12540612564874768083535108715016123012500000 < (14678775634652028337223607164845659725543929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9133831262778200634616143947126665634571903 rfl
  have hInt18 : (14678775634652028337223607164845659725543929 : Int) * 1099511627776 ≤ (1286977363213 : Int) * 12540612564874768083535108715016123012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3406781302096567448918964767889457377928096 rfl
  have hBridge19 : (rup (q11EdgeS001G012082P05LogArgument / pow2z q11EdgeS001G012082P05LogK)) = N3.frac (1286977363213) 1099511627776 := root129_rup_cert (1286977363213 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P05LogUp = N3.frac (1286977363213) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286977363213 : Int) * 1099511627776 = (1286977363213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G012082P05LogArgument / pow2z q11EdgeS001G012082P05LogK)) = q11EdgeS001G012082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P05LogY_exact : logCoordinate q11EdgeS001G012082P05LogDown = q11EdgeS001G012082P05LogY := by
  have hBridge1 : q11EdgeS001G012082P05LogDown = N3.frac (321744340803) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((321744340803 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (46866433859 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082P05LogDown - (1 : Rat)) = N3.frac (46866433859) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((321744340803 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (596622247747 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082P05LogDown + (1 : Rat)) = N3.frac (596622247747) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46866433859 : Int) * 274877906944 * (596622247747 : Int) = (46866433859 : Int) * 274877906944 * (596622247747 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082P05LogDown - (1 : Rat)) / (q11EdgeS001G012082P05LogDown + (1 : Rat))) = N3.frac (46866433859) (596622247747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082P05LogDown = ((q11EdgeS001G012082P05LogDown - (1 : Rat)) / (q11EdgeS001G012082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082P05LogDown = N3.frac (46866433859) (596622247747) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082P05LogY = N3.frac (46866433859) (596622247747) := rfl
  have hInt23 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46866433859 : Int) * 596622247747 = (46866433859 : Int) * 596622247747 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082P05LogDown = q11EdgeS001G012082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082P05LogH0 : Rat := ((2834623066693949698561015473217965082967078261392878720509425401769110522427112907242622354209207525041831299913229627476 : Rat) / 2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255)
def q11EdgeS001G012082P05LogH1 : Rat := ((2658835855778574036195004914146256244880956918645669834257514793190049217560875414776914034263141 : Rat) / 7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695)
def q11EdgeS001G012082P05LogH2 : Rat := ((4484881967856186988968474692007587991850793822753265467706599358877480096 : Rat) / 22325534368349086425025707880867550408368952130996688541285115529634520855)
def q11EdgeS001G012082P05LogH3 : Rat := ((12604417473487239410398636576583650989072264129695 : Rat) / 87807378296361218898425300377529553454310157080133)
def q11EdgeS001G012082P05LogH4 : Rat := ((3935307335177449307023028 : Rat) / 35239852544161582011024891)
def q11EdgeS001G012082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P05LogP1 : Rat := ((2196462622660021631881 : Rat) / 355958106506682646576009)
def q11EdgeS001G012082P05LogP2 : Rat := ((4824448052742540572711748658514858275598161 : Rat) / 126706173587822826693254401699176844811414368081)
def q11EdgeS001G012082P05LogP3 : Rat := ((10596719822813915033976073495037588920992824693383877864622570841 : Rat) / 45102089633028457424294359355287980622967580062619572810677001069968729)
def q11EdgeS001G012082P05LogP4 : Rat := ((23275299013611291543651686848294334138065551164285628559875633521987787906622346581921 : Rat) / 16054454425267490890224695891062590080638777650415440805217545546018959722649109456288551622561)
def q11EdgeS001G012082P05LogP5 : Rat := ((51123324314632871950257565825176531288109182617394277103544018087301326832950697806201135494643060871823401 : Rat) / 5714713198216048058185088444892468501374924311783491102057172652611788968619416775503274504789335993900113107965739049)
def q11EdgeS001G012082P05LogP6 : Rat := ((112290471003217370832578580639719547180145123209759534376678469090320734066078247759798846976407524567120338451651121700063447281 : Rat) / 2034198489265733053291497824662018658363352189718172152108780909752569563650491038104733800337188714578177893298807790526055783899081037875441)
theorem q11EdgeS001G012082P05LogH6_exact : hsum (q11EdgeS001G012082P05LogY ^ 2) 6 0 = q11EdgeS001G012082P05LogH6 := by
  have hBridge1 : q11EdgeS001G012082P05LogY = N3.frac (46866433859) (596622247747) := rfl
  have hInt2 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46866433859 : Int) * (46866433859 : Int) * (355958106506682646576009 : Int) = (2196462622660021631881 : Int) * 596622247747 * 596622247747 := rfl
  have hBridge6 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) = N3.frac (2196462622660021631881) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P05LogY ^ 2) = (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) := pow_two q11EdgeS001G012082P05LogY
  have hBridge8 : (q11EdgeS001G012082P05LogY ^ 2) = N3.frac (2196462622660021631881) (355958106506682646576009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082P05LogH5_exact : hsum (q11EdgeS001G012082P05LogY ^ 2) 5 1 = q11EdgeS001G012082P05LogH5 := by
  have hBridge1 : q11EdgeS001G012082P05LogY = N3.frac (46866433859) (596622247747) := rfl
  have hInt2 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46866433859 : Int) * (46866433859 : Int) * (355958106506682646576009 : Int) = (2196462622660021631881 : Int) * 596622247747 * 596622247747 := rfl
  have hBridge6 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) = N3.frac (2196462622660021631881) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P05LogY ^ 2) = (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) := pow_two q11EdgeS001G012082P05LogY
  have hBridge8 : (q11EdgeS001G012082P05LogY ^ 2) = N3.frac (2196462622660021631881) (355958106506682646576009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2196462622660021631881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 355958106506682646576009 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH6)) = q11EdgeS001G012082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P05LogY ^ 2) 5 0 q11EdgeS001G012082P05LogH6 q11EdgeS001G012082P05LogH5 q11EdgeS001G012082P05LogH6_exact hBridge32
theorem q11EdgeS001G012082P05LogH4_exact : hsum (q11EdgeS001G012082P05LogY ^ 2) 4 2 = q11EdgeS001G012082P05LogH4 := by
  have hBridge1 : q11EdgeS001G012082P05LogY = N3.frac (46866433859) (596622247747) := rfl
  have hInt2 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46866433859 : Int) * (46866433859 : Int) * (355958106506682646576009 : Int) = (2196462622660021631881 : Int) * 596622247747 * 596622247747 := rfl
  have hBridge6 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) = N3.frac (2196462622660021631881) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P05LogY ^ 2) = (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) := pow_two q11EdgeS001G012082P05LogY
  have hBridge8 : (q11EdgeS001G012082P05LogY ^ 2) = N3.frac (2196462622660021631881) (355958106506682646576009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P05LogH4 = N3.frac (3935307335177449307023028) (35239852544161582011024891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3915539171573509112336099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2196462622660021631881 : Int) * (1 : Int) * (3915539171573509112336099 : Int) = (2196462622660021631881 : Int) * 355958106506682646576009 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH5) = N3.frac (2196462622660021631881) (3915539171573509112336099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3915539171573509112336099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35239852544161582011024891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3915539171573509112336099 + (2196462622660021631881 : Int) * 9) * (35239852544161582011024891 : Int) = (3935307335177449307023028 : Int) * 9 * 3915539171573509112336099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH5)) = N3.frac (3935307335177449307023028) (35239852544161582011024891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35239852544161582011024891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35239852544161582011024891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3935307335177449307023028 : Int) * 35239852544161582011024891 = (3935307335177449307023028 : Int) * 35239852544161582011024891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH5)) = q11EdgeS001G012082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P05LogY ^ 2) 4 1 q11EdgeS001G012082P05LogH5 q11EdgeS001G012082P05LogH4 q11EdgeS001G012082P05LogH5_exact hBridge32
theorem q11EdgeS001G012082P05LogH3_exact : hsum (q11EdgeS001G012082P05LogY ^ 2) 3 3 = q11EdgeS001G012082P05LogH3 := by
  have hBridge1 : q11EdgeS001G012082P05LogY = N3.frac (46866433859) (596622247747) := rfl
  have hInt2 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46866433859 : Int) * (46866433859 : Int) * (355958106506682646576009 : Int) = (2196462622660021631881 : Int) * 596622247747 * 596622247747 := rfl
  have hBridge6 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) = N3.frac (2196462622660021631881) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P05LogY ^ 2) = (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) := pow_two q11EdgeS001G012082P05LogY
  have hBridge8 : (q11EdgeS001G012082P05LogY ^ 2) = N3.frac (2196462622660021631881) (355958106506682646576009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P05LogH3 = N3.frac (12604417473487239410398636576583650989072264129695) (87807378296361218898425300377529553454310157080133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P05LogH4 = N3.frac (3935307335177449307023028) (35239852544161582011024891) := rfl
  have hInt19 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35239852544161582011024891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12543911185194459842632185768218507636330022440019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2196462622660021631881 : Int) * (3935307335177449307023028 : Int) * (12543911185194459842632185768218507636330022440019 : Int) = (8643755470397081109492972623591907534605955668 : Int) * 355958106506682646576009 * 35239852544161582011024891 := rfl
  have hBridge23 : ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH4) = N3.frac (8643755470397081109492972623591907534605955668) (12543911185194459842632185768218507636330022440019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12543911185194459842632185768218507636330022440019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87807378296361218898425300377529553454310157080133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12543911185194459842632185768218507636330022440019 + (8643755470397081109492972623591907534605955668 : Int) * 7) * (87807378296361218898425300377529553454310157080133 : Int) = (12604417473487239410398636576583650989072264129695 : Int) * 7 * 12543911185194459842632185768218507636330022440019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH4)) = N3.frac (12604417473487239410398636576583650989072264129695) (87807378296361218898425300377529553454310157080133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87807378296361218898425300377529553454310157080133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87807378296361218898425300377529553454310157080133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12604417473487239410398636576583650989072264129695 : Int) * 87807378296361218898425300377529553454310157080133 = (12604417473487239410398636576583650989072264129695 : Int) * 87807378296361218898425300377529553454310157080133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH4)) = q11EdgeS001G012082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P05LogY ^ 2) 3 2 q11EdgeS001G012082P05LogH4 q11EdgeS001G012082P05LogH3 q11EdgeS001G012082P05LogH4_exact hBridge32
theorem q11EdgeS001G012082P05LogH2_exact : hsum (q11EdgeS001G012082P05LogY ^ 2) 2 4 = q11EdgeS001G012082P05LogH2 := by
  have hBridge1 : q11EdgeS001G012082P05LogY = N3.frac (46866433859) (596622247747) := rfl
  have hInt2 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46866433859 : Int) * (46866433859 : Int) * (355958106506682646576009 : Int) = (2196462622660021631881 : Int) * 596622247747 * 596622247747 := rfl
  have hBridge6 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) = N3.frac (2196462622660021631881) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P05LogY ^ 2) = (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) := pow_two q11EdgeS001G012082P05LogY
  have hBridge8 : (q11EdgeS001G012082P05LogY ^ 2) = N3.frac (2196462622660021631881) (355958106506682646576009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P05LogH2 = N3.frac (4484881967856186988968474692007587991850793822753265467706599358877480096) (22325534368349086425025707880867550408368952130996688541285115529634520855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P05LogH3 = N3.frac (12604417473487239410398636576583650989072264129695) (87807378296361218898425300377529553454310157080133) := rfl
  have hInt19 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87807378296361218898425300377529553454310157080133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4465106873669817285005141576173510081673790426199337708257023105926904171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2196462622660021631881 : Int) * (12604417473487239410398636576583650989072264129695 : Int) * (4465106873669817285005141576173510081673790426199337708257023105926904171 : Int) = (3955018837273940792666623166815582035400679310785551889915250590115185 : Int) * 355958106506682646576009 * 87807378296361218898425300377529553454310157080133 := rfl
  have hBridge23 : ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH3) = N3.frac (3955018837273940792666623166815582035400679310785551889915250590115185) (4465106873669817285005141576173510081673790426199337708257023105926904171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4465106873669817285005141576173510081673790426199337708257023105926904171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22325534368349086425025707880867550408368952130996688541285115529634520855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4465106873669817285005141576173510081673790426199337708257023105926904171 + (3955018837273940792666623166815582035400679310785551889915250590115185 : Int) * 5) * (22325534368349086425025707880867550408368952130996688541285115529634520855 : Int) = (4484881967856186988968474692007587991850793822753265467706599358877480096 : Int) * 5 * 4465106873669817285005141576173510081673790426199337708257023105926904171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH3)) = N3.frac (4484881967856186988968474692007587991850793822753265467706599358877480096) (22325534368349086425025707880867550408368952130996688541285115529634520855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22325534368349086425025707880867550408368952130996688541285115529634520855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22325534368349086425025707880867550408368952130996688541285115529634520855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4484881967856186988968474692007587991850793822753265467706599358877480096 : Int) * 22325534368349086425025707880867550408368952130996688541285115529634520855 = (4484881967856186988968474692007587991850793822753265467706599358877480096 : Int) * 22325534368349086425025707880867550408368952130996688541285115529634520855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH3)) = q11EdgeS001G012082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P05LogY ^ 2) 2 3 q11EdgeS001G012082P05LogH3 q11EdgeS001G012082P05LogH2 q11EdgeS001G012082P05LogH3_exact hBridge32
theorem q11EdgeS001G012082P05LogH1_exact : hsum (q11EdgeS001G012082P05LogY ^ 2) 1 5 = q11EdgeS001G012082P05LogH1 := by
  have hBridge1 : q11EdgeS001G012082P05LogY = N3.frac (46866433859) (596622247747) := rfl
  have hInt2 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46866433859 : Int) * (46866433859 : Int) * (355958106506682646576009 : Int) = (2196462622660021631881 : Int) * 596622247747 * 596622247747 := rfl
  have hBridge6 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) = N3.frac (2196462622660021631881) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P05LogY ^ 2) = (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) := pow_two q11EdgeS001G012082P05LogY
  have hBridge8 : (q11EdgeS001G012082P05LogY ^ 2) = N3.frac (2196462622660021631881) (355958106506682646576009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P05LogH1 = N3.frac (2658835855778574036195004914146256244880956918645669834257514793190049217560875414776914034263141) (7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P05LogH2 = N3.frac (4484881967856186988968474692007587991850793822753265467706599358877480096) (22325534368349086425025707880867550408368952130996688541285115529634520855) := rfl
  have hInt19 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22325534368349086425025707880867550408368952130996688541285115529634520855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2196462622660021631881 : Int) * (4484881967856186988968474692007587991850793822753265467706599358877480096 : Int) * (7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695 : Int) = (9850875609438039307930092120928881575558606327122101396619778096920863323772354489303016540576 : Int) * 355958106506682646576009 * 22325534368349086425025707880867550408368952130996688541285115529634520855 := rfl
  have hBridge23 : ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH2) = N3.frac (9850875609438039307930092120928881575558606327122101396619778096920863323772354489303016540576) (7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695 + (9850875609438039307930092120928881575558606327122101396619778096920863323772354489303016540576 : Int) * 3) * (7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695 : Int) = (2658835855778574036195004914146256244880956918645669834257514793190049217560875414776914034263141 : Int) * 3 * 7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH2)) = N3.frac (2658835855778574036195004914146256244880956918645669834257514793190049217560875414776914034263141) (7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2658835855778574036195004914146256244880956918645669834257514793190049217560875414776914034263141 : Int) * 7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695 = (2658835855778574036195004914146256244880956918645669834257514793190049217560875414776914034263141 : Int) * 7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH2)) = q11EdgeS001G012082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P05LogY ^ 2) 1 4 q11EdgeS001G012082P05LogH2 q11EdgeS001G012082P05LogH1 q11EdgeS001G012082P05LogH2_exact hBridge32
theorem q11EdgeS001G012082P05LogH0_exact : hsum (q11EdgeS001G012082P05LogY ^ 2) 0 6 = q11EdgeS001G012082P05LogH0 := by
  have hBridge1 : q11EdgeS001G012082P05LogY = N3.frac (46866433859) (596622247747) := rfl
  have hInt2 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46866433859 : Int) * (46866433859 : Int) * (355958106506682646576009 : Int) = (2196462622660021631881 : Int) * 596622247747 * 596622247747 := rfl
  have hBridge6 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) = N3.frac (2196462622660021631881) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P05LogY ^ 2) = (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) := pow_two q11EdgeS001G012082P05LogY
  have hBridge8 : (q11EdgeS001G012082P05LogY ^ 2) = N3.frac (2196462622660021631881) (355958106506682646576009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P05LogH0 = N3.frac (2834623066693949698561015473217965082967078261392878720509425401769110522427112907242622354209207525041831299913229627476) (2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P05LogH1 = N3.frac (2658835855778574036195004914146256244880956918645669834257514793190049217560875414776914034263141) (7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695) := rfl
  have hInt19 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2196462622660021631881 : Int) * (2658835855778574036195004914146256244880956918645669834257514793190049217560875414776914034263141 : Int) * (2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255 : Int) = (5840033577005909759396692996193174786490727060050624991124938726274982960501603368501474338486208061275311470188798221 : Int) * 355958106506682646576009 * 7946954940507407990661224466075982089916194936955643198582685045279385062711309180862833053167695 := rfl
  have hBridge23 : ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH1) = N3.frac (5840033577005909759396692996193174786490727060050624991124938726274982960501603368501474338486208061275311470188798221) (2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255 + (5840033577005909759396692996193174786490727060050624991124938726274982960501603368501474338486208061275311470188798221 : Int) * 1) * (2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255 : Int) = (2834623066693949698561015473217965082967078261392878720509425401769110522427112907242622354209207525041831299913229627476 : Int) * 1 * 2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH1)) = N3.frac (2834623066693949698561015473217965082967078261392878720509425401769110522427112907242622354209207525041831299913229627476) (2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2834623066693949698561015473217965082967078261392878720509425401769110522427112907242622354209207525041831299913229627476 : Int) * 2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255 = (2834623066693949698561015473217965082967078261392878720509425401769110522427112907242622354209207525041831299913229627476 : Int) * 2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P05LogY ^ 2) * q11EdgeS001G012082P05LogH1)) = q11EdgeS001G012082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P05LogY ^ 2) 0 5 q11EdgeS001G012082P05LogH1 q11EdgeS001G012082P05LogH0 q11EdgeS001G012082P05LogH1_exact hBridge32
theorem q11EdgeS001G012082P05LogP0_exact : (q11EdgeS001G012082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P05LogP0 := by
  have hBridge1 : q11EdgeS001G012082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082P05LogP1_exact : (q11EdgeS001G012082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P05LogP1 := by
  have hBridge1 : q11EdgeS001G012082P05LogP1 = N3.frac (2196462622660021631881) (355958106506682646576009) := rfl
  have hBridge2 : q11EdgeS001G012082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P05LogY = N3.frac (46866433859) (596622247747) := rfl
  have hInt4 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46866433859 : Int) * (46866433859 : Int) * (355958106506682646576009 : Int) = (2196462622660021631881 : Int) * 596622247747 * 596622247747 := rfl
  have hBridge8 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) = N3.frac (2196462622660021631881) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P05LogY ^ 2) = (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) := pow_two q11EdgeS001G012082P05LogY
  have hBridge10 : (q11EdgeS001G012082P05LogY ^ 2) = N3.frac (2196462622660021631881) (355958106506682646576009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2196462622660021631881 : Int) * (355958106506682646576009 : Int) = (2196462622660021631881 : Int) * 1 * 355958106506682646576009 := rfl
  have hBridge15 : (q11EdgeS001G012082P05LogP0 * (q11EdgeS001G012082P05LogY ^ 2)) = N3.frac (2196462622660021631881) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2196462622660021631881 : Int) * 355958106506682646576009 = (2196462622660021631881 : Int) * 355958106506682646576009 := rfl
  have hBridge19 : (q11EdgeS001G012082P05LogP0 * (q11EdgeS001G012082P05LogY ^ 2)) = q11EdgeS001G012082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P05LogY ^ 2) 0 q11EdgeS001G012082P05LogP0 q11EdgeS001G012082P05LogP1 q11EdgeS001G012082P05LogP0_exact hBridge19
theorem q11EdgeS001G012082P05LogP2_exact : (q11EdgeS001G012082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P05LogP2 := by
  have hBridge1 : q11EdgeS001G012082P05LogP2 = N3.frac (4824448052742540572711748658514858275598161) (126706173587822826693254401699176844811414368081) := rfl
  have hBridge2 : q11EdgeS001G012082P05LogP1 = N3.frac (2196462622660021631881) (355958106506682646576009) := rfl
  have hBridge3 : q11EdgeS001G012082P05LogY = N3.frac (46866433859) (596622247747) := rfl
  have hInt4 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46866433859 : Int) * (46866433859 : Int) * (355958106506682646576009 : Int) = (2196462622660021631881 : Int) * 596622247747 * 596622247747 := rfl
  have hBridge8 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) = N3.frac (2196462622660021631881) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P05LogY ^ 2) = (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) := pow_two q11EdgeS001G012082P05LogY
  have hBridge10 : (q11EdgeS001G012082P05LogY ^ 2) = N3.frac (2196462622660021631881) (355958106506682646576009) := hBridge9.trans hBridge8
  have hInt11 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (126706173587822826693254401699176844811414368081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2196462622660021631881 : Int) * (2196462622660021631881 : Int) * (126706173587822826693254401699176844811414368081 : Int) = (4824448052742540572711748658514858275598161 : Int) * 355958106506682646576009 * 355958106506682646576009 := rfl
  have hBridge15 : (q11EdgeS001G012082P05LogP1 * (q11EdgeS001G012082P05LogY ^ 2)) = N3.frac (4824448052742540572711748658514858275598161) (126706173587822826693254401699176844811414368081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126706173587822826693254401699176844811414368081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (126706173587822826693254401699176844811414368081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4824448052742540572711748658514858275598161 : Int) * 126706173587822826693254401699176844811414368081 = (4824448052742540572711748658514858275598161 : Int) * 126706173587822826693254401699176844811414368081 := rfl
  have hBridge19 : (q11EdgeS001G012082P05LogP1 * (q11EdgeS001G012082P05LogY ^ 2)) = q11EdgeS001G012082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P05LogY ^ 2) 1 q11EdgeS001G012082P05LogP1 q11EdgeS001G012082P05LogP2 q11EdgeS001G012082P05LogP1_exact hBridge19
theorem q11EdgeS001G012082P05LogP3_exact : (q11EdgeS001G012082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P05LogP3 := by
  have hBridge1 : q11EdgeS001G012082P05LogP3 = N3.frac (10596719822813915033976073495037588920992824693383877864622570841) (45102089633028457424294359355287980622967580062619572810677001069968729) := rfl
  have hBridge2 : q11EdgeS001G012082P05LogP2 = N3.frac (4824448052742540572711748658514858275598161) (126706173587822826693254401699176844811414368081) := rfl
  have hBridge3 : q11EdgeS001G012082P05LogY = N3.frac (46866433859) (596622247747) := rfl
  have hInt4 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46866433859 : Int) * (46866433859 : Int) * (355958106506682646576009 : Int) = (2196462622660021631881 : Int) * 596622247747 * 596622247747 := rfl
  have hBridge8 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) = N3.frac (2196462622660021631881) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P05LogY ^ 2) = (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) := pow_two q11EdgeS001G012082P05LogY
  have hBridge10 : (q11EdgeS001G012082P05LogY ^ 2) = N3.frac (2196462622660021631881) (355958106506682646576009) := hBridge9.trans hBridge8
  have hInt11 : (126706173587822826693254401699176844811414368081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45102089633028457424294359355287980622967580062619572810677001069968729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4824448052742540572711748658514858275598161 : Int) * (2196462622660021631881 : Int) * (45102089633028457424294359355287980622967580062619572810677001069968729 : Int) = (10596719822813915033976073495037588920992824693383877864622570841 : Int) * 126706173587822826693254401699176844811414368081 * 355958106506682646576009 := rfl
  have hBridge15 : (q11EdgeS001G012082P05LogP2 * (q11EdgeS001G012082P05LogY ^ 2)) = N3.frac (10596719822813915033976073495037588920992824693383877864622570841) (45102089633028457424294359355287980622967580062619572810677001069968729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45102089633028457424294359355287980622967580062619572810677001069968729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45102089633028457424294359355287980622967580062619572810677001069968729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10596719822813915033976073495037588920992824693383877864622570841 : Int) * 45102089633028457424294359355287980622967580062619572810677001069968729 = (10596719822813915033976073495037588920992824693383877864622570841 : Int) * 45102089633028457424294359355287980622967580062619572810677001069968729 := rfl
  have hBridge19 : (q11EdgeS001G012082P05LogP2 * (q11EdgeS001G012082P05LogY ^ 2)) = q11EdgeS001G012082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P05LogY ^ 2) 2 q11EdgeS001G012082P05LogP2 q11EdgeS001G012082P05LogP3 q11EdgeS001G012082P05LogP2_exact hBridge19
theorem q11EdgeS001G012082P05LogP4_exact : (q11EdgeS001G012082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P05LogP4 := by
  have hBridge1 : q11EdgeS001G012082P05LogP4 = N3.frac (23275299013611291543651686848294334138065551164285628559875633521987787906622346581921) (16054454425267490890224695891062590080638777650415440805217545546018959722649109456288551622561) := rfl
  have hBridge2 : q11EdgeS001G012082P05LogP3 = N3.frac (10596719822813915033976073495037588920992824693383877864622570841) (45102089633028457424294359355287980622967580062619572810677001069968729) := rfl
  have hBridge3 : q11EdgeS001G012082P05LogY = N3.frac (46866433859) (596622247747) := rfl
  have hInt4 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46866433859 : Int) * (46866433859 : Int) * (355958106506682646576009 : Int) = (2196462622660021631881 : Int) * 596622247747 * 596622247747 := rfl
  have hBridge8 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) = N3.frac (2196462622660021631881) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P05LogY ^ 2) = (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) := pow_two q11EdgeS001G012082P05LogY
  have hBridge10 : (q11EdgeS001G012082P05LogY ^ 2) = N3.frac (2196462622660021631881) (355958106506682646576009) := hBridge9.trans hBridge8
  have hInt11 : (45102089633028457424294359355287980622967580062619572810677001069968729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16054454425267490890224695891062590080638777650415440805217545546018959722649109456288551622561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10596719822813915033976073495037588920992824693383877864622570841 : Int) * (2196462622660021631881 : Int) * (16054454425267490890224695891062590080638777650415440805217545546018959722649109456288551622561 : Int) = (23275299013611291543651686848294334138065551164285628559875633521987787906622346581921 : Int) * 45102089633028457424294359355287980622967580062619572810677001069968729 * 355958106506682646576009 := rfl
  have hBridge15 : (q11EdgeS001G012082P05LogP3 * (q11EdgeS001G012082P05LogY ^ 2)) = N3.frac (23275299013611291543651686848294334138065551164285628559875633521987787906622346581921) (16054454425267490890224695891062590080638777650415440805217545546018959722649109456288551622561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16054454425267490890224695891062590080638777650415440805217545546018959722649109456288551622561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16054454425267490890224695891062590080638777650415440805217545546018959722649109456288551622561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23275299013611291543651686848294334138065551164285628559875633521987787906622346581921 : Int) * 16054454425267490890224695891062590080638777650415440805217545546018959722649109456288551622561 = (23275299013611291543651686848294334138065551164285628559875633521987787906622346581921 : Int) * 16054454425267490890224695891062590080638777650415440805217545546018959722649109456288551622561 := rfl
  have hBridge19 : (q11EdgeS001G012082P05LogP3 * (q11EdgeS001G012082P05LogY ^ 2)) = q11EdgeS001G012082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P05LogY ^ 2) 3 q11EdgeS001G012082P05LogP3 q11EdgeS001G012082P05LogP4 q11EdgeS001G012082P05LogP3_exact hBridge19
theorem q11EdgeS001G012082P05LogP5_exact : (q11EdgeS001G012082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P05LogP5 := by
  have hBridge1 : q11EdgeS001G012082P05LogP5 = N3.frac (51123324314632871950257565825176531288109182617394277103544018087301326832950697806201135494643060871823401) (5714713198216048058185088444892468501374924311783491102057172652611788968619416775503274504789335993900113107965739049) := rfl
  have hBridge2 : q11EdgeS001G012082P05LogP4 = N3.frac (23275299013611291543651686848294334138065551164285628559875633521987787906622346581921) (16054454425267490890224695891062590080638777650415440805217545546018959722649109456288551622561) := rfl
  have hBridge3 : q11EdgeS001G012082P05LogY = N3.frac (46866433859) (596622247747) := rfl
  have hInt4 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46866433859 : Int) * (46866433859 : Int) * (355958106506682646576009 : Int) = (2196462622660021631881 : Int) * 596622247747 * 596622247747 := rfl
  have hBridge8 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) = N3.frac (2196462622660021631881) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P05LogY ^ 2) = (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) := pow_two q11EdgeS001G012082P05LogY
  have hBridge10 : (q11EdgeS001G012082P05LogY ^ 2) = N3.frac (2196462622660021631881) (355958106506682646576009) := hBridge9.trans hBridge8
  have hInt11 : (16054454425267490890224695891062590080638777650415440805217545546018959722649109456288551622561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5714713198216048058185088444892468501374924311783491102057172652611788968619416775503274504789335993900113107965739049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23275299013611291543651686848294334138065551164285628559875633521987787906622346581921 : Int) * (2196462622660021631881 : Int) * (5714713198216048058185088444892468501374924311783491102057172652611788968619416775503274504789335993900113107965739049 : Int) = (51123324314632871950257565825176531288109182617394277103544018087301326832950697806201135494643060871823401 : Int) * 16054454425267490890224695891062590080638777650415440805217545546018959722649109456288551622561 * 355958106506682646576009 := rfl
  have hBridge15 : (q11EdgeS001G012082P05LogP4 * (q11EdgeS001G012082P05LogY ^ 2)) = N3.frac (51123324314632871950257565825176531288109182617394277103544018087301326832950697806201135494643060871823401) (5714713198216048058185088444892468501374924311783491102057172652611788968619416775503274504789335993900113107965739049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5714713198216048058185088444892468501374924311783491102057172652611788968619416775503274504789335993900113107965739049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5714713198216048058185088444892468501374924311783491102057172652611788968619416775503274504789335993900113107965739049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51123324314632871950257565825176531288109182617394277103544018087301326832950697806201135494643060871823401 : Int) * 5714713198216048058185088444892468501374924311783491102057172652611788968619416775503274504789335993900113107965739049 = (51123324314632871950257565825176531288109182617394277103544018087301326832950697806201135494643060871823401 : Int) * 5714713198216048058185088444892468501374924311783491102057172652611788968619416775503274504789335993900113107965739049 := rfl
  have hBridge19 : (q11EdgeS001G012082P05LogP4 * (q11EdgeS001G012082P05LogY ^ 2)) = q11EdgeS001G012082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P05LogY ^ 2) 4 q11EdgeS001G012082P05LogP4 q11EdgeS001G012082P05LogP5 q11EdgeS001G012082P05LogP4_exact hBridge19
theorem q11EdgeS001G012082P05LogP6_exact : (q11EdgeS001G012082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P05LogP6 := by
  have hBridge1 : q11EdgeS001G012082P05LogP6 = N3.frac (112290471003217370832578580639719547180145123209759534376678469090320734066078247759798846976407524567120338451651121700063447281) (2034198489265733053291497824662018658363352189718172152108780909752569563650491038104733800337188714578177893298807790526055783899081037875441) := rfl
  have hBridge2 : q11EdgeS001G012082P05LogP5 = N3.frac (51123324314632871950257565825176531288109182617394277103544018087301326832950697806201135494643060871823401) (5714713198216048058185088444892468501374924311783491102057172652611788968619416775503274504789335993900113107965739049) := rfl
  have hBridge3 : q11EdgeS001G012082P05LogY = N3.frac (46866433859) (596622247747) := rfl
  have hInt4 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46866433859 : Int) * (46866433859 : Int) * (355958106506682646576009 : Int) = (2196462622660021631881 : Int) * 596622247747 * 596622247747 := rfl
  have hBridge8 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) = N3.frac (2196462622660021631881) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P05LogY ^ 2) = (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) := pow_two q11EdgeS001G012082P05LogY
  have hBridge10 : (q11EdgeS001G012082P05LogY ^ 2) = N3.frac (2196462622660021631881) (355958106506682646576009) := hBridge9.trans hBridge8
  have hInt11 : (5714713198216048058185088444892468501374924311783491102057172652611788968619416775503274504789335993900113107965739049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2034198489265733053291497824662018658363352189718172152108780909752569563650491038104733800337188714578177893298807790526055783899081037875441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51123324314632871950257565825176531288109182617394277103544018087301326832950697806201135494643060871823401 : Int) * (2196462622660021631881 : Int) * (2034198489265733053291497824662018658363352189718172152108780909752569563650491038104733800337188714578177893298807790526055783899081037875441 : Int) = (112290471003217370832578580639719547180145123209759534376678469090320734066078247759798846976407524567120338451651121700063447281 : Int) * 5714713198216048058185088444892468501374924311783491102057172652611788968619416775503274504789335993900113107965739049 * 355958106506682646576009 := rfl
  have hBridge15 : (q11EdgeS001G012082P05LogP5 * (q11EdgeS001G012082P05LogY ^ 2)) = N3.frac (112290471003217370832578580639719547180145123209759534376678469090320734066078247759798846976407524567120338451651121700063447281) (2034198489265733053291497824662018658363352189718172152108780909752569563650491038104733800337188714578177893298807790526055783899081037875441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2034198489265733053291497824662018658363352189718172152108780909752569563650491038104733800337188714578177893298807790526055783899081037875441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2034198489265733053291497824662018658363352189718172152108780909752569563650491038104733800337188714578177893298807790526055783899081037875441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112290471003217370832578580639719547180145123209759534376678469090320734066078247759798846976407524567120338451651121700063447281 : Int) * 2034198489265733053291497824662018658363352189718172152108780909752569563650491038104733800337188714578177893298807790526055783899081037875441 = (112290471003217370832578580639719547180145123209759534376678469090320734066078247759798846976407524567120338451651121700063447281 : Int) * 2034198489265733053291497824662018658363352189718172152108780909752569563650491038104733800337188714578177893298807790526055783899081037875441 := rfl
  have hBridge19 : (q11EdgeS001G012082P05LogP5 * (q11EdgeS001G012082P05LogY ^ 2)) = q11EdgeS001G012082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P05LogY ^ 2) 5 q11EdgeS001G012082P05LogP5 q11EdgeS001G012082P05LogP6 q11EdgeS001G012082P05LogP5_exact hBridge19
def q11EdgeS001G012082P05LogPositive : QI := ⟨((935219756739 : Rat) / 1099511627776), ((935219756741 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G012082P05LogPositive_exact : logPos q11EdgeS001G012082P05LogArgument q11EdgeS001G012082P05LogK = q11EdgeS001G012082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082P05LogArgument q11EdgeS001G012082P05LogK q11EdgeS001G012082P05LogDown q11EdgeS001G012082P05LogUp q11EdgeS001G012082P05LogY q11EdgeS001G012082P05LogH0 q11EdgeS001G012082P05LogP6 q11EdgeS001G012082P05LogPositive
    q11EdgeS001G012082P05LogDown_exact q11EdgeS001G012082P05LogUp_exact q11EdgeS001G012082P05LogY_exact q11EdgeS001G012082P05LogH0_exact q11EdgeS001G012082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P05LogDown = N3.frac (321744340803) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G012082P05LogUp = N3.frac (1286977363213) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082P05LogY = N3.frac (46866433859) (596622247747) := rfl
  have hBridge7 : q11EdgeS001G012082P05LogH0 = N3.frac (2834623066693949698561015473217965082967078261392878720509425401769110522427112907242622354209207525041831299913229627476) (2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255) := rfl
  have hBridge8 : q11EdgeS001G012082P05LogP6 = N3.frac (112290471003217370832578580639719547180145123209759534376678469090320734066078247759798846976407524567120338451651121700063447281) (2034198489265733053291497824662018658363352189718172152108780909752569563650491038104733800337188714578177893298807790526055783899081037875441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (321744340803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321744340802 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (596622247747 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596622247746 rfl
  have hInt15 : (0 : Int) * 596622247747 ≤ (46866433859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46866433859 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G012082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1687714891606807342785872244128121943005843431924740432359481639233927442701024965574536448492055118911167392918668374429812935438485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46866433859 : Int) * (2834623066693949698561015473217965082967078261392878720509425401769110522427112907242622354209207525041831299913229627476 : Int) * (1687714891606807342785872244128121943005843431924740432359481639233927442701024965574536448492055118911167392918668374429812935438485 : Int) = (132848674470407739343082819151445346451448020812046063768363532378106519888591223215611562629260694721178072825619368775183163109884 : Int) * 596622247747 * 2828783033116943788801618780221771908180587534332828095518300463042835539466611303874120879870721316980555988443040829255 := rfl
  have hBridge21 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogH0) = N3.frac (132848674470407739343082819151445346451448020812046063768363532378106519888591223215611562629260694721178072825619368775183163109884) (1687714891606807342785872244128121943005843431924740432359481639233927442701024965574536448492055118911167392918668374429812935438485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687714891606807342785872244128121943005843431924740432359481639233927442701024965574536448492055118911167392918668374429812935438485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1687714891606807342785872244128121943005843431924740432359481639233927442701024965574536448492055118911167392918668374429812935438485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (132848674470407739343082819151445346451448020812046063768363532378106519888591223215611562629260694721178072825619368775183163109884 : Int) * (1687714891606807342785872244128121943005843431924740432359481639233927442701024965574536448492055118911167392918668374429812935438485 : Int) = (265697348940815478686165638302890692902896041624092127536727064756213039777182446431223125258521389442356145651238737550366326219768 : Int) * 1 * 1687714891606807342785872244128121943005843431924740432359481639233927442701024965574536448492055118911167392918668374429812935438485 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogH0)) = N3.frac (265697348940815478686165638302890692902896041624092127536727064756213039777182446431223125258521389442356145651238737550366326219768) (1687714891606807342785872244128121943005843431924740432359481639233927442701024965574536448492055118911167392918668374429812935438485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2034198489265733053291497824662018658363352189718172152108780909752569563650491038104733800337188714578177893298807790526055783899081037875441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1213648075029273305838446768954214462531196463679450251843441252432541606674134949854325706758259037406554121655559832698970133360179820624951250828881427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46866433859 : Int) * (112290471003217370832578580639719547180145123209759534376678469090320734066078247759798846976407524567120338451651121700063447281 : Int) * (1213648075029273305838446768954214462531196463679450251843441252432541606674134949854325706758259037406554121655559832698970133360179820624951250828881427 : Int) = (5262653932268244286324919811971514066227701374931601001159238263730892580204184334153227580964265383554862948138001764499183188098519887379 : Int) * 596622247747 * 2034198489265733053291497824662018658363352189718172152108780909752569563650491038104733800337188714578177893298807790526055783899081037875441 := rfl
  have hBridge31 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogP6) = N3.frac (5262653932268244286324919811971514066227701374931601001159238263730892580204184334153227580964265383554862948138001764499183188098519887379) (1213648075029273305838446768954214462531196463679450251843441252432541606674134949854325706758259037406554121655559832698970133360179820624951250828881427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (596622247747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (46866433859 : Int) * (46866433859 : Int) * (355958106506682646576009 : Int) = (2196462622660021631881 : Int) * 596622247747 * 596622247747 := rfl
  have hBridge36 : (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) = N3.frac (2196462622660021631881) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G012082P05LogY ^ 2) = (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogY) := pow_two q11EdgeS001G012082P05LogY
  have hBridge38 : (q11EdgeS001G012082P05LogY ^ 2) = N3.frac (2196462622660021631881) (355958106506682646576009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 355958106506682646576009 - (2196462622660021631881 : Int) * 1) * (355958106506682646576009 : Int) = (353761643884022624944128 : Int) * 1 * 355958106506682646576009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G012082P05LogY ^ 2)) = N3.frac (353761643884022624944128) (355958106506682646576009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1213648075029273305838446768954214462531196463679450251843441252432541606674134949854325706758259037406554121655559832698970133360179820624951250828881427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (355958106506682646576009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1206159180732059038795835658355247627019697926122534342483870599097560077557158623059566947800159532909329909861260457391904435382112422343429348271325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (353761643884022624944128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5262653932268244286324919811971514066227701374931601001159238263730892580204184334153227580964265383554862948138001764499183188098519887379 : Int) * 355958106506682646576009 * (1206159180732059038795835658355247627019697926122534342483870599097560077557158623059566947800159532909329909861260457391904435382112422343429348271325184 : Int) = (5262653932268244286324919811971514066227701374931601001159238263730892580204184334153227580964265383554862948138001764499183188098519887379 : Int) * 1213648075029273305838446768954214462531196463679450251843441252432541606674134949854325706758259037406554121655559832698970133360179820624951250828881427 * (353761643884022624944128 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogP6) / ((1 : Rat) - (q11EdgeS001G012082P05LogY ^ 2))) = N3.frac (5262653932268244286324919811971514066227701374931601001159238263730892580204184334153227580964265383554862948138001764499183188098519887379) (1206159180732059038795835658355247627019697926122534342483870599097560077557158623059566947800159532909329909861260457391904435382112422343429348271325184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206159180732059038795835658355247627019697926122534342483870599097560077557158623059566947800159532909329909861260457391904435382112422343429348271325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (603079590366029519397917829177623813509848963061267171241935299548780038778579311529783473900079766454664954930630228695952217691056211171714674135662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5262653932268244286324919811971514066227701374931601001159238263730892580204184334153227580964265383554862948138001764499183188098519887379 : Int) * (603079590366029519397917829177623813509848963061267171241935299548780038778579311529783473900079766454664954930630228695952217691056211171714674135662592 : Int) = (5262653932268244286324919811971514066227701374931601001159238263730892580204184334153227580964265383554862948138001764499183188098519887379 : Int) * 1 * 1206159180732059038795835658355247627019697926122534342483870599097560077557158623059566947800159532909329909861260457391904435382112422343429348271325184 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogP6) / ((1 : Rat) - (q11EdgeS001G012082P05LogY ^ 2)))) = N3.frac (5262653932268244286324919811971514066227701374931601001159238263730892580204184334153227580964265383554862948138001764499183188098519887379) (603079590366029519397917829177623813509848963061267171241935299548780038778579311529783473900079766454664954930630228695952217691056211171714674135662592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G012082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G012082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G012082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G012082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1286977363213 : Int) * 274877906944 - (321744340803 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G012082P05LogUp - q11EdgeS001G012082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1286977363212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (321744340803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1286977363212 : Int) = (1 : Int) * 1099511627776 * (321744340803 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G012082P05LogUp - q11EdgeS001G012082P05LogDown) / q11EdgeS001G012082P05LogDown) = N3.frac (1) (1286977363212) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1687714891606807342785872244128121943005843431924740432359481639233927442701024965574536448492055118911167392918668374429812935438485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (603079590366029519397917829177623813509848963061267171241935299548780038778579311529783473900079766454664954930630228695952217691056211171714674135662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((265697348940815478686165638302890692902896041624092127536727064756213039777182446431223125258521389442356145651238737550366326219768 : Int) * 603079590366029519397917829177623813509848963061267171241935299548780038778579311529783473900079766454664954930630228695952217691056211171714674135662592 - (5262653932268244286324919811971514066227701374931601001159238263730892580204184334153227580964265383554862948138001764499183188098519887379 : Int) * 1687714891606807342785872244128121943005843431924740432359481639233927442701024965574536448492055118911167392918668374429812935438485) * (99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680 : Int) = (15665588489487408553968686473847556305381936704839595670194250862494190018053290749601613931363254381533698852172443409885301815794525206576558222960102849 : Int) * 1687714891606807342785872244128121943005843431924740432359481639233927442701024965574536448492055118911167392918668374429812935438485 * 603079590366029519397917829177623813509848963061267171241935299548780038778579311529783473900079766454664954930630228695952217691056211171714674135662592 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogP6) / ((1 : Rat) - (q11EdgeS001G012082P05LogY ^ 2))))) = N3.frac (15665588489487408553968686473847556305381936704839595670194250862494190018053290749601613931363254381533698852172443409885301815794525206576558222960102849) (99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G012082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9489835015334593839707988912039559290802486315260799718372280542902823104712065353623797721244159838201495891909979604228221504118373379071514247168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((15665588489487408553968686473847556305381936704839595670194250862494190018053290749601613931363254381533698852172443409885301815794525206576558222960102849 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680) * (9489835015334593839707988912039559290802486315260799718372280542902823104712065353623797721244159838201495891909979604228221504118373379071514247168000000000000000000000 : Int) = (8071839324239571367134064213552280425922057085524790279049172107780591050494589278771811777050276243501251281694288974682708526884470154056985213301994899329936382621681 : Int) * 99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogP6) / ((1 : Rat) - (q11EdgeS001G012082P05LogY ^ 2))))) + ((q11EdgeS001G012082P05LogK : Rat) * L2.lo)) = N3.frac (8071839324239571367134064213552280425922057085524790279049172107780591050494589278771811777050276243501251281694288974682708526884470154056985213301994899329936382621681) (9489835015334593839707988912039559290802486315260799718372280542902823104712065353623797721244159838201495891909979604228221504118373379071514247168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1687714891606807342785872244128121943005843431924740432359481639233927442701024965574536448492055118911167392918668374429812935438485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (603079590366029519397917829177623813509848963061267171241935299548780038778579311529783473900079766454664954930630228695952217691056211171714674135662592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((265697348940815478686165638302890692902896041624092127536727064756213039777182446431223125258521389442356145651238737550366326219768 : Int) * 603079590366029519397917829177623813509848963061267171241935299548780038778579311529783473900079766454664954930630228695952217691056211171714674135662592 + (5262653932268244286324919811971514066227701374931601001159238263730892580204184334153227580964265383554862948138001764499183188098519887379 : Int) * 1687714891606807342785872244128121943005843431924740432359481639233927442701024965574536448492055118911167392918668374429812935438485) * (99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680 : Int) = (15665588489489145229766334994462043528919887304481450811647978290824572566680321944153081312193524946635417059749016514658187356376809937028630734522937919 : Int) * 1687714891606807342785872244128121943005843431924740432359481639233927442701024965574536448492055118911167392918668374429812935438485 * 603079590366029519397917829177623813509848963061267171241935299548780038778579311529783473900079766454664954930630228695952217691056211171714674135662592 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogP6) / ((1 : Rat) - (q11EdgeS001G012082P05LogY ^ 2))))) = N3.frac (15665588489489145229766334994462043528919887304481450811647978290824572566680321944153081312193524946635417059749016514658187356376809937028630734522937919) (99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1286977363212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((15665588489489145229766334994462043528919887304481450811647978290824572566680321944153081312193524946635417059749016514658187356376809937028630734522937919 : Int) * 1286977363212 + (1 : Int) * 99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680) * (99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680 : Int) = (15665588489566464485920184833696582012326441030125291595402785357387483220077891958660151350943627985532839622432246968863704824707962248549761961133994559 : Int) * 99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680 * 1286977363212 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogP6) / ((1 : Rat) - (q11EdgeS001G012082P05LogY ^ 2))))) + ((q11EdgeS001G012082P05LogUp - q11EdgeS001G012082P05LogDown) / q11EdgeS001G012082P05LogDown)) = N3.frac (15665588489566464485920184833696582012326441030125291595402785357387483220077891958660151350943627985532839622432246968863704824707962248549761961133994559) (99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G012082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (9489835015334593839707988912039559290802486315260799718372280542902823104712065353623797721244159838201495891909979604228221504118373379071514247168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((15665588489566464485920184833696582012326441030125291595402785357387483220077891958660151350943627985532839622432246968863704824707962248549761961133994559 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680) * (9489835015334593839707988912039559290802486315260799718372280542902823104712065353623797721244159838201495891909979604228221504118373379071514247168000000000000000000000 : Int) = (8071839324247110728329724470153558786064303405019038083160429620235425252810827732969131392030863171907161300944521358453023957189664153319607651169437601131554283587599 : Int) * 99508132410394870700656441814307929229125078905109083254919324425548706398465586402414273193513161465019717563553987734832115919024274843332921232384327680 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogP6) / ((1 : Rat) - (q11EdgeS001G012082P05LogY ^ 2))))) + ((q11EdgeS001G012082P05LogUp - q11EdgeS001G012082P05LogDown) / q11EdgeS001G012082P05LogDown)) + ((q11EdgeS001G012082P05LogK : Rat) * L2.hi)) = N3.frac (8071839324247110728329724470153558786064303405019038083160429620235425252810827732969131392030863171907161300944521358453023957189664153319607651169437601131554283587599) (9489835015334593839707988912039559290802486315260799718372280542902823104712065353623797721244159838201495891909979604228221504118373379071514247168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9489835015334593839707988912039559290802486315260799718372280542902823104712065353623797721244159838201495891909979604228221504118373379071514247168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (935219756739 : Int) * 9489835015334593839707988912039559290802486315260799718372280542902823104712065353623797721244159838201495891909979604228221504118373379071514247168000000000000000000000 ≤ (8071839324239571367134064213552280425922057085524790279049172107780591050494589278771811777050276243501251281694288974682708526884470154056985213301994899329936382621681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6515781807023302348831222093314959953175030959652575396773503683517183128634492065930735975286750930535018203546094595104998746850314220009299965155603742889634699411456 rfl
  have hInt114 : (8071839324239571367134064213552280425922057085524790279049172107780591050494589278771811777050276243501251281694288974682708526884470154056985213301994899329936382621681 : Int) * 1099511627776 < ((935219756739 : Int)+1) * 9489835015334593839707988912039559290802486315260799718372280542902823104712065353623797721244159838201495891909979604228221504118373379071514247168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2974053208311291490876766818724599337627455355608224321598776859385639976077573287693061745957408907666477688363885009123222757268059159062214282012396257110365300588543 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogP6) / ((1 : Rat) - (q11EdgeS001G012082P05LogY ^ 2))))) + ((q11EdgeS001G012082P05LogK : Rat) * L2.lo))) = N3.frac (935219756739) 1099511627776 := root129_rdn_cert (935219756739 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9489835015334593839707988912039559290802486315260799718372280542902823104712065353623797721244159838201495891909979604228221504118373379071514247168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((935219756741 : Int)-1) * 9489835015334593839707988912039559290802486315260799718372280542902823104712065353623797721244159838201495891909979604228221504118373379071514247168000000000000000000000 < (8071839324247110728329724470153558786064303405019038083160429620235425252810827732969131392030863171907161300944521358453023957189664153319607651169437601131554283587599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5315562092320326871864652343760610314637908811474108203924570609540212315783336075745666545492689216744025657204357874710511839445281215071132890295869864306497577549823 rfl
  have hInt118 : (8071839324247110728329724470153558786064303405019038083160429620235425252810827732969131392030863171907161300944521358453023957189664153319607651169437601131554283587599 : Int) * 1099511627776 ≤ (935219756741 : Int) * 9489835015334593839707988912039559290802486315260799718372280542902823104712065353623797721244159838201495891909979604228221504118373379071514247168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4174272923014266967843336568278948976164577503786691514447709933362610788928729277878131175751470621457470234705621729517709664673092164000381356872130135693502422450176 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogP6) / ((1 : Rat) - (q11EdgeS001G012082P05LogY ^ 2))))) + ((q11EdgeS001G012082P05LogUp - q11EdgeS001G012082P05LogDown) / q11EdgeS001G012082P05LogDown)) + ((q11EdgeS001G012082P05LogK : Rat) * L2.hi))) = N3.frac (935219756741) 1099511627776 := root129_rup_cert (935219756741 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G012082P05LogPositive.lo = N3.frac (935219756739) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G012082P05LogPositive.hi = N3.frac (935219756741) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (935219756739 : Int) * 1099511627776 = (935219756739 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogP6) / ((1 : Rat) - (q11EdgeS001G012082P05LogY ^ 2))))) + ((q11EdgeS001G012082P05LogK : Rat) * L2.lo))) = q11EdgeS001G012082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (935219756741 : Int) * 1099511627776 = (935219756741 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082P05LogY * q11EdgeS001G012082P05LogP6) / ((1 : Rat) - (q11EdgeS001G012082P05LogY ^ 2))))) + ((q11EdgeS001G012082P05LogUp - q11EdgeS001G012082P05LogDown) / q11EdgeS001G012082P05LogDown)) + ((q11EdgeS001G012082P05LogK : Rat) * L2.hi))) = q11EdgeS001G012082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G012082P05LogValue : QI := ⟨((935219756739 : Rat) / 1099511627776), ((935219756741 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G012082P05LogValue_exact : logI q11EdgeS001G012082P05LogArgument = q11EdgeS001G012082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082P05LogArgument q11EdgeS001G012082P05LogK q11EdgeS001G012082P05LogPositive q11EdgeS001G012082P05LogValue q11EdgeS001G012082P05LogK_exact q11EdgeS001G012082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P05LogArgument = N3.frac (14678775634652028337223607164845659725543929) (6270306282437384041767554357508061506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6270306282437384041767554357508061506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6270306282437384041767554357508061506249999 rfl
  have hInt7 : (0 : Int) * 6270306282437384041767554357508061506250000 < (14678775634652028337223607164845659725543929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14678775634652028337223607164845659725543928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P05LogPositive.lo = N3.frac (935219756739) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G012082P05LogPositive.hi = N3.frac (935219756741) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G012082P05LogValue.lo = N3.frac (935219756739) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G012082P05LogValue.hi = N3.frac (935219756741) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (935219756739 : Int) * 1099511627776 = (935219756739 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G012082P05LogPositive.lo = q11EdgeS001G012082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (935219756741 : Int) * 1099511627776 = (935219756741 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G012082P05LogPositive.hi = q11EdgeS001G012082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082P05AtanMagnitude : Rat := ((3824339776255905909173 : Rat) / 230653225425000000000)
def q11EdgeS001G012082P05AtanReduced : Rat := ((230653225425000000000 : Rat) / 3824339776255905909173)
def q11EdgeS001G012082P05AtanRatio : Rat := ((230653225425000000000 : Rat) / 3824339776255905909173)
def q11EdgeS001G012082P05AtanDown : Rat := ((4144602699 : Rat) / 68719476736)
def q11EdgeS001G012082P05AtanUp : Rat := ((66313643185 : Rat) / 1099511627776)
def q11EdgeS001G012082P05AtanIndex : Nat := 0
theorem q11EdgeS001G012082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082P05AtanArgument = q11EdgeS001G012082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082P05AtanArgument = N3.frac (3824339776255905909173) (230653225425000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (230653225425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230653225424999999999 rfl
  have hInt5 : (0 : Int) * 230653225425000000000 ≤ (3824339776255905909173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3824339776255905909173 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082P05AtanMagnitude = N3.frac (3824339776255905909173) (230653225425000000000) := rfl
  have hInt8 : (230653225425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (230653225425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3824339776255905909173 : Int) * 230653225425000000000 = (3824339776255905909173 : Int) * 230653225425000000000 := rfl
  have hBridge11 : q11EdgeS001G012082P05AtanArgument = q11EdgeS001G012082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082P05AtanMagnitude = q11EdgeS001G012082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G012082P05AtanMagnitude = N3.frac (3824339776255905909173) (230653225425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (230653225425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230653225424999999999 rfl
  have hInt5 : (1 : Int) * 230653225425000000000 < (3824339776255905909173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3593686550830905909172 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (230653225425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3824339776255905909173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3824339776255905909173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 230653225425000000000 * (3824339776255905909173 : Int) = (230653225425000000000 : Int) * 1 * (3824339776255905909173 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082P05AtanMagnitude) = N3.frac (230653225425000000000) (3824339776255905909173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082P05AtanReduced = N3.frac (230653225425000000000) (3824339776255905909173) := rfl
  have hInt14 : (3824339776255905909173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3824339776255905909173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (230653225425000000000 : Int) * 3824339776255905909173 = (230653225425000000000 : Int) * 3824339776255905909173 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082P05AtanMagnitude) = q11EdgeS001G012082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082P05AtanIndex_exact : atIdx q11EdgeS001G012082P05AtanReduced = q11EdgeS001G012082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G012082P05AtanReduced = N3.frac (230653225425000000000) (3824339776255905909173) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3824339776255905909173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3824339776255905909172 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (230653225425000000000 : Int) * 8 < (1 : Int) * 3824339776255905909173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1979113972855905909172 rfl
  have hBridge13 : q11EdgeS001G012082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G012082P05AtanIndex]
theorem q11EdgeS001G012082P05AtanRatio_exact : (q11EdgeS001G012082P05AtanReduced - (q11EdgeS001G012082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082P05AtanReduced * ((q11EdgeS001G012082P05AtanIndex : Rat) / 4)) = q11EdgeS001G012082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G012082P05AtanReduced = N3.frac (230653225425000000000) (3824339776255905909173) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G012082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G012082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G012082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3824339776255905909173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3824339776255905909173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((230653225425000000000 : Int) * 1 - (0 : Int) * 3824339776255905909173) * (3824339776255905909173 : Int) = (230653225425000000000 : Int) * 3824339776255905909173 * 1 := rfl
  have hBridge16 : (q11EdgeS001G012082P05AtanReduced - ((q11EdgeS001G012082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (230653225425000000000) (3824339776255905909173) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3824339776255905909173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (230653225425000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3824339776255905909173 * 1 := rfl
  have hBridge22 : (q11EdgeS001G012082P05AtanReduced * ((q11EdgeS001G012082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082P05AtanReduced * ((q11EdgeS001G012082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3824339776255905909173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3824339776255905909173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (230653225425000000000 : Int) * 1 * (3824339776255905909173 : Int) = (230653225425000000000 : Int) * 3824339776255905909173 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P05AtanReduced - ((q11EdgeS001G012082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P05AtanReduced * ((q11EdgeS001G012082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (230653225425000000000) (3824339776255905909173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082P05AtanRatio = N3.frac (230653225425000000000) (3824339776255905909173) := rfl
  have hInt35 : (3824339776255905909173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3824339776255905909173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (230653225425000000000 : Int) * 3824339776255905909173 = (230653225425000000000 : Int) * 3824339776255905909173 := rfl
  have hBridge38 : ((q11EdgeS001G012082P05AtanReduced - ((q11EdgeS001G012082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P05AtanReduced * ((q11EdgeS001G012082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082P05AtanDown_exact : rdn q11EdgeS001G012082P05AtanRatio = q11EdgeS001G012082P05AtanDown := by
  have hBridge1 : q11EdgeS001G012082P05AtanRatio = N3.frac (230653225425000000000) (3824339776255905909173) := rfl
  have hInt2 : 0 < (3824339776255905909173 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66313643184 : Int) * 3824339776255905909173 ≤ (230653225425000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1813879471224565473168 rfl
  have hInt4 : (230653225425000000000 : Int) * 1099511627776 < ((66313643184 : Int)+1) * 3824339776255905909173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2010460305031340436004 rfl
  have hBridge5 : (rdn q11EdgeS001G012082P05AtanRatio) = N3.frac (66313643184) 1099511627776 := root129_rdn_cert (66313643184 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P05AtanDown = N3.frac (4144602699) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66313643184 : Int) * 68719476736 = (4144602699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082P05AtanRatio) = q11EdgeS001G012082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082P05AtanUp_exact : rup q11EdgeS001G012082P05AtanRatio = q11EdgeS001G012082P05AtanUp := by
  have hBridge1 : q11EdgeS001G012082P05AtanRatio = N3.frac (230653225425000000000) (3824339776255905909173) := rfl
  have hInt2 : 0 < (3824339776255905909173 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66313643185 : Int)-1) * 3824339776255905909173 < (230653225425000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1813879471224565473167 rfl
  have hInt4 : (230653225425000000000 : Int) * 1099511627776 ≤ (66313643185 : Int) * 3824339776255905909173 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2010460305031340436005 rfl
  have hBridge5 : (rup q11EdgeS001G012082P05AtanRatio) = N3.frac (66313643185) 1099511627776 := root129_rup_cert (66313643185 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P05AtanUp = N3.frac (66313643185) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66313643185 : Int) * 1099511627776 = (66313643185 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082P05AtanRatio) = q11EdgeS001G012082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082P05AtanH0 : Rat := ((903094944027531522359188064772302366640820380415220937104803030071369338670550426584384367866170904262371476437 : Rat) / (385 * 2 ^ 360))
def q11EdgeS001G012082P05AtanH1 : Rat := ((191052643648697326514091927370551886110842223805263306537143337132501976555985192102330569 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS001G012082P05AtanH2 : Rat := ((8088036697987697357341388081843484455656914784738327907438756205797 : Rat) / (385 * 2 ^ 216))
def q11EdgeS001G012082P05AtanH3 : Rat := ((244616239942798468169319216130364242115095895 : Rat) / (77 * 2 ^ 144))
def q11EdgeS001G012082P05AtanH4 : Rat := ((51791431727773074589247 : Rat) / (99 * 2 ^ 72))
def q11EdgeS001G012082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P05AtanP1 : Rat := ((17177731532558084601 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G012082P05AtanP2 : Rat := ((295074460604640321920554135885873329201 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G012082P05AtanP3 : Rat := ((5068709866380898355985164491727323048998601464395681733801 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G012082P05AtanP4 : Rat := ((87068937301119433335457267986772726772018668283449565391165147659663319298401 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G012082P05AtanP5 : Rat := ((1495646829783762102037645501741324796146273783963503969605033776777786414772676262225315722023001 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G012082P05AtanP6 : Rat := ((25691819709547064465995450375294516535034071317163537618251590604719772457106385638607335904356037803791765425907601 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G012082P05AtanH6_exact : hsum (-q11EdgeS001G012082P05AtanDown ^ 2) 6 0 = q11EdgeS001G012082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G012082P05AtanDown = N3.frac (4144602699) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4144602699 : Int) * (4144602699 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17177731532558084601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P05AtanDown ^ 2) = (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) := pow_two q11EdgeS001G012082P05AtanDown
  have hBridge8 : (q11EdgeS001G012082P05AtanDown ^ 2) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P05AtanDown ^ 2)) = N3.frac (-17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082P05AtanH5_exact : hsum (-q11EdgeS001G012082P05AtanDown ^ 2) 5 1 = q11EdgeS001G012082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G012082P05AtanDown = N3.frac (4144602699) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4144602699 : Int) * (4144602699 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17177731532558084601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P05AtanDown ^ 2) = (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) := pow_two q11EdgeS001G012082P05AtanDown
  have hBridge8 : (q11EdgeS001G012082P05AtanDown ^ 2) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P05AtanDown ^ 2)) = N3.frac (-17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17177731532558084601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH6)) = q11EdgeS001G012082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P05AtanDown ^ 2) 5 0 q11EdgeS001G012082P05AtanH6 q11EdgeS001G012082P05AtanH5 q11EdgeS001G012082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_59bd440b73c8bcd2 : q11EdgeS001G012082P05AtanH4 = N3.frac (51791431727773074589247) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P05AtanH4_exact : hsum (-q11EdgeS001G012082P05AtanDown ^ 2) 4 2 = q11EdgeS001G012082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G012082P05AtanDown = N3.frac (4144602699) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4144602699 : Int) * (4144602699 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17177731532558084601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P05AtanDown ^ 2) = (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) := pow_two q11EdgeS001G012082P05AtanDown
  have hBridge8 : (q11EdgeS001G012082P05AtanDown ^ 2) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P05AtanDown ^ 2)) = N3.frac (-17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P05AtanH4 = N3.frac (51791431727773074589247) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_59bd440b73c8bcd2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17177731532558084601 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-17177731532558084601 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH5) = N3.frac (-17177731532558084601) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-17177731532558084601 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51791431727773074589247 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH5)) = N3.frac (51791431727773074589247) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51791431727773074589247 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51791431727773074589247 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH5)) = q11EdgeS001G012082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P05AtanDown ^ 2) 4 1 q11EdgeS001G012082P05AtanH5 q11EdgeS001G012082P05AtanH4 q11EdgeS001G012082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c39dab3f262d91a9 : q11EdgeS001G012082P05AtanH3 = N3.frac (244616239942798468169319216130364242115095895) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P05AtanH3_exact : hsum (-q11EdgeS001G012082P05AtanDown ^ 2) 3 3 = q11EdgeS001G012082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G012082P05AtanDown = N3.frac (4144602699) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4144602699 : Int) * (4144602699 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17177731532558084601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P05AtanDown ^ 2) = (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) := pow_two q11EdgeS001G012082P05AtanDown
  have hBridge8 : (q11EdgeS001G012082P05AtanDown ^ 2) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P05AtanDown ^ 2)) = N3.frac (-17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P05AtanH3 = N3.frac (244616239942798468169319216130364242115095895) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_c39dab3f262d91a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P05AtanH4 = N3.frac (51791431727773074589247) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_59bd440b73c8bcd2
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17177731532558084601 : Int) * (51791431727773074589247 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-98851034434055198224812124109676350098383 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH4) = N3.frac (-98851034434055198224812124109676350098383) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-98851034434055198224812124109676350098383 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (244616239942798468169319216130364242115095895 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH4)) = N3.frac (244616239942798468169319216130364242115095895) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (244616239942798468169319216130364242115095895 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (244616239942798468169319216130364242115095895 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH4)) = q11EdgeS001G012082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P05AtanDown ^ 2) 3 2 q11EdgeS001G012082P05AtanH4 q11EdgeS001G012082P05AtanH3 q11EdgeS001G012082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e732b0d7c541dee5 : q11EdgeS001G012082P05AtanH2 = N3.frac (8088036697987697357341388081843484455656914784738327907438756205797) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P05AtanH2_exact : hsum (-q11EdgeS001G012082P05AtanDown ^ 2) 2 4 = q11EdgeS001G012082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G012082P05AtanDown = N3.frac (4144602699) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4144602699 : Int) * (4144602699 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17177731532558084601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P05AtanDown ^ 2) = (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) := pow_two q11EdgeS001G012082P05AtanDown
  have hBridge8 : (q11EdgeS001G012082P05AtanDown ^ 2) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P05AtanDown ^ 2)) = N3.frac (-17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P05AtanH2 = N3.frac (8088036697987697357341388081843484455656914784738327907438756205797) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e732b0d7c541dee5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P05AtanH3 = N3.frac (244616239942798468169319216130364242115095895) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_c39dab3f262d91a9
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17177731532558084601 : Int) * (244616239942798468169319216130364242115095895 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-4201952098241203679660009959827766579601512220790731828637812895 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH3) = N3.frac (-4201952098241203679660009959827766579601512220790731828637812895) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-4201952098241203679660009959827766579601512220790731828637812895 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8088036697987697357341388081843484455656914784738327907438756205797 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH3)) = N3.frac (8088036697987697357341388081843484455656914784738327907438756205797) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8088036697987697357341388081843484455656914784738327907438756205797 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8088036697987697357341388081843484455656914784738327907438756205797 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH3)) = q11EdgeS001G012082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P05AtanDown ^ 2) 2 3 q11EdgeS001G012082P05AtanH3 q11EdgeS001G012082P05AtanH2 q11EdgeS001G012082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_030b4cb85651ac7c : q11EdgeS001G012082P05AtanH1 = N3.frac (191052643648697326514091927370551886110842223805263306537143337132501976555985192102330569) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P05AtanH1_exact : hsum (-q11EdgeS001G012082P05AtanDown ^ 2) 1 5 = q11EdgeS001G012082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G012082P05AtanDown = N3.frac (4144602699) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4144602699 : Int) * (4144602699 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17177731532558084601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P05AtanDown ^ 2) = (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) := pow_two q11EdgeS001G012082P05AtanDown
  have hBridge8 : (q11EdgeS001G012082P05AtanDown ^ 2) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P05AtanDown ^ 2)) = N3.frac (-17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P05AtanH1 = N3.frac (191052643648697326514091927370551886110842223805263306537143337132501976555985192102330569) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_030b4cb85651ac7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P05AtanH2 = N3.frac (8088036697987697357341388081843484455656914784738327907438756205797) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e732b0d7c541dee5
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17177731532558084601 : Int) * (8088036697987697357341388081843484455656914784738327907438756205797 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-138934123023510238576746055324712442611131417238521559145097990454809931280052492631997 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH2) = N3.frac (-138934123023510238576746055324712442611131417238521559145097990454809931280052492631997) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-138934123023510238576746055324712442611131417238521559145097990454809931280052492631997 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191052643648697326514091927370551886110842223805263306537143337132501976555985192102330569 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH2)) = N3.frac (191052643648697326514091927370551886110842223805263306537143337132501976555985192102330569) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191052643648697326514091927370551886110842223805263306537143337132501976555985192102330569 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191052643648697326514091927370551886110842223805263306537143337132501976555985192102330569 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH2)) = q11EdgeS001G012082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P05AtanDown ^ 2) 1 4 q11EdgeS001G012082P05AtanH2 q11EdgeS001G012082P05AtanH1 q11EdgeS001G012082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5b514bf00294f9c6 : q11EdgeS001G012082P05AtanH0 = N3.frac (903094944027531522359188064772302366640820380415220937104803030071369338670550426584384367866170904262371476437) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P05AtanH0_exact : hsum (-q11EdgeS001G012082P05AtanDown ^ 2) 0 6 = q11EdgeS001G012082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G012082P05AtanDown = N3.frac (4144602699) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4144602699 : Int) * (4144602699 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17177731532558084601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P05AtanDown ^ 2) = (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) := pow_two q11EdgeS001G012082P05AtanDown
  have hBridge8 : (q11EdgeS001G012082P05AtanDown ^ 2) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P05AtanDown ^ 2)) = N3.frac (-17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P05AtanH0 = N3.frac (903094944027531522359188064772302366640820380415220937104803030071369338670550426584384367866170904262371476437) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_5b514bf00294f9c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P05AtanH1 = N3.frac (191052643648697326514091927370551886110842223805263306537143337132501976555985192102330569) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_030b4cb85651ac7c
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17177731532558084601 : Int) * (191052643648697326514091927370551886110842223805263306537143337132501976555985192102330569 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-1093950340394270378261964991592388898817400914482213117503993968531135998573824149139746511965046404923489323 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH1) = N3.frac (-1093950340394270378261964991592388898817400914482213117503993968531135998573824149139746511965046404923489323) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-1093950340394270378261964991592388898817400914482213117503993968531135998573824149139746511965046404923489323 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (903094944027531522359188064772302366640820380415220937104803030071369338670550426584384367866170904262371476437 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH1)) = N3.frac (903094944027531522359188064772302366640820380415220937104803030071369338670550426584384367866170904262371476437) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (903094944027531522359188064772302366640820380415220937104803030071369338670550426584384367866170904262371476437 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (903094944027531522359188064772302366640820380415220937104803030071369338670550426584384367866170904262371476437 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P05AtanDown ^ 2)) * q11EdgeS001G012082P05AtanH1)) = q11EdgeS001G012082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P05AtanDown ^ 2) 0 5 q11EdgeS001G012082P05AtanH1 q11EdgeS001G012082P05AtanH0 q11EdgeS001G012082P05AtanH1_exact hBridge33
theorem q11EdgeS001G012082P05AtanP0_exact : (q11EdgeS001G012082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G012082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_753942c59426b64e : q11EdgeS001G012082P05AtanP1 = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P05AtanP1_exact : (q11EdgeS001G012082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G012082P05AtanP1 = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_753942c59426b64e
  have hBridge2 : q11EdgeS001G012082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P05AtanDown = N3.frac (4144602699) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4144602699 : Int) * (4144602699 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17177731532558084601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P05AtanDown ^ 2) = (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) := pow_two q11EdgeS001G012082P05AtanDown
  have hBridge10 : (q11EdgeS001G012082P05AtanDown ^ 2) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17177731532558084601 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17177731532558084601 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P05AtanP0 * (q11EdgeS001G012082P05AtanDown ^ 2)) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17177731532558084601 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (17177731532558084601 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P05AtanP0 * (q11EdgeS001G012082P05AtanDown ^ 2)) = q11EdgeS001G012082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P05AtanDown ^ 2) 0 q11EdgeS001G012082P05AtanP0 q11EdgeS001G012082P05AtanP1 q11EdgeS001G012082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9106b065b82ed675 : q11EdgeS001G012082P05AtanP2 = N3.frac (295074460604640321920554135885873329201) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P05AtanP2_exact : (q11EdgeS001G012082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G012082P05AtanP2 = N3.frac (295074460604640321920554135885873329201) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9106b065b82ed675
  have hBridge2 : q11EdgeS001G012082P05AtanP1 = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_753942c59426b64e
  have hBridge3 : q11EdgeS001G012082P05AtanDown = N3.frac (4144602699) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4144602699 : Int) * (4144602699 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17177731532558084601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P05AtanDown ^ 2) = (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) := pow_two q11EdgeS001G012082P05AtanDown
  have hBridge10 : (q11EdgeS001G012082P05AtanDown ^ 2) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17177731532558084601 : Int) * (17177731532558084601 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (295074460604640321920554135885873329201 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P05AtanP1 * (q11EdgeS001G012082P05AtanDown ^ 2)) = N3.frac (295074460604640321920554135885873329201) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (295074460604640321920554135885873329201 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (295074460604640321920554135885873329201 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P05AtanP1 * (q11EdgeS001G012082P05AtanDown ^ 2)) = q11EdgeS001G012082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P05AtanDown ^ 2) 1 q11EdgeS001G012082P05AtanP1 q11EdgeS001G012082P05AtanP2 q11EdgeS001G012082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9f05a144ca0ed61f : q11EdgeS001G012082P05AtanP3 = N3.frac (5068709866380898355985164491727323048998601464395681733801) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P05AtanP3_exact : (q11EdgeS001G012082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G012082P05AtanP3 = N3.frac (5068709866380898355985164491727323048998601464395681733801) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_9f05a144ca0ed61f
  have hBridge2 : q11EdgeS001G012082P05AtanP2 = N3.frac (295074460604640321920554135885873329201) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9106b065b82ed675
  have hBridge3 : q11EdgeS001G012082P05AtanDown = N3.frac (4144602699) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4144602699 : Int) * (4144602699 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17177731532558084601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P05AtanDown ^ 2) = (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) := pow_two q11EdgeS001G012082P05AtanDown
  have hBridge10 : (q11EdgeS001G012082P05AtanDown ^ 2) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (295074460604640321920554135885873329201 : Int) * (17177731532558084601 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (5068709866380898355985164491727323048998601464395681733801 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P05AtanP2 * (q11EdgeS001G012082P05AtanDown ^ 2)) = N3.frac (5068709866380898355985164491727323048998601464395681733801) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5068709866380898355985164491727323048998601464395681733801 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (5068709866380898355985164491727323048998601464395681733801 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P05AtanP2 * (q11EdgeS001G012082P05AtanDown ^ 2)) = q11EdgeS001G012082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P05AtanDown ^ 2) 2 q11EdgeS001G012082P05AtanP2 q11EdgeS001G012082P05AtanP3 q11EdgeS001G012082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1821cba98e79b197 : q11EdgeS001G012082P05AtanP4 = N3.frac (87068937301119433335457267986772726772018668283449565391165147659663319298401) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P05AtanP4_exact : (q11EdgeS001G012082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G012082P05AtanP4 = N3.frac (87068937301119433335457267986772726772018668283449565391165147659663319298401) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1821cba98e79b197
  have hBridge2 : q11EdgeS001G012082P05AtanP3 = N3.frac (5068709866380898355985164491727323048998601464395681733801) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_9f05a144ca0ed61f
  have hBridge3 : q11EdgeS001G012082P05AtanDown = N3.frac (4144602699) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4144602699 : Int) * (4144602699 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17177731532558084601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P05AtanDown ^ 2) = (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) := pow_two q11EdgeS001G012082P05AtanDown
  have hBridge10 : (q11EdgeS001G012082P05AtanDown ^ 2) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5068709866380898355985164491727323048998601464395681733801 : Int) * (17177731532558084601 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (87068937301119433335457267986772726772018668283449565391165147659663319298401 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P05AtanP3 * (q11EdgeS001G012082P05AtanDown ^ 2)) = N3.frac (87068937301119433335457267986772726772018668283449565391165147659663319298401) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87068937301119433335457267986772726772018668283449565391165147659663319298401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (87068937301119433335457267986772726772018668283449565391165147659663319298401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P05AtanP3 * (q11EdgeS001G012082P05AtanDown ^ 2)) = q11EdgeS001G012082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P05AtanDown ^ 2) 3 q11EdgeS001G012082P05AtanP3 q11EdgeS001G012082P05AtanP4 q11EdgeS001G012082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2b2acb3544b1b64e : q11EdgeS001G012082P05AtanP5 = N3.frac (1495646829783762102037645501741324796146273783963503969605033776777786414772676262225315722023001) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P05AtanP5_exact : (q11EdgeS001G012082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G012082P05AtanP5 = N3.frac (1495646829783762102037645501741324796146273783963503969605033776777786414772676262225315722023001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2b2acb3544b1b64e
  have hBridge2 : q11EdgeS001G012082P05AtanP4 = N3.frac (87068937301119433335457267986772726772018668283449565391165147659663319298401) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1821cba98e79b197
  have hBridge3 : q11EdgeS001G012082P05AtanDown = N3.frac (4144602699) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4144602699 : Int) * (4144602699 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17177731532558084601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P05AtanDown ^ 2) = (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) := pow_two q11EdgeS001G012082P05AtanDown
  have hBridge10 : (q11EdgeS001G012082P05AtanDown ^ 2) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87068937301119433335457267986772726772018668283449565391165147659663319298401 : Int) * (17177731532558084601 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1495646829783762102037645501741324796146273783963503969605033776777786414772676262225315722023001 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P05AtanP4 * (q11EdgeS001G012082P05AtanDown ^ 2)) = N3.frac (1495646829783762102037645501741324796146273783963503969605033776777786414772676262225315722023001) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1495646829783762102037645501741324796146273783963503969605033776777786414772676262225315722023001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1495646829783762102037645501741324796146273783963503969605033776777786414772676262225315722023001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P05AtanP4 * (q11EdgeS001G012082P05AtanDown ^ 2)) = q11EdgeS001G012082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P05AtanDown ^ 2) 4 q11EdgeS001G012082P05AtanP4 q11EdgeS001G012082P05AtanP5 q11EdgeS001G012082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_212a83597eed1095 : q11EdgeS001G012082P05AtanP6 = N3.frac (25691819709547064465995450375294516535034071317163537618251590604719772457106385638607335904356037803791765425907601) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P05AtanP6_exact : (q11EdgeS001G012082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G012082P05AtanP6 = N3.frac (25691819709547064465995450375294516535034071317163537618251590604719772457106385638607335904356037803791765425907601) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_212a83597eed1095
  have hBridge2 : q11EdgeS001G012082P05AtanP5 = N3.frac (1495646829783762102037645501741324796146273783963503969605033776777786414772676262225315722023001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2b2acb3544b1b64e
  have hBridge3 : q11EdgeS001G012082P05AtanDown = N3.frac (4144602699) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4144602699 : Int) * (4144602699 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17177731532558084601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P05AtanDown ^ 2) = (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanDown) := pow_two q11EdgeS001G012082P05AtanDown
  have hBridge10 : (q11EdgeS001G012082P05AtanDown ^ 2) = N3.frac (17177731532558084601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1495646829783762102037645501741324796146273783963503969605033776777786414772676262225315722023001 : Int) * (17177731532558084601 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (25691819709547064465995450375294516535034071317163537618251590604719772457106385638607335904356037803791765425907601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P05AtanP5 * (q11EdgeS001G012082P05AtanDown ^ 2)) = N3.frac (25691819709547064465995450375294516535034071317163537618251590604719772457106385638607335904356037803791765425907601) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25691819709547064465995450375294516535034071317163537618251590604719772457106385638607335904356037803791765425907601 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (25691819709547064465995450375294516535034071317163537618251590604719772457106385638607335904356037803791765425907601 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P05AtanP5 * (q11EdgeS001G012082P05AtanDown ^ 2)) = q11EdgeS001G012082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P05AtanDown ^ 2) 5 q11EdgeS001G012082P05AtanP5 q11EdgeS001G012082P05AtanP6 q11EdgeS001G012082P05AtanP5_exact hBridge19
def q11EdgeS001G012082P05AtanSeries : QI := ⟨((229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109 : Rat) / (5005 * 2 ^ 468)), ((229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS001G012082P05AtanShifted : QI := ⟨((229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109 : Rat) / (5005 * 2 ^ 468)), ((229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS001G012082P05AtanPositive : QI := ⟨((109902953733610276017168051873944317677251219846528924431124156616865137929694870438577973091112862434292665467719552421417944750097999590626967994083658072113 : Rat) / (95462799072265625 * 2 ^ 468)), ((109902953733676449283870285251479168786020342943480219969717282455883410963796330463148832240000943703435568834432274855008448010255946707660338590213916426191 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS001G012082P05AtanValue : QI := ⟨((1660875413831 : Rat) / 1099511627776), ((1660875413833 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6ac1b07312636652 : q11EdgeS001G012082P05AtanSeries.lo = N3.frac (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f91cd7fa71f80d0f : q11EdgeS001G012082P05AtanSeries.hi = N3.frac (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P05AtanSeries_exact : atser q11EdgeS001G012082P05AtanRatio = q11EdgeS001G012082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082P05AtanRatio q11EdgeS001G012082P05AtanDown q11EdgeS001G012082P05AtanUp q11EdgeS001G012082P05AtanH0 q11EdgeS001G012082P05AtanP6 q11EdgeS001G012082P05AtanSeries
    q11EdgeS001G012082P05AtanDown_exact q11EdgeS001G012082P05AtanUp_exact q11EdgeS001G012082P05AtanH0_exact q11EdgeS001G012082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P05AtanDown = N3.frac (4144602699) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G012082P05AtanUp = N3.frac (66313643185) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082P05AtanH0 = N3.frac (903094944027531522359188064772302366640820380415220937104803030071369338670550426584384367866170904262371476437) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_5b514bf00294f9c6
  have hBridge7 : q11EdgeS001G012082P05AtanP6 = N3.frac (25691819709547064465995450375294516535034071317163537618251590604719772457106385638607335904356037803791765425907601) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_212a83597eed1095
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (4144602699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4144602699 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G012082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4144602699 : Int) * (903094944027531522359188064772302366640820380415220937104803030071369338670550426584384367866170904262371476437 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (3742969742469761077877469700703871209223631712243131436605875884297175523679808369837240802311540800601095425381405103463 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanH0) = N3.frac (3742969742469761077877469700703871209223631712243131436605875884297175523679808369837240802311540800601095425381405103463) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4144602699 : Int) * (25691819709547064465995450375294516535034071317163537618251590604719772457106385638607335904356037803791765425907601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (106482385310410159453291737347166216151002340038074483036993574081364611064388987647906802990393640138541383418191527629215099 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanP6) = N3.frac (106482385310410159453291737347166216151002340038074483036993574081364611064388987647906802990393640138541383418191527629215099) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (106482385310410159453291737347166216151002340038074483036993574081364611064388987647906802990393640138541383418191527629215099 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (106482385310410159453291737347166216151002340038074483036993574081364611064388987647906802990393640138541383418191527629215099 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanP6) / (13 : Rat)) = N3.frac (106482385310410159453291737347166216151002340038074483036993574081364611064388987647906802990393640138541383418191527629215099) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3742969742469761077877469700703871209223631712243131436605875884297175523679808369837240802311540800601095425381405103463 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (106482385310410159453291737347166216151002340038074483036993574081364611064388987647906802990393640138541383418191527629215099 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanH0) - ((q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanP6) / (13 : Rat))) = N3.frac (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3742969742469761077877469700703871209223631712243131436605875884297175523679808369837240802311540800601095425381405103463 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (106482385310410159453291737347166216151002340038074483036993574081364611064388987647906802990393640138541383418191527629215099 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (229783773157047596341157261508434921864032200093389958884635609652057484240653550149883774227221430442509906736487200418926490082471870367993339 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanH0) + ((q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanP6) / (13 : Rat))) = N3.frac (229783773157047596341157261508434921864032200093389958884635609652057484240653550149883774227221430442509906736487200418926490082471870367993339) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((66313643185 : Int) * 68719476736 - (4144602699 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G012082P05AtanUp - q11EdgeS001G012082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((229783773157047596341157261508434921864032200093389958884635609652057484240653550149883774227221430442509906736487200418926490082471870367993339 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanH0) + ((q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P05AtanUp - q11EdgeS001G012082P05AtanDown)) = N3.frac (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G012082P05AtanSeries.lo = N3.frac (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6ac1b07312636652
  have hBridge52 : q11EdgeS001G012082P05AtanSeries.hi = N3.frac (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f91cd7fa71f80d0f
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanH0) - ((q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanP6) / (13 : Rat))) = q11EdgeS001G012082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanH0) + ((q11EdgeS001G012082P05AtanDown * q11EdgeS001G012082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P05AtanUp - q11EdgeS001G012082P05AtanDown)) = q11EdgeS001G012082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fded89941e9fd4d6 : q11EdgeS001G012082P05AtanShifted.lo = N3.frac (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df492ffa0efd6b19 : q11EdgeS001G012082P05AtanShifted.hi = N3.frac (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P05AtanShifted_exact : atanS q11EdgeS001G012082P05AtanReduced = q11EdgeS001G012082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082P05AtanReduced q11EdgeS001G012082P05AtanRatio q11EdgeS001G012082P05AtanIndex q11EdgeS001G012082P05AtanSeries q11EdgeS001G012082P05AtanShifted
    q11EdgeS001G012082P05AtanIndex_exact q11EdgeS001G012082P05AtanRatio_exact q11EdgeS001G012082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P05AtanSeries.lo = N3.frac (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6ac1b07312636652
  have hBridge5 : q11EdgeS001G012082P05AtanSeries.hi = N3.frac (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f91cd7fa71f80d0f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G012082P05AtanSeries.lo) = N3.frac (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G012082P05AtanSeries.hi) = N3.frac (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G012082P05AtanShifted.lo = N3.frac (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fded89941e9fd4d6
  have hBridge17 : q11EdgeS001G012082P05AtanShifted.hi = N3.frac (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_df492ffa0efd6b19
  have hInt18 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G012082P05AtanSeries.lo) = q11EdgeS001G012082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G012082P05AtanSeries.hi) = q11EdgeS001G012082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G012082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6b90816c93bb6ce1 : q11EdgeS001G012082P05AtanPositive.lo = N3.frac (109902953733610276017168051873944317677251219846528924431124156616865137929694870438577973091112862434292665467719552421417944750097999590626967994083658072113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9a283fef2082f14 : q11EdgeS001G012082P05AtanPositive.hi = N3.frac (109902953733676449283870285251479168786020342943480219969717282455883410963796330463148832240000943703435568834432274855008448010255946707660338590213916426191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G012082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P05AtanPositive_exact : atanP q11EdgeS001G012082P05AtanMagnitude = q11EdgeS001G012082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082P05AtanMagnitude q11EdgeS001G012082P05AtanReduced q11EdgeS001G012082P05AtanShifted q11EdgeS001G012082P05AtanPositive
    q11EdgeS001G012082P05AtanReduced_exact q11EdgeS001G012082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P05AtanMagnitude = N3.frac (3824339776255905909173) (230653225425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (230653225425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230653225424999999999 rfl
  have hInt7 : (1 : Int) * 230653225425000000000 < (3824339776255905909173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3593686550830905909172 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082P05AtanShifted.lo = N3.frac (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fded89941e9fd4d6
  have hBridge24 : q11EdgeS001G012082P05AtanShifted.hi = N3.frac (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_df492ffa0efd6b19
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (229783773160516899295925931101482412611941233577314800775199600141739546815897595061275563288050198418147711383581561171641946301722874282970619 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (109902953733610276017168051873944317677251219846528924431124156616865137929694870438577973091112862434292665467719552421417944750097999590626967994083658072113 : Int) * 100000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P05AtanShifted.hi) = N3.frac (109902953733610276017168051873944317677251219846528924431124156616865137929694870438577973091112862434292665467719552421417944750097999590626967994083658072113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (229783773157047514349720572492612142829394442775403522612833780334705545755601507499133254647700941554271604133384293742061258074995595872367109 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (109902953733676449283870285251479168786020342943480219969717282455883410963796330463148832240000943703435568834432274855008448010255946707660338590213916426191 : Int) * 200000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P05AtanShifted.lo) = N3.frac (109902953733676449283870285251479168786020342943480219969717282455883410963796330463148832240000943703435568834432274855008448010255946707660338590213916426191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082P05AtanPositive.lo = N3.frac (109902953733610276017168051873944317677251219846528924431124156616865137929694870438577973091112862434292665467719552421417944750097999590626967994083658072113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6b90816c93bb6ce1
  have hBridge46 : q11EdgeS001G012082P05AtanPositive.hi = N3.frac (109902953733676449283870285251479168786020342943480219969717282455883410963796330463148832240000943703435568834432274855008448010255946707660338590213916426191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d9a283fef2082f14
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (109902953733610276017168051873944317677251219846528924431124156616865137929694870438577973091112862434292665467719552421417944750097999590626967994083658072113 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (109902953733610276017168051873944317677251219846528924431124156616865137929694870438577973091112862434292665467719552421417944750097999590626967994083658072113 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P05AtanShifted.hi) = q11EdgeS001G012082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (109902953733676449283870285251479168786020342943480219969717282455883410963796330463148832240000943703435568834432274855008448010255946707660338590213916426191 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (109902953733676449283870285251479168786020342943480219969717282455883410963796330463148832240000943703435568834432274855008448010255946707660338590213916426191 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P05AtanShifted.lo) = q11EdgeS001G012082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082P05AtanValue_exact : atanI q11EdgeS001G012082P05AtanArgument = q11EdgeS001G012082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082P05AtanArgument q11EdgeS001G012082P05AtanMagnitude q11EdgeS001G012082P05AtanPositive q11EdgeS001G012082P05AtanValue
    q11EdgeS001G012082P05AtanMagnitude_exact q11EdgeS001G012082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P05AtanArgument = N3.frac (3824339776255905909173) (230653225425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (230653225425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230653225424999999999 rfl
  have hInt7 : (0 : Int) * 230653225425000000000 ≤ (3824339776255905909173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3824339776255905909173 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P05AtanPositive.lo = N3.frac (109902953733610276017168051873944317677251219846528924431124156616865137929694870438577973091112862434292665467719552421417944750097999590626967994083658072113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6b90816c93bb6ce1
  have hBridge10 : q11EdgeS001G012082P05AtanPositive.hi = N3.frac (109902953733676449283870285251479168786020342943480219969717282455883410963796330463148832240000943703435568834432274855008448010255946707660338590213916426191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d9a283fef2082f14
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1660875413831 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (109902953733610276017168051873944317677251219846528924431124156616865137929694870438577973091112862434292665467719552421417944750097999590626967994083658072113 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45744212365128273107975554049744180304592076581438324121708013021016425405936927653633669649913031453035512013800772759127420552945327264776424389566621810688 rfl
  have hInt13 : (109902953733610276017168051873944317677251219846528924431124156616865137929694870438577973091112862434292665467719552421417944750097999590626967994083658072113 : Int) * 1099511627776 < ((1660875413831 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27012343936861976636011759119845073584207423623362213712469155916965567334214204471318054526534701459596816398986471652019393070078999800823575610433378189311 rfl
  have hBridge14 : (rdn q11EdgeS001G012082P05AtanPositive.lo) = N3.frac (1660875413831) 1099511627776 := root129_rdn_cert (1660875413831 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1660875413833 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (109902953733676449283870285251479168786020342943480219969717282455883410963796330463148832240000943703435568834432274855008448010255946707660338590213916426191 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45745932250166023791970733652691890512829797007212206510517961616337101819884094177438122154154939633379280726579828139279848441808680462212273809290969481215 rfl
  have hInt17 : (109902953733676449283870285251479168786020342943480219969717282455883410963796330463148832240000943703435568834432274855008448010255946707660338590213916426191 : Int) * 1099511627776 ≤ (1660875413833 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27010624051824225952016579516897363375969703197588331323659207321644890920267037947513602022292793279253047686207416271866965181215646603387726190709030518784 rfl
  have hBridge18 : (rup q11EdgeS001G012082P05AtanPositive.hi) = N3.frac (1660875413833) 1099511627776 := root129_rup_cert (1660875413833 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082P05AtanValue.lo = N3.frac (1660875413831) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G012082P05AtanValue.hi = N3.frac (1660875413833) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1660875413831 : Int) * 1099511627776 = (1660875413831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082P05AtanPositive.lo) = q11EdgeS001G012082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1660875413833 : Int) * 1099511627776 = (1660875413833 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082P05AtanPositive.hi) = q11EdgeS001G012082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082P05 : EV := ⟨⟨((-406045058401 : Rat) / 549755813888), ((-12688908075 : Rat) / 17179869184)⟩, ⟨((935219756739 : Rat) / 2199023255552), ((935219756741 : Rat) / 2199023255552)⟩, ⟨((1660875413831 : Rat) / 1099511627776), ((1660875413833 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G012082P05AtU_exact : edge q11EdgeS001G012082P05U q11EdgeS001G012082Y = q11EdgeS001G012082P05 := by
  refine q11Edge082_exact q11EdgeS001G012082P05U q11EdgeS001G012082Y q11EdgeS001G012082P05LogArgument q11EdgeS001G012082P05AtanArgument q11EdgeS001G012082P05LogValue q11EdgeS001G012082P05AtanValue q11EdgeS001G012082P05
    q11EdgeS001G012082P05LogArgument_exact q11EdgeS001G012082P05AtanArgument_exact q11EdgeS001G012082P05LogValue_exact q11EdgeS001G012082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P05U = N3.frac (3824339776255905909173) (2504057963074613822500) := rfl
  have hBridge5 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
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
  have hInt17 : 0 < (2504057963074613822500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504057963074613822499 rfl
  have hInt18 : (0 : Int) * 2504057963074613822500 ≤ (3824339776255905909173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3824339776255905909173 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082P05LogValue.lo = N3.frac (935219756739) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G012082P05LogValue.hi = N3.frac (935219756741) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (935219756739 : Int) * (2199023255552 : Int) = (935219756739 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P05LogValue.lo) = N3.frac (935219756739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (935219756741 : Int) * (2199023255552 : Int) = (935219756741 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P05LogValue.hi) = N3.frac (935219756741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082P05AtanValue.lo = N3.frac (1660875413831) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G012082P05AtanValue.hi = N3.frac (1660875413833) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((935219756739 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263803498813 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1263803498813) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3824339776255905909173 : Int) * (-1263803498813 : Int) * (5506481694051247091439129067520000 : Int) = (-4833213989881939469267759191311649 : Int) * 2504057963074613822500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4833213989881939469267759191311649) (5506481694051247091439129067520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (1660875413831 : Int) * (8603877646955073580373639168 : Int) = (1197144597591255643291171875 : Int) * 1001623185229845529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082P05AtanValue.lo) = N3.frac (1197144597591255643291171875) (8603877646955073580373639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4833213989881939469267759191311649 : Int) * 8603877646955073580373639168 + (1197144597591255643291171875 : Int) * 5506481694051247091439129067520000) * (5506481694051247091439129067520000 : Int) = (-4067041447423535857561409191311649 : Int) * 5506481694051247091439129067520000 * 8603877646955073580373639168 := rfl
  have hBridge57 : ((q11EdgeS001G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P05AtanValue.lo)) = N3.frac (-4067041447423535857561409191311649) (5506481694051247091439129067520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((935219756741 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263803498811 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1263803498811) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3824339776255905909173 : Int) * (-1263803498811 : Int) * (5506481694051247091439129067520000 : Int) = (-4833213989874290789715247379493303 : Int) * 2504057963074613822500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4833213989874290789715247379493303) (5506481694051247091439129067520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (1660875413833 : Int) * (8603877646955073580373639168 : Int) = (1197144597592697225950078125 : Int) * 1001623185229845529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082P05AtanValue.hi) = N3.frac (1197144597592697225950078125) (8603877646955073580373639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4833213989874290789715247379493303 : Int) * 8603877646955073580373639168 + (1197144597592697225950078125 : Int) * 5506481694051247091439129067520000) * (5506481694051247091439129067520000 : Int) = (-4067041447414964565107197379493303 : Int) * 5506481694051247091439129067520000 * 8603877646955073580373639168 := rfl
  have hBridge77 : ((q11EdgeS001G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P05AtanValue.hi)) = N3.frac (-4067041447414964565107197379493303) (5506481694051247091439129067520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5506481694051247091439129067520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-812090116802 : Int) * 5506481694051247091439129067520000 ≤ (-4067041447423535857561409191311649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1041047019716000895991155970277376 rfl
  have hInt80 : (-4067041447423535857561409191311649 : Int) * 1099511627776 < ((-812090116802 : Int)+1) * 5506481694051247091439129067520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4465434674335246195447973097242623 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P05AtanValue.lo))) = N3.frac (-812090116802) 1099511627776 := root129_rdn_cert (-812090116802 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5506481694051247091439129067520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-812090116800 : Int)-1) * 5506481694051247091439129067520000 < (-4067041447414964565107197379493303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4958801044139328964027831782735871 rfl
  have hInt84 : (-4067041447414964565107197379493303 : Int) * 1099511627776 ≤ (-812090116800 : Int) * 5506481694051247091439129067520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 547680649911918127411297284784128 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P05AtanValue.hi))) = N3.frac (-812090116800) 1099511627776 := root129_rup_cert (-812090116800 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082P05.g.lo = N3.frac (-406045058401) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-812090116802 : Int) * 549755813888 = (-406045058401 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P05AtanValue.lo))) = q11EdgeS001G012082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082P05.g.hi = N3.frac (-12688908075) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-812090116800 : Int) * 17179869184 = (-12688908075 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P05AtanValue.hi))) = q11EdgeS001G012082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082P05.l.lo = N3.frac (935219756739) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (935219756739 : Int) * 2199023255552 = (935219756739 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P05LogValue.lo) = q11EdgeS001G012082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082P05.l.hi = N3.frac (935219756741) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (935219756741 : Int) * 2199023255552 = (935219756741 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P05LogValue.hi) = q11EdgeS001G012082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082P05.a.lo = N3.frac (1660875413831) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1660875413831 : Int) * 1099511627776 = (1660875413831 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G012082P05AtanValue.lo = q11EdgeS001G012082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082P05.a.hi = N3.frac (1660875413833) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1660875413833 : Int) * 1099511627776 = (1660875413833 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G012082P05AtanValue.hi = q11EdgeS001G012082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082P05_exact : edge (q11EdgeS001G012082X - pinnedEdge 5) q11EdgeS001G012082Y = q11EdgeS001G012082P05 := by
  rw [q11EdgeS001G012082P05U_exact]
  exact q11EdgeS001G012082P05AtU_exact

end Li2Lean.P0.Q11Data
end
