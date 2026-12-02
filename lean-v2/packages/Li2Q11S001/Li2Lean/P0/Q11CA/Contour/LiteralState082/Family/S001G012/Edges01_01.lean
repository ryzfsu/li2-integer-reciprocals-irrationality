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
def q11EdgeS001G012082P01U : Rat := ((5076368757793212820423 : Rat) / 2504057963074613822500)
def q11EdgeS001G012082P01LogArgument : Rat := ((25822720675497962474554149026905410445898929 : Rat) / 6270306282437384041767554357508061506250000)
def q11EdgeS001G012082P01AtanArgument : Rat := ((725195536827601831489 : Rat) / 32950460775000000000)
theorem q11EdgeS001G012082P01U_exact : q11EdgeS001G012082X - pinnedEdge 1 = q11EdgeS001G012082P01U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030780987892386007721 : Int) * 32 - (12 : Int) * 5008115926149227645000) * (2504057963074613822500 : Int) = (5076368757793212820423 : Int) * 5008115926149227645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G012082X - pinnedEdge 1) = N3.frac (5076368757793212820423) (2504057963074613822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082P01U = N3.frac (5076368757793212820423) (2504057963074613822500) := rfl
  have hInt9 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5076368757793212820423 : Int) * 2504057963074613822500 = (5076368757793212820423 : Int) * 2504057963074613822500 := rfl
  have hBridge12 : (q11EdgeS001G012082X - pinnedEdge 1) = q11EdgeS001G012082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G012082P01LogArgument_exact : q11EdgeS001G012082P01U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082P01LogArgument := by
  have hBridge1 : q11EdgeS001G012082P01U = N3.frac (5076368757793212820423) (2504057963074613822500) := rfl
  have hInt2 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5076368757793212820423 : Int) * (5076368757793212820423 : Int) * (6270306282437384041767554357508061506250000 : Int) = (25769519765099006608123524026905410445898929 : Int) * 2504057963074613822500 * 2504057963074613822500 := rfl
  have hBridge6 : (q11EdgeS001G012082P01U * q11EdgeS001G012082P01U) = N3.frac (25769519765099006608123524026905410445898929) (6270306282437384041767554357508061506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P01U ^ 2) = (q11EdgeS001G012082P01U * q11EdgeS001G012082P01U) := pow_two q11EdgeS001G012082P01U
  have hBridge8 : (q11EdgeS001G012082P01U ^ 2) = N3.frac (25769519765099006608123524026905410445898929) (6270306282437384041767554357508061506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((25769519765099006608123524026905410445898929 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 6270306282437384041767554357508061506250000) * (6270306282437384041767554357508061506250000 : Int) = (25822720675497962474554149026905410445898929 : Int) * 6270306282437384041767554357508061506250000 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082P01U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (25822720675497962474554149026905410445898929) (6270306282437384041767554357508061506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082P01LogArgument = N3.frac (25822720675497962474554149026905410445898929) (6270306282437384041767554357508061506250000) := rfl
  have hInt23 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25822720675497962474554149026905410445898929 : Int) * 6270306282437384041767554357508061506250000 = (25822720675497962474554149026905410445898929 : Int) * 6270306282437384041767554357508061506250000 := rfl
  have hBridge26 : ((q11EdgeS001G012082P01U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082P01AtanArgument_exact : q11EdgeS001G012082P01U / q11EdgeS001G012082Y = q11EdgeS001G012082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G012082P01U = N3.frac (5076368757793212820423) (2504057963074613822500) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32950460775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5076368757793212820423 : Int) * 1001623185229845529 * (32950460775000000000 : Int) = (725195536827601831489 : Int) * 2504057963074613822500 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082P01U / q11EdgeS001G012082Y) = N3.frac (725195536827601831489) (32950460775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082P01AtanArgument = N3.frac (725195536827601831489) (32950460775000000000) := rfl
  have hInt10 : (32950460775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32950460775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (725195536827601831489 : Int) * 32950460775000000000 = (725195536827601831489 : Int) * 32950460775000000000 := rfl
  have hBridge13 : (q11EdgeS001G012082P01U / q11EdgeS001G012082Y) = q11EdgeS001G012082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082P01LogK : Int := 2
def q11EdgeS001G012082P01LogDown : Rat := ((566008667771 : Rat) / 549755813888)
def q11EdgeS001G012082P01LogUp : Rat := ((1132017335543 : Rat) / 1099511627776)
def q11EdgeS001G012082P01LogY : Rat := ((16252853883 : Rat) / 1115764481659)
theorem q11EdgeS001G012082P01LogK_exact : logRed q11EdgeS001G012082P01LogArgument = q11EdgeS001G012082P01LogK := by
  have hBridge1 : q11EdgeS001G012082P01LogArgument = N3.frac (25822720675497962474554149026905410445898929) (6270306282437384041767554357508061506250000) := rfl
  have hInt2 : (6270306282437384041767554357508061506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2210197246153735858039561797982976654060831 : Int) * 25822720675497962474554149026905410445898929 + (9102156027854716629865024719660698412033207 : Int) * 6270306282437384041767554357508061506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082P01LogArgument.num = (25822720675497962474554149026905410445898929 : Int) ∧ q11EdgeS001G012082P01LogArgument.den = (6270306282437384041767554357508061506250000 : Nat) := N3.canonical hInt2 (-2210197246153735858039561797982976654060831) (9102156027854716629865024719660698412033207) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25822720675497962474554149026905410445898929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25822720675497962474554149026905410445898929 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25822720675497962474554149026905410445898929 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6270306282437384041767554357508061506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6270306282437384041767554357508061506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6270306282437384041767554357508061506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25822720675497962474554149026905410445898929 : Int) * 1 * (25081225129749536167070217430032246025000000 : Int) = (25822720675497962474554149026905410445898929 : Int) * 6270306282437384041767554357508061506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G012082P01LogArgument / pow2z (2 : Int)) = N3.frac (25822720675497962474554149026905410445898929) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25081225129749536167070217430032246025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081225129749536167070217430032246024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25822720675497962474554149026905410445898929 : Int) * 3 ≤ (4 : Int) * 25081225129749536167070217430032246025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22856738492504257244618422639412752762303213 rfl
  have hBridge42 : (q11EdgeS001G012082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25081225129749536167070217430032246025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081225129749536167070217430032246024999999 rfl
  have hInt45 : (2 : Int) * 25081225129749536167070217430032246025000000 ≤ (25822720675497962474554149026905410445898929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27305711766994815089522012220651739287696787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G012082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G012082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25822720675497962474554149026905410445898929 : Int) - (Nat.log2 6270306282437384041767554357508061506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G012082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G012082P01LogDown_exact : rdn (q11EdgeS001G012082P01LogArgument / pow2z q11EdgeS001G012082P01LogK) = q11EdgeS001G012082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G012082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P01LogArgument = N3.frac (25822720675497962474554149026905410445898929) (6270306282437384041767554357508061506250000) := rfl
  have hInt10 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25822720675497962474554149026905410445898929 : Int) * 1 * (25081225129749536167070217430032246025000000 : Int) = (25822720675497962474554149026905410445898929 : Int) * 6270306282437384041767554357508061506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P01LogArgument / pow2z q11EdgeS001G012082P01LogK) = N3.frac (25822720675497962474554149026905410445898929) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25081225129749536167070217430032246025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1132017335542 : Int) * 25081225129749536167070217430032246025000000 ≤ (25822720675497962474554149026905410445898929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13611830111206480859544302989404687815051904 rfl
  have hInt18 : (25822720675497962474554149026905410445898929 : Int) * 1099511627776 < ((1132017335542 : Int)+1) * 25081225129749536167070217430032246025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11469395018543055307525914440627558209948095 rfl
  have hBridge19 : (rdn (q11EdgeS001G012082P01LogArgument / pow2z q11EdgeS001G012082P01LogK)) = N3.frac (1132017335542) 1099511627776 := root129_rdn_cert (1132017335542 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P01LogDown = N3.frac (566008667771) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132017335542 : Int) * 549755813888 = (566008667771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G012082P01LogArgument / pow2z q11EdgeS001G012082P01LogK)) = q11EdgeS001G012082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P01LogUp_exact : rup (q11EdgeS001G012082P01LogArgument / pow2z q11EdgeS001G012082P01LogK) = q11EdgeS001G012082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G012082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P01LogArgument = N3.frac (25822720675497962474554149026905410445898929) (6270306282437384041767554357508061506250000) := rfl
  have hInt10 : (6270306282437384041767554357508061506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25822720675497962474554149026905410445898929 : Int) * 1 * (25081225129749536167070217430032246025000000 : Int) = (25822720675497962474554149026905410445898929 : Int) * 6270306282437384041767554357508061506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P01LogArgument / pow2z q11EdgeS001G012082P01LogK) = N3.frac (25822720675497962474554149026905410445898929) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25081225129749536167070217430032246025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1132017335543 : Int)-1) * 25081225129749536167070217430032246025000000 < (25822720675497962474554149026905410445898929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13611830111206480859544302989404687815051903 rfl
  have hInt18 : (25822720675497962474554149026905410445898929 : Int) * 1099511627776 ≤ (1132017335543 : Int) * 25081225129749536167070217430032246025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11469395018543055307525914440627558209948096 rfl
  have hBridge19 : (rup (q11EdgeS001G012082P01LogArgument / pow2z q11EdgeS001G012082P01LogK)) = N3.frac (1132017335543) 1099511627776 := root129_rup_cert (1132017335543 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P01LogUp = N3.frac (1132017335543) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132017335543 : Int) * 1099511627776 = (1132017335543 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G012082P01LogArgument / pow2z q11EdgeS001G012082P01LogK)) = q11EdgeS001G012082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P01LogY_exact : logCoordinate q11EdgeS001G012082P01LogDown = q11EdgeS001G012082P01LogY := by
  have hBridge1 : q11EdgeS001G012082P01LogDown = N3.frac (566008667771) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((566008667771 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (16252853883 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082P01LogDown - (1 : Rat)) = N3.frac (16252853883) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((566008667771 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1115764481659 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082P01LogDown + (1 : Rat)) = N3.frac (1115764481659) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16252853883 : Int) * 549755813888 * (1115764481659 : Int) = (16252853883 : Int) * 549755813888 * (1115764481659 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082P01LogDown - (1 : Rat)) / (q11EdgeS001G012082P01LogDown + (1 : Rat))) = N3.frac (16252853883) (1115764481659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082P01LogDown = ((q11EdgeS001G012082P01LogDown - (1 : Rat)) / (q11EdgeS001G012082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082P01LogDown = N3.frac (16252853883) (1115764481659) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082P01LogY = N3.frac (16252853883) (1115764481659) := rfl
  have hInt23 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16252853883 : Int) * 1115764481659 = (16252853883 : Int) * 1115764481659 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082P01LogDown = q11EdgeS001G012082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082P01LogH0 : Rat := ((164482134174705126390620181963984740388731041297924440423691462296315273197628096149509755966031415439452543247701811267316 : Rat) / 164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055)
def q11EdgeS001G012082P01LogH1 : Rat := ((132129028958784601383466803833323503706834278641765715785314495471783962790916237227284644649614647 : Rat) / 396336621272038287926542761132396255625764637143158131419289205479382388856492305207063137496040965)
def q11EdgeS001G012082P01LogH2 : Rat := ((21227248635348301363188822030062943948763782609248346387408766927358223776 : Rat) / 106120156893020387216775971913094565970901980615590468747846011590832822255)
def q11EdgeS001G012082P01LogH3 : Rat := ((17051182146176604677483135448296518874441445703495 : Rat) / 119338576849128054613603386517176237156949575487997)
def q11EdgeS001G012082P01LogH4 : Rat := ((13696611561183625754914292 : Rat) / 123248107474645917791835819)
def q11EdgeS001G012082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P01LogP1 : Rat := ((264155259342148177689 : Rat) / 1244930378531776947392281)
def q11EdgeS001G012082P01LogP2 : Rat := ((69778001038117562104697008397903517380721 : Rat) / 1549851647391273436540303721002288794246098382961)
def q11EdgeS001G012082P01LogP3 : Rat := ((18432225960600629388187897470942743541547975241596028570933769 : Rat) / 1929457398054916131214108580238083017652763283919826704506291119833324041)
def q11EdgeS001G012082P01LogP4 : Rat := ((4868969428875535574771168454177273495995614192468100287606180309485738936462479841 : Rat) / 2402040128921444169251774309893310640156149316019140190419934578662923568827226092164019015127521)
def q11EdgeS001G012082P01LogP5 : Rat := ((1286163882213608195830607462047673802022554156288944515399850872321056910552130524025864252720048467449 : Rat) / 2990372726946691789204114055755261211927368853020260130274372107613919964344410789586972012774728170507591476331626065401)
def q11EdgeS001G012082P01LogP6 : Rat := ((339746953862639794802952517905413334390279336799555684353652360620634892507644503263729628008027943382996008904432584545361 : Rat) / 3722805850908847075284216825698816950223577067107924703518889153899222595166080624556103295472472347035021221909814868016063012109412715308569681)
theorem q11EdgeS001G012082P01LogH6_exact : hsum (q11EdgeS001G012082P01LogY ^ 2) 6 0 = q11EdgeS001G012082P01LogH6 := by
  have hBridge1 : q11EdgeS001G012082P01LogY = N3.frac (16252853883) (1115764481659) := rfl
  have hInt2 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16252853883 : Int) * (16252853883 : Int) * (1244930378531776947392281 : Int) = (264155259342148177689 : Int) * 1115764481659 * 1115764481659 := rfl
  have hBridge6 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) = N3.frac (264155259342148177689) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P01LogY ^ 2) = (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) := pow_two q11EdgeS001G012082P01LogY
  have hBridge8 : (q11EdgeS001G012082P01LogY ^ 2) = N3.frac (264155259342148177689) (1244930378531776947392281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082P01LogH5_exact : hsum (q11EdgeS001G012082P01LogY ^ 2) 5 1 = q11EdgeS001G012082P01LogH5 := by
  have hBridge1 : q11EdgeS001G012082P01LogY = N3.frac (16252853883) (1115764481659) := rfl
  have hInt2 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16252853883 : Int) * (16252853883 : Int) * (1244930378531776947392281 : Int) = (264155259342148177689 : Int) * 1115764481659 * 1115764481659 := rfl
  have hBridge6 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) = N3.frac (264155259342148177689) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P01LogY ^ 2) = (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) := pow_two q11EdgeS001G012082P01LogY
  have hBridge8 : (q11EdgeS001G012082P01LogY ^ 2) = N3.frac (264155259342148177689) (1244930378531776947392281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (264155259342148177689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1244930378531776947392281 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH6)) = q11EdgeS001G012082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P01LogY ^ 2) 5 0 q11EdgeS001G012082P01LogH6 q11EdgeS001G012082P01LogH5 q11EdgeS001G012082P01LogH6_exact hBridge32
theorem q11EdgeS001G012082P01LogH4_exact : hsum (q11EdgeS001G012082P01LogY ^ 2) 4 2 = q11EdgeS001G012082P01LogH4 := by
  have hBridge1 : q11EdgeS001G012082P01LogY = N3.frac (16252853883) (1115764481659) := rfl
  have hInt2 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16252853883 : Int) * (16252853883 : Int) * (1244930378531776947392281 : Int) = (264155259342148177689 : Int) * 1115764481659 * 1115764481659 := rfl
  have hBridge6 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) = N3.frac (264155259342148177689) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P01LogY ^ 2) = (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) := pow_two q11EdgeS001G012082P01LogY
  have hBridge8 : (q11EdgeS001G012082P01LogY ^ 2) = N3.frac (264155259342148177689) (1244930378531776947392281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P01LogH4 = N3.frac (13696611561183625754914292) (123248107474645917791835819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13694234163849546421315091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (264155259342148177689 : Int) * (1 : Int) * (13694234163849546421315091 : Int) = (264155259342148177689 : Int) * 1244930378531776947392281 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH5) = N3.frac (264155259342148177689) (13694234163849546421315091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13694234163849546421315091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123248107474645917791835819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13694234163849546421315091 + (264155259342148177689 : Int) * 9) * (123248107474645917791835819 : Int) = (13696611561183625754914292 : Int) * 9 * 13694234163849546421315091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH5)) = N3.frac (13696611561183625754914292) (123248107474645917791835819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123248107474645917791835819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123248107474645917791835819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13696611561183625754914292 : Int) * 123248107474645917791835819 = (13696611561183625754914292 : Int) * 123248107474645917791835819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH5)) = q11EdgeS001G012082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P01LogY ^ 2) 4 1 q11EdgeS001G012082P01LogH5 q11EdgeS001G012082P01LogH4 q11EdgeS001G012082P01LogH5_exact hBridge32
theorem q11EdgeS001G012082P01LogH3_exact : hsum (q11EdgeS001G012082P01LogY ^ 2) 3 3 = q11EdgeS001G012082P01LogH3 := by
  have hBridge1 : q11EdgeS001G012082P01LogY = N3.frac (16252853883) (1115764481659) := rfl
  have hInt2 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16252853883 : Int) * (16252853883 : Int) * (1244930378531776947392281 : Int) = (264155259342148177689 : Int) * 1115764481659 * 1115764481659 := rfl
  have hBridge6 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) = N3.frac (264155259342148177689) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P01LogY ^ 2) = (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) := pow_two q11EdgeS001G012082P01LogY
  have hBridge8 : (q11EdgeS001G012082P01LogY ^ 2) = N3.frac (264155259342148177689) (1244930378531776947392281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P01LogH3 = N3.frac (17051182146176604677483135448296518874441445703495) (119338576849128054613603386517176237156949575487997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P01LogH4 = N3.frac (13696611561183625754914292) (123248107474645917791835819) := rfl
  have hInt19 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123248107474645917791835819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17048368121304007801943340931025176736707082212571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (264155259342148177689 : Int) * (13696611561183625754914292 : Int) * (17048368121304007801943340931025176736707082212571 : Int) = (402003553228125077113502467334591104909070132 : Int) * 1244930378531776947392281 * 123248107474645917791835819 := rfl
  have hBridge23 : ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH4) = N3.frac (402003553228125077113502467334591104909070132) (17048368121304007801943340931025176736707082212571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17048368121304007801943340931025176736707082212571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119338576849128054613603386517176237156949575487997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17048368121304007801943340931025176736707082212571 + (402003553228125077113502467334591104909070132 : Int) * 7) * (119338576849128054613603386517176237156949575487997 : Int) = (17051182146176604677483135448296518874441445703495 : Int) * 7 * 17048368121304007801943340931025176736707082212571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH4)) = N3.frac (17051182146176604677483135448296518874441445703495) (119338576849128054613603386517176237156949575487997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119338576849128054613603386517176237156949575487997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119338576849128054613603386517176237156949575487997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17051182146176604677483135448296518874441445703495 : Int) * 119338576849128054613603386517176237156949575487997 = (17051182146176604677483135448296518874441445703495 : Int) * 119338576849128054613603386517176237156949575487997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH4)) = q11EdgeS001G012082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P01LogY ^ 2) 3 2 q11EdgeS001G012082P01LogH4 q11EdgeS001G012082P01LogH3 q11EdgeS001G012082P01LogH4_exact hBridge32
theorem q11EdgeS001G012082P01LogH2_exact : hsum (q11EdgeS001G012082P01LogY ^ 2) 2 4 = q11EdgeS001G012082P01LogH2 := by
  have hBridge1 : q11EdgeS001G012082P01LogY = N3.frac (16252853883) (1115764481659) := rfl
  have hInt2 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16252853883 : Int) * (16252853883 : Int) * (1244930378531776947392281 : Int) = (264155259342148177689 : Int) * 1115764481659 * 1115764481659 := rfl
  have hBridge6 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) = N3.frac (264155259342148177689) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P01LogY ^ 2) = (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) := pow_two q11EdgeS001G012082P01LogY
  have hBridge8 : (q11EdgeS001G012082P01LogY ^ 2) = N3.frac (264155259342148177689) (1244930378531776947392281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P01LogH2 = N3.frac (21227248635348301363188822030062943948763782609248346387408766927358223776) (106120156893020387216775971913094565970901980615590468747846011590832822255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P01LogH3 = N3.frac (17051182146176604677483135448296518874441445703495) (119338576849128054613603386517176237156949575487997) := rfl
  have hInt19 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119338576849128054613603386517176237156949575487997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21224031378604077443355194382618913194180396123118093749569202318166564451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (264155259342148177689 : Int) * (17051182146176604677483135448296518874441445703495 : Int) * (21224031378604077443355194382618913194180396123118093749569202318166564451 : Int) = (643451348844783966725529488806150916677297226050527567912921838331865 : Int) * 1244930378531776947392281 * 119338576849128054613603386517176237156949575487997 := rfl
  have hBridge23 : ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH3) = N3.frac (643451348844783966725529488806150916677297226050527567912921838331865) (21224031378604077443355194382618913194180396123118093749569202318166564451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21224031378604077443355194382618913194180396123118093749569202318166564451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106120156893020387216775971913094565970901980615590468747846011590832822255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21224031378604077443355194382618913194180396123118093749569202318166564451 + (643451348844783966725529488806150916677297226050527567912921838331865 : Int) * 5) * (106120156893020387216775971913094565970901980615590468747846011590832822255 : Int) = (21227248635348301363188822030062943948763782609248346387408766927358223776 : Int) * 5 * 21224031378604077443355194382618913194180396123118093749569202318166564451 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH3)) = N3.frac (21227248635348301363188822030062943948763782609248346387408766927358223776) (106120156893020387216775971913094565970901980615590468747846011590832822255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106120156893020387216775971913094565970901980615590468747846011590832822255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106120156893020387216775971913094565970901980615590468747846011590832822255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21227248635348301363188822030062943948763782609248346387408766927358223776 : Int) * 106120156893020387216775971913094565970901980615590468747846011590832822255 = (21227248635348301363188822030062943948763782609248346387408766927358223776 : Int) * 106120156893020387216775971913094565970901980615590468747846011590832822255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH3)) = q11EdgeS001G012082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P01LogY ^ 2) 2 3 q11EdgeS001G012082P01LogH3 q11EdgeS001G012082P01LogH2 q11EdgeS001G012082P01LogH3_exact hBridge32
theorem q11EdgeS001G012082P01LogH1_exact : hsum (q11EdgeS001G012082P01LogY ^ 2) 1 5 = q11EdgeS001G012082P01LogH1 := by
  have hBridge1 : q11EdgeS001G012082P01LogY = N3.frac (16252853883) (1115764481659) := rfl
  have hInt2 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16252853883 : Int) * (16252853883 : Int) * (1244930378531776947392281 : Int) = (264155259342148177689 : Int) * 1115764481659 * 1115764481659 := rfl
  have hBridge6 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) = N3.frac (264155259342148177689) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P01LogY ^ 2) = (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) := pow_two q11EdgeS001G012082P01LogY
  have hBridge8 : (q11EdgeS001G012082P01LogY ^ 2) = N3.frac (264155259342148177689) (1244930378531776947392281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P01LogH1 = N3.frac (132129028958784601383466803833323503706834278641765715785314495471783962790916237227284644649614647) (396336621272038287926542761132396255625764637143158131419289205479382388856492305207063137496040965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P01LogH2 = N3.frac (21227248635348301363188822030062943948763782609248346387408766927358223776) (106120156893020387216775971913094565970901980615590468747846011590832822255) := rfl
  have hInt19 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106120156893020387216775971913094565970901980615590468747846011590832822255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132112207090679429308847587044132085208588212381052710473096401826460796285497435069021045832013655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (264155259342148177689 : Int) * (21227248635348301363188822030062943948763782609248346387408766927358223776 : Int) * (132112207090679429308847587044132085208588212381052710473096401826460796285497435069021045832013655 : Int) = (5607289368390691539738929730472832748688753571001770739364548441055501806267386087866272533664 : Int) * 1244930378531776947392281 * 106120156893020387216775971913094565970901980615590468747846011590832822255 := rfl
  have hBridge23 : ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH2) = N3.frac (5607289368390691539738929730472832748688753571001770739364548441055501806267386087866272533664) (132112207090679429308847587044132085208588212381052710473096401826460796285497435069021045832013655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132112207090679429308847587044132085208588212381052710473096401826460796285497435069021045832013655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396336621272038287926542761132396255625764637143158131419289205479382388856492305207063137496040965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 132112207090679429308847587044132085208588212381052710473096401826460796285497435069021045832013655 + (5607289368390691539738929730472832748688753571001770739364548441055501806267386087866272533664 : Int) * 3) * (396336621272038287926542761132396255625764637143158131419289205479382388856492305207063137496040965 : Int) = (132129028958784601383466803833323503706834278641765715785314495471783962790916237227284644649614647 : Int) * 3 * 132112207090679429308847587044132085208588212381052710473096401826460796285497435069021045832013655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH2)) = N3.frac (132129028958784601383466803833323503706834278641765715785314495471783962790916237227284644649614647) (396336621272038287926542761132396255625764637143158131419289205479382388856492305207063137496040965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396336621272038287926542761132396255625764637143158131419289205479382388856492305207063137496040965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396336621272038287926542761132396255625764637143158131419289205479382388856492305207063137496040965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132129028958784601383466803833323503706834278641765715785314495471783962790916237227284644649614647 : Int) * 396336621272038287926542761132396255625764637143158131419289205479382388856492305207063137496040965 = (132129028958784601383466803833323503706834278641765715785314495471783962790916237227284644649614647 : Int) * 396336621272038287926542761132396255625764637143158131419289205479382388856492305207063137496040965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH2)) = q11EdgeS001G012082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P01LogY ^ 2) 1 4 q11EdgeS001G012082P01LogH2 q11EdgeS001G012082P01LogH1 q11EdgeS001G012082P01LogH2_exact hBridge32
theorem q11EdgeS001G012082P01LogH0_exact : hsum (q11EdgeS001G012082P01LogY ^ 2) 0 6 = q11EdgeS001G012082P01LogH0 := by
  have hBridge1 : q11EdgeS001G012082P01LogY = N3.frac (16252853883) (1115764481659) := rfl
  have hInt2 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16252853883 : Int) * (16252853883 : Int) * (1244930378531776947392281 : Int) = (264155259342148177689 : Int) * 1115764481659 * 1115764481659 := rfl
  have hBridge6 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) = N3.frac (264155259342148177689) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P01LogY ^ 2) = (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) := pow_two q11EdgeS001G012082P01LogY
  have hBridge8 : (q11EdgeS001G012082P01LogY ^ 2) = N3.frac (264155259342148177689) (1244930378531776947392281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P01LogH0 = N3.frac (164482134174705126390620181963984740388731041297924440423691462296315273197628096149509755966031415439452543247701811267316) (164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P01LogH1 = N3.frac (132129028958784601383466803833323503706834278641765715785314495471783962790916237227284644649614647) (396336621272038287926542761132396255625764637143158131419289205479382388856492305207063137496040965) := rfl
  have hInt19 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396336621272038287926542761132396255625764637143158131419289205479382388856492305207063137496040965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (264155259342148177689 : Int) * (132129028958784601383466803833323503706834278641765715785314495471783962790916237227284644649614647 : Int) * (164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055 : Int) = (11634192637077984393908897445373732725754381810133258600996377549675158685502722226295263421366061535012049462377670261 : Int) * 1244930378531776947392281 * 396336621272038287926542761132396255625764637143158131419289205479382388856492305207063137496040965 := rfl
  have hBridge23 : ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH1) = N3.frac (11634192637077984393908897445373732725754381810133258600996377549675158685502722226295263421366061535012049462377670261) (164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055 + (11634192637077984393908897445373732725754381810133258600996377549675158685502722226295263421366061535012049462377670261 : Int) * 1) * (164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055 : Int) = (164482134174705126390620181963984740388731041297924440423691462296315273197628096149509755966031415439452543247701811267316 : Int) * 1 * 164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH1)) = N3.frac (164482134174705126390620181963984740388731041297924440423691462296315273197628096149509755966031415439452543247701811267316) (164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164482134174705126390620181963984740388731041297924440423691462296315273197628096149509755966031415439452543247701811267316 : Int) * 164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055 = (164482134174705126390620181963984740388731041297924440423691462296315273197628096149509755966031415439452543247701811267316 : Int) * 164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P01LogY ^ 2) * q11EdgeS001G012082P01LogH1)) = q11EdgeS001G012082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P01LogY ^ 2) 0 5 q11EdgeS001G012082P01LogH1 q11EdgeS001G012082P01LogH0 q11EdgeS001G012082P01LogH1_exact hBridge32
theorem q11EdgeS001G012082P01LogP0_exact : (q11EdgeS001G012082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P01LogP0 := by
  have hBridge1 : q11EdgeS001G012082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082P01LogP1_exact : (q11EdgeS001G012082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P01LogP1 := by
  have hBridge1 : q11EdgeS001G012082P01LogP1 = N3.frac (264155259342148177689) (1244930378531776947392281) := rfl
  have hBridge2 : q11EdgeS001G012082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P01LogY = N3.frac (16252853883) (1115764481659) := rfl
  have hInt4 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16252853883 : Int) * (16252853883 : Int) * (1244930378531776947392281 : Int) = (264155259342148177689 : Int) * 1115764481659 * 1115764481659 := rfl
  have hBridge8 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) = N3.frac (264155259342148177689) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P01LogY ^ 2) = (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) := pow_two q11EdgeS001G012082P01LogY
  have hBridge10 : (q11EdgeS001G012082P01LogY ^ 2) = N3.frac (264155259342148177689) (1244930378531776947392281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (264155259342148177689 : Int) * (1244930378531776947392281 : Int) = (264155259342148177689 : Int) * 1 * 1244930378531776947392281 := rfl
  have hBridge15 : (q11EdgeS001G012082P01LogP0 * (q11EdgeS001G012082P01LogY ^ 2)) = N3.frac (264155259342148177689) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (264155259342148177689 : Int) * 1244930378531776947392281 = (264155259342148177689 : Int) * 1244930378531776947392281 := rfl
  have hBridge19 : (q11EdgeS001G012082P01LogP0 * (q11EdgeS001G012082P01LogY ^ 2)) = q11EdgeS001G012082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P01LogY ^ 2) 0 q11EdgeS001G012082P01LogP0 q11EdgeS001G012082P01LogP1 q11EdgeS001G012082P01LogP0_exact hBridge19
theorem q11EdgeS001G012082P01LogP2_exact : (q11EdgeS001G012082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P01LogP2 := by
  have hBridge1 : q11EdgeS001G012082P01LogP2 = N3.frac (69778001038117562104697008397903517380721) (1549851647391273436540303721002288794246098382961) := rfl
  have hBridge2 : q11EdgeS001G012082P01LogP1 = N3.frac (264155259342148177689) (1244930378531776947392281) := rfl
  have hBridge3 : q11EdgeS001G012082P01LogY = N3.frac (16252853883) (1115764481659) := rfl
  have hInt4 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16252853883 : Int) * (16252853883 : Int) * (1244930378531776947392281 : Int) = (264155259342148177689 : Int) * 1115764481659 * 1115764481659 := rfl
  have hBridge8 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) = N3.frac (264155259342148177689) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P01LogY ^ 2) = (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) := pow_two q11EdgeS001G012082P01LogY
  have hBridge10 : (q11EdgeS001G012082P01LogY ^ 2) = N3.frac (264155259342148177689) (1244930378531776947392281) := hBridge9.trans hBridge8
  have hInt11 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1549851647391273436540303721002288794246098382961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (264155259342148177689 : Int) * (264155259342148177689 : Int) * (1549851647391273436540303721002288794246098382961 : Int) = (69778001038117562104697008397903517380721 : Int) * 1244930378531776947392281 * 1244930378531776947392281 := rfl
  have hBridge15 : (q11EdgeS001G012082P01LogP1 * (q11EdgeS001G012082P01LogY ^ 2)) = N3.frac (69778001038117562104697008397903517380721) (1549851647391273436540303721002288794246098382961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1549851647391273436540303721002288794246098382961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1549851647391273436540303721002288794246098382961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69778001038117562104697008397903517380721 : Int) * 1549851647391273436540303721002288794246098382961 = (69778001038117562104697008397903517380721 : Int) * 1549851647391273436540303721002288794246098382961 := rfl
  have hBridge19 : (q11EdgeS001G012082P01LogP1 * (q11EdgeS001G012082P01LogY ^ 2)) = q11EdgeS001G012082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P01LogY ^ 2) 1 q11EdgeS001G012082P01LogP1 q11EdgeS001G012082P01LogP2 q11EdgeS001G012082P01LogP1_exact hBridge19
theorem q11EdgeS001G012082P01LogP3_exact : (q11EdgeS001G012082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P01LogP3 := by
  have hBridge1 : q11EdgeS001G012082P01LogP3 = N3.frac (18432225960600629388187897470942743541547975241596028570933769) (1929457398054916131214108580238083017652763283919826704506291119833324041) := rfl
  have hBridge2 : q11EdgeS001G012082P01LogP2 = N3.frac (69778001038117562104697008397903517380721) (1549851647391273436540303721002288794246098382961) := rfl
  have hBridge3 : q11EdgeS001G012082P01LogY = N3.frac (16252853883) (1115764481659) := rfl
  have hInt4 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16252853883 : Int) * (16252853883 : Int) * (1244930378531776947392281 : Int) = (264155259342148177689 : Int) * 1115764481659 * 1115764481659 := rfl
  have hBridge8 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) = N3.frac (264155259342148177689) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P01LogY ^ 2) = (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) := pow_two q11EdgeS001G012082P01LogY
  have hBridge10 : (q11EdgeS001G012082P01LogY ^ 2) = N3.frac (264155259342148177689) (1244930378531776947392281) := hBridge9.trans hBridge8
  have hInt11 : (1549851647391273436540303721002288794246098382961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1929457398054916131214108580238083017652763283919826704506291119833324041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69778001038117562104697008397903517380721 : Int) * (264155259342148177689 : Int) * (1929457398054916131214108580238083017652763283919826704506291119833324041 : Int) = (18432225960600629388187897470942743541547975241596028570933769 : Int) * 1549851647391273436540303721002288794246098382961 * 1244930378531776947392281 := rfl
  have hBridge15 : (q11EdgeS001G012082P01LogP2 * (q11EdgeS001G012082P01LogY ^ 2)) = N3.frac (18432225960600629388187897470942743541547975241596028570933769) (1929457398054916131214108580238083017652763283919826704506291119833324041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1929457398054916131214108580238083017652763283919826704506291119833324041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1929457398054916131214108580238083017652763283919826704506291119833324041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18432225960600629388187897470942743541547975241596028570933769 : Int) * 1929457398054916131214108580238083017652763283919826704506291119833324041 = (18432225960600629388187897470942743541547975241596028570933769 : Int) * 1929457398054916131214108580238083017652763283919826704506291119833324041 := rfl
  have hBridge19 : (q11EdgeS001G012082P01LogP2 * (q11EdgeS001G012082P01LogY ^ 2)) = q11EdgeS001G012082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P01LogY ^ 2) 2 q11EdgeS001G012082P01LogP2 q11EdgeS001G012082P01LogP3 q11EdgeS001G012082P01LogP2_exact hBridge19
theorem q11EdgeS001G012082P01LogP4_exact : (q11EdgeS001G012082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P01LogP4 := by
  have hBridge1 : q11EdgeS001G012082P01LogP4 = N3.frac (4868969428875535574771168454177273495995614192468100287606180309485738936462479841) (2402040128921444169251774309893310640156149316019140190419934578662923568827226092164019015127521) := rfl
  have hBridge2 : q11EdgeS001G012082P01LogP3 = N3.frac (18432225960600629388187897470942743541547975241596028570933769) (1929457398054916131214108580238083017652763283919826704506291119833324041) := rfl
  have hBridge3 : q11EdgeS001G012082P01LogY = N3.frac (16252853883) (1115764481659) := rfl
  have hInt4 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16252853883 : Int) * (16252853883 : Int) * (1244930378531776947392281 : Int) = (264155259342148177689 : Int) * 1115764481659 * 1115764481659 := rfl
  have hBridge8 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) = N3.frac (264155259342148177689) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P01LogY ^ 2) = (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) := pow_two q11EdgeS001G012082P01LogY
  have hBridge10 : (q11EdgeS001G012082P01LogY ^ 2) = N3.frac (264155259342148177689) (1244930378531776947392281) := hBridge9.trans hBridge8
  have hInt11 : (1929457398054916131214108580238083017652763283919826704506291119833324041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2402040128921444169251774309893310640156149316019140190419934578662923568827226092164019015127521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18432225960600629388187897470942743541547975241596028570933769 : Int) * (264155259342148177689 : Int) * (2402040128921444169251774309893310640156149316019140190419934578662923568827226092164019015127521 : Int) = (4868969428875535574771168454177273495995614192468100287606180309485738936462479841 : Int) * 1929457398054916131214108580238083017652763283919826704506291119833324041 * 1244930378531776947392281 := rfl
  have hBridge15 : (q11EdgeS001G012082P01LogP3 * (q11EdgeS001G012082P01LogY ^ 2)) = N3.frac (4868969428875535574771168454177273495995614192468100287606180309485738936462479841) (2402040128921444169251774309893310640156149316019140190419934578662923568827226092164019015127521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2402040128921444169251774309893310640156149316019140190419934578662923568827226092164019015127521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2402040128921444169251774309893310640156149316019140190419934578662923568827226092164019015127521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4868969428875535574771168454177273495995614192468100287606180309485738936462479841 : Int) * 2402040128921444169251774309893310640156149316019140190419934578662923568827226092164019015127521 = (4868969428875535574771168454177273495995614192468100287606180309485738936462479841 : Int) * 2402040128921444169251774309893310640156149316019140190419934578662923568827226092164019015127521 := rfl
  have hBridge19 : (q11EdgeS001G012082P01LogP3 * (q11EdgeS001G012082P01LogY ^ 2)) = q11EdgeS001G012082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P01LogY ^ 2) 3 q11EdgeS001G012082P01LogP3 q11EdgeS001G012082P01LogP4 q11EdgeS001G012082P01LogP3_exact hBridge19
theorem q11EdgeS001G012082P01LogP5_exact : (q11EdgeS001G012082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P01LogP5 := by
  have hBridge1 : q11EdgeS001G012082P01LogP5 = N3.frac (1286163882213608195830607462047673802022554156288944515399850872321056910552130524025864252720048467449) (2990372726946691789204114055755261211927368853020260130274372107613919964344410789586972012774728170507591476331626065401) := rfl
  have hBridge2 : q11EdgeS001G012082P01LogP4 = N3.frac (4868969428875535574771168454177273495995614192468100287606180309485738936462479841) (2402040128921444169251774309893310640156149316019140190419934578662923568827226092164019015127521) := rfl
  have hBridge3 : q11EdgeS001G012082P01LogY = N3.frac (16252853883) (1115764481659) := rfl
  have hInt4 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16252853883 : Int) * (16252853883 : Int) * (1244930378531776947392281 : Int) = (264155259342148177689 : Int) * 1115764481659 * 1115764481659 := rfl
  have hBridge8 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) = N3.frac (264155259342148177689) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P01LogY ^ 2) = (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) := pow_two q11EdgeS001G012082P01LogY
  have hBridge10 : (q11EdgeS001G012082P01LogY ^ 2) = N3.frac (264155259342148177689) (1244930378531776947392281) := hBridge9.trans hBridge8
  have hInt11 : (2402040128921444169251774309893310640156149316019140190419934578662923568827226092164019015127521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2990372726946691789204114055755261211927368853020260130274372107613919964344410789586972012774728170507591476331626065401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4868969428875535574771168454177273495995614192468100287606180309485738936462479841 : Int) * (264155259342148177689 : Int) * (2990372726946691789204114055755261211927368853020260130274372107613919964344410789586972012774728170507591476331626065401 : Int) = (1286163882213608195830607462047673802022554156288944515399850872321056910552130524025864252720048467449 : Int) * 2402040128921444169251774309893310640156149316019140190419934578662923568827226092164019015127521 * 1244930378531776947392281 := rfl
  have hBridge15 : (q11EdgeS001G012082P01LogP4 * (q11EdgeS001G012082P01LogY ^ 2)) = N3.frac (1286163882213608195830607462047673802022554156288944515399850872321056910552130524025864252720048467449) (2990372726946691789204114055755261211927368853020260130274372107613919964344410789586972012774728170507591476331626065401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2990372726946691789204114055755261211927368853020260130274372107613919964344410789586972012774728170507591476331626065401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2990372726946691789204114055755261211927368853020260130274372107613919964344410789586972012774728170507591476331626065401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1286163882213608195830607462047673802022554156288944515399850872321056910552130524025864252720048467449 : Int) * 2990372726946691789204114055755261211927368853020260130274372107613919964344410789586972012774728170507591476331626065401 = (1286163882213608195830607462047673802022554156288944515399850872321056910552130524025864252720048467449 : Int) * 2990372726946691789204114055755261211927368853020260130274372107613919964344410789586972012774728170507591476331626065401 := rfl
  have hBridge19 : (q11EdgeS001G012082P01LogP4 * (q11EdgeS001G012082P01LogY ^ 2)) = q11EdgeS001G012082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P01LogY ^ 2) 4 q11EdgeS001G012082P01LogP4 q11EdgeS001G012082P01LogP5 q11EdgeS001G012082P01LogP4_exact hBridge19
theorem q11EdgeS001G012082P01LogP6_exact : (q11EdgeS001G012082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P01LogP6 := by
  have hBridge1 : q11EdgeS001G012082P01LogP6 = N3.frac (339746953862639794802952517905413334390279336799555684353652360620634892507644503263729628008027943382996008904432584545361) (3722805850908847075284216825698816950223577067107924703518889153899222595166080624556103295472472347035021221909814868016063012109412715308569681) := rfl
  have hBridge2 : q11EdgeS001G012082P01LogP5 = N3.frac (1286163882213608195830607462047673802022554156288944515399850872321056910552130524025864252720048467449) (2990372726946691789204114055755261211927368853020260130274372107613919964344410789586972012774728170507591476331626065401) := rfl
  have hBridge3 : q11EdgeS001G012082P01LogY = N3.frac (16252853883) (1115764481659) := rfl
  have hInt4 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16252853883 : Int) * (16252853883 : Int) * (1244930378531776947392281 : Int) = (264155259342148177689 : Int) * 1115764481659 * 1115764481659 := rfl
  have hBridge8 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) = N3.frac (264155259342148177689) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P01LogY ^ 2) = (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) := pow_two q11EdgeS001G012082P01LogY
  have hBridge10 : (q11EdgeS001G012082P01LogY ^ 2) = N3.frac (264155259342148177689) (1244930378531776947392281) := hBridge9.trans hBridge8
  have hInt11 : (2990372726946691789204114055755261211927368853020260130274372107613919964344410789586972012774728170507591476331626065401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3722805850908847075284216825698816950223577067107924703518889153899222595166080624556103295472472347035021221909814868016063012109412715308569681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1286163882213608195830607462047673802022554156288944515399850872321056910552130524025864252720048467449 : Int) * (264155259342148177689 : Int) * (3722805850908847075284216825698816950223577067107924703518889153899222595166080624556103295472472347035021221909814868016063012109412715308569681 : Int) = (339746953862639794802952517905413334390279336799555684353652360620634892507644503263729628008027943382996008904432584545361 : Int) * 2990372726946691789204114055755261211927368853020260130274372107613919964344410789586972012774728170507591476331626065401 * 1244930378531776947392281 := rfl
  have hBridge15 : (q11EdgeS001G012082P01LogP5 * (q11EdgeS001G012082P01LogY ^ 2)) = N3.frac (339746953862639794802952517905413334390279336799555684353652360620634892507644503263729628008027943382996008904432584545361) (3722805850908847075284216825698816950223577067107924703518889153899222595166080624556103295472472347035021221909814868016063012109412715308569681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3722805850908847075284216825698816950223577067107924703518889153899222595166080624556103295472472347035021221909814868016063012109412715308569681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3722805850908847075284216825698816950223577067107924703518889153899222595166080624556103295472472347035021221909814868016063012109412715308569681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (339746953862639794802952517905413334390279336799555684353652360620634892507644503263729628008027943382996008904432584545361 : Int) * 3722805850908847075284216825698816950223577067107924703518889153899222595166080624556103295472472347035021221909814868016063012109412715308569681 = (339746953862639794802952517905413334390279336799555684353652360620634892507644503263729628008027943382996008904432584545361 : Int) * 3722805850908847075284216825698816950223577067107924703518889153899222595166080624556103295472472347035021221909814868016063012109412715308569681 := rfl
  have hBridge19 : (q11EdgeS001G012082P01LogP5 * (q11EdgeS001G012082P01LogY ^ 2)) = q11EdgeS001G012082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P01LogY ^ 2) 5 q11EdgeS001G012082P01LogP5 q11EdgeS001G012082P01LogP6 q11EdgeS001G012082P01LogP5_exact hBridge19
def q11EdgeS001G012082P01LogPositive : QI := ⟨((194535155845 : Rat) / 137438953472), ((778140623381 : Rat) / 549755813888)⟩
theorem q11EdgeS001G012082P01LogPositive_exact : logPos q11EdgeS001G012082P01LogArgument q11EdgeS001G012082P01LogK = q11EdgeS001G012082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082P01LogArgument q11EdgeS001G012082P01LogK q11EdgeS001G012082P01LogDown q11EdgeS001G012082P01LogUp q11EdgeS001G012082P01LogY q11EdgeS001G012082P01LogH0 q11EdgeS001G012082P01LogP6 q11EdgeS001G012082P01LogPositive
    q11EdgeS001G012082P01LogDown_exact q11EdgeS001G012082P01LogUp_exact q11EdgeS001G012082P01LogY_exact q11EdgeS001G012082P01LogH0_exact q11EdgeS001G012082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P01LogDown = N3.frac (566008667771) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G012082P01LogUp = N3.frac (1132017335543) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082P01LogY = N3.frac (16252853883) (1115764481659) := rfl
  have hBridge7 : q11EdgeS001G012082P01LogH0 = N3.frac (164482134174705126390620181963984740388731041297924440423691462296315273197628096149509755966031415439452543247701811267316) (164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055) := rfl
  have hBridge8 : q11EdgeS001G012082P01LogP6 = N3.frac (339746953862639794802952517905413334390279336799555684353652360620634892507644503263729628008027943382996008904432584545361) (3722805850908847075284216825698816950223577067107924703518889153899222595166080624556103295472472347035021221909814868016063012109412715308569681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (566008667771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566008667770 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1115764481659 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1115764481658 rfl
  have hInt15 : (0 : Int) * 1115764481659 ≤ (16252853883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16252853883 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G012082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (183510342160688724824838778636354688853855887115521854548451073445694302697041929651850110839311397692556549598252582800791821943914245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16252853883 : Int) * (164482134174705126390620181963984740388731041297924440423691462296315273197628096149509755966031415439452543247701811267316 : Int) * (183510342160688724824838778636354688853855887115521854548451073445694302697041929651850110839311397692556549598252582800791821943914245 : Int) = (2673304093105483213837796999211515953979734234001604601380795948176615784582275628893456985798896106525092418917635814082130001588028 : Int) * 1115764481659 * 164470499982068048406226273066539366656005286916114307165090465918765598038942593427283460702610049377917531198239433597055 := rfl
  have hBridge21 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogH0) = N3.frac (2673304093105483213837796999211515953979734234001604601380795948176615784582275628893456985798896106525092418917635814082130001588028) (183510342160688724824838778636354688853855887115521854548451073445694302697041929651850110839311397692556549598252582800791821943914245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (183510342160688724824838778636354688853855887115521854548451073445694302697041929651850110839311397692556549598252582800791821943914245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (183510342160688724824838778636354688853855887115521854548451073445694302697041929651850110839311397692556549598252582800791821943914245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2673304093105483213837796999211515953979734234001604601380795948176615784582275628893456985798896106525092418917635814082130001588028 : Int) * (183510342160688724824838778636354688853855887115521854548451073445694302697041929651850110839311397692556549598252582800791821943914245 : Int) = (5346608186210966427675593998423031907959468468003209202761591896353231569164551257786913971597792213050184837835271628164260003176056 : Int) * 1 * 183510342160688724824838778636354688853855887115521854548451073445694302697041929651850110839311397692556549598252582800791821943914245 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogH0)) = N3.frac (5346608186210966427675593998423031907959468468003209202761591896353231569164551257786913971597792213050184837835271628164260003176056) (183510342160688724824838778636354688853855887115521854548451073445694302697041929651850110839311397692556549598252582800791821943914245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3722805850908847075284216825698816950223577067107924703518889153899222595166080624556103295472472347035021221909814868016063012109412715308569681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4153774540556402191011792336629606844915732670442513065032954610115843177618542747076443580437704829792741619184269400256594044392141118491169984361647980779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16252853883 : Int) * (339746953862639794802952517905413334390279336799555684353652360620634892507644503263729628008027943382996008904432584545361 : Int) * (4153774540556402191011792336629606844915732670442513065032954610115843177618542747076443580437704829792741619184269400256594044392141118491169984361647980779 : Int) = (5521857598323827037593490050503624138565028956557323397121981114545202102618157572053514257632422514784830839495909707639796318486763 : Int) * 1115764481659 * 3722805850908847075284216825698816950223577067107924703518889153899222595166080624556103295472472347035021221909814868016063012109412715308569681 := rfl
  have hBridge31 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogP6) = N3.frac (5521857598323827037593490050503624138565028956557323397121981114545202102618157572053514257632422514784830839495909707639796318486763) (4153774540556402191011792336629606844915732670442513065032954610115843177618542747076443580437704829792741619184269400256594044392141118491169984361647980779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1115764481659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (16252853883 : Int) * (16252853883 : Int) * (1244930378531776947392281 : Int) = (264155259342148177689 : Int) * 1115764481659 * 1115764481659 := rfl
  have hBridge36 : (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) = N3.frac (264155259342148177689) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G012082P01LogY ^ 2) = (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogY) := pow_two q11EdgeS001G012082P01LogY
  have hBridge38 : (q11EdgeS001G012082P01LogY ^ 2) = N3.frac (264155259342148177689) (1244930378531776947392281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1244930378531776947392281 - (264155259342148177689 : Int) * 1) * (1244930378531776947392281 : Int) = (1244666223272434799214592 : Int) * 1 * 1244930378531776947392281 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G012082P01LogY ^ 2)) = N3.frac (1244666223272434799214592) (1244930378531776947392281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4153774540556402191011792336629606844915732670442513065032954610115843177618542747076443580437704829792741619184269400256594044392141118491169984361647980779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1244930378531776947392281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4152893172883212680486667799698408341216028962511479013574299942506481693042164897744948913166084072351465758479625972258743393930419208373967641170912739328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1244666223272434799214592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5521857598323827037593490050503624138565028956557323397121981114545202102618157572053514257632422514784830839495909707639796318486763 : Int) * 1244930378531776947392281 * (4152893172883212680486667799698408341216028962511479013574299942506481693042164897744948913166084072351465758479625972258743393930419208373967641170912739328 : Int) = (5521857598323827037593490050503624138565028956557323397121981114545202102618157572053514257632422514784830839495909707639796318486763 : Int) * 4153774540556402191011792336629606844915732670442513065032954610115843177618542747076443580437704829792741619184269400256594044392141118491169984361647980779 * (1244666223272434799214592 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogP6) / ((1 : Rat) - (q11EdgeS001G012082P01LogY ^ 2))) = N3.frac (5521857598323827037593490050503624138565028956557323397121981114545202102618157572053514257632422514784830839495909707639796318486763) (4152893172883212680486667799698408341216028962511479013574299942506481693042164897744948913166084072351465758479625972258743393930419208373967641170912739328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4152893172883212680486667799698408341216028962511479013574299942506481693042164897744948913166084072351465758479625972258743393930419208373967641170912739328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2076446586441606340243333899849204170608014481255739506787149971253240846521082448872474456583042036175732879239812986129371696965209604186983820585456369664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5521857598323827037593490050503624138565028956557323397121981114545202102618157572053514257632422514784830839495909707639796318486763 : Int) * (2076446586441606340243333899849204170608014481255739506787149971253240846521082448872474456583042036175732879239812986129371696965209604186983820585456369664 : Int) = (5521857598323827037593490050503624138565028956557323397121981114545202102618157572053514257632422514784830839495909707639796318486763 : Int) * 1 * 4152893172883212680486667799698408341216028962511479013574299942506481693042164897744948913166084072351465758479625972258743393930419208373967641170912739328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogP6) / ((1 : Rat) - (q11EdgeS001G012082P01LogY ^ 2)))) = N3.frac (5521857598323827037593490050503624138565028956557323397121981114545202102618157572053514257632422514784830839495909707639796318486763) (2076446586441606340243333899849204170608014481255739506787149971253240846521082448872474456583042036175732879239812986129371696965209604186983820585456369664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G012082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G012082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G012082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G012082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1132017335543 : Int) * 549755813888 - (566008667771 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G012082P01LogUp - q11EdgeS001G012082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1132017335542 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (566008667771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1132017335542 : Int) = (1 : Int) * 1099511627776 * (566008667771 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G012082P01LogUp - q11EdgeS001G012082P01LogDown) / q11EdgeS001G012082P01LogDown) = N3.frac (1) (1132017335542) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (183510342160688724824838778636354688853855887115521854548451073445694302697041929651850110839311397692556549598252582800791821943914245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2076446586441606340243333899849204170608014481255739506787149971253240846521082448872474456583042036175732879239812986129371696965209604186983820585456369664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5346608186210966427675593998423031907959468468003209202761591896353231569164551257786913971597792213050184837835271628164260003176056 : Int) * 2076446586441606340243333899849204170608014481255739506787149971253240846521082448872474456583042036175732879239812986129371696965209604186983820585456369664 - (5521857598323827037593490050503624138565028956557323397121981114545202102618157572053514257632422514784830839495909707639796318486763 : Int) * 183510342160688724824838778636354688853855887115521854548451073445694302697041929651850110839311397692556549598252582800791821943914245) * (114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520 : Int) = (3327371309224343196201827700588889827964003026688357453522500044955606053952379432682484684176899893908302329195580588460504338100422298834340341489633332611 : Int) * 183510342160688724824838778636354688853855887115521854548451073445694302697041929651850110839311397692556549598252582800791821943914245 * 2076446586441606340243333899849204170608014481255739506787149971253240846521082448872474456583042036175732879239812986129371696965209604186983820585456369664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogP6) / ((1 : Rat) - (q11EdgeS001G012082P01LogY ^ 2))))) = N3.frac (3327371309224343196201827700588889827964003026688357453522500044955606053952379432682484684176899893908302329195580588460504338100422298834340341489633332611) (114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G012082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10891395783833346244181000184221861780494765898615424430207562295811485916009858578489884864050608824698000751322719024383110364254620383289729130954752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3327371309224343196201827700588889827964003026688357453522500044955606053952379432682484684176899893908302329195580588460504338100422298834340341489633332611 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520) * (10891395783833346244181000184221861780494765898615424430207562295811485916009858578489884864050608824698000751322719024383110364254620383289729130954752000000000000000000000 : Int) = (15416003415728548500814390118043173423537457242051723676425716732602475580820002331588909652681600533083147258661658404844270487655135328468944082494637467309750188577921043 : Int) * 114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogP6) / ((1 : Rat) - (q11EdgeS001G012082P01LogY ^ 2))))) + ((q11EdgeS001G012082P01LogK : Rat) * L2.lo)) = N3.frac (15416003415728548500814390118043173423537457242051723676425716732602475580820002331588909652681600533083147258661658404844270487655135328468944082494637467309750188577921043) (10891395783833346244181000184221861780494765898615424430207562295811485916009858578489884864050608824698000751322719024383110364254620383289729130954752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (183510342160688724824838778636354688853855887115521854548451073445694302697041929651850110839311397692556549598252582800791821943914245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2076446586441606340243333899849204170608014481255739506787149971253240846521082448872474456583042036175732879239812986129371696965209604186983820585456369664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5346608186210966427675593998423031907959468468003209202761591896353231569164551257786913971597792213050184837835271628164260003176056 : Int) * 2076446586441606340243333899849204170608014481255739506787149971253240846521082448872474456583042036175732879239812986129371696965209604186983820585456369664 + (5521857598323827037593490050503624138565028956557323397121981114545202102618157572053514257632422514784830839495909707639796318486763 : Int) * 183510342160688724824838778636354688853855887115521854548451073445694302697041929651850110839311397692556549598252582800791821943914245) * (114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520 : Int) = (3327371309224343196202435104924705448938138310593912852177742198140827359526062850605084656408187891241228215763920154937130669492766848902180719084666876541 : Int) * 183510342160688724824838778636354688853855887115521854548451073445694302697041929651850110839311397692556549598252582800791821943914245 * 2076446586441606340243333899849204170608014481255739506787149971253240846521082448872474456583042036175732879239812986129371696965209604186983820585456369664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogP6) / ((1 : Rat) - (q11EdgeS001G012082P01LogY ^ 2))))) = N3.frac (3327371309224343196202435104924705448938138310593912852177742198140827359526062850605084656408187891241228215763920154937130669492766848902180719084666876541) (114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1132017335542 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3327371309224343196202435104924705448938138310593912852177742198140827359526062850605084656408187891241228215763920154937130669492766848902180719084666876541 : Int) * 1132017335542 + (1 : Int) * 114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520) * (114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520 : Int) = (3327371309325229073713849895319409561925751349350209397285996167965962234137947786553541575934002789410676863987866426060983057573014267545811673133118911101 : Int) * 114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520 * 1132017335542 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogP6) / ((1 : Rat) - (q11EdgeS001G012082P01LogY ^ 2))))) + ((q11EdgeS001G012082P01LogUp - q11EdgeS001G012082P01LogDown) / q11EdgeS001G012082P01LogDown)) = N3.frac (3327371309325229073713849895319409561925751349350209397285996167965962234137947786553541575934002789410676863987866426060983057573014267545811673133118911101) (114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G012082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10891395783833346244181000184221861780494765898615424430207562295811485916009858578489884864050608824698000751322719024383110364254620383289729130954752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3327371309325229073713849895319409561925751349350209397285996167965962234137947786553541575934002789410676863987866426060983057573014267545811673133118911101 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520) * (10891395783833346244181000184221861780494765898615424430207562295811485916009858578489884864050608824698000751322719024383110364254620383289729130954752000000000000000000000 : Int) = (15416003415738169727863305153218410738847793836790232320771036262703153788783197641295493952233986050668743984603928727794615463716858217147084934307921257416577754749986797 : Int) * 114204562254288348713383364491706229383440796469065672873293248418928246558659534687986095112067311989665308358189714237115443333086528230284110132200100331520 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogP6) / ((1 : Rat) - (q11EdgeS001G012082P01LogY ^ 2))))) + ((q11EdgeS001G012082P01LogUp - q11EdgeS001G012082P01LogDown) / q11EdgeS001G012082P01LogDown)) + ((q11EdgeS001G012082P01LogK : Rat) * L2.hi)) = N3.frac (15416003415738169727863305153218410738847793836790232320771036262703153788783197641295493952233986050668743984603928727794615463716858217147084934307921257416577754749986797) (10891395783833346244181000184221861780494765898615424430207562295811485916009858578489884864050608824698000751322719024383110364254620383289729130954752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10891395783833346244181000184221861780494765898615424430207562295811485916009858578489884864050608824698000751322719024383110364254620383289729130954752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1556281246760 : Int) * 10891395783833346244181000184221861780494765898615424430207562295811485916009858578489884864050608824698000751322719024383110364254620383289729130954752000000000000000000000 ≤ (15416003415728548500814390118043173423537457242051723676425716732602475580820002331588909652681600533083147258661658404844270487655135328468944082494637467309750188577921043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7304858127424178529749666561544561964745847443411266905360827298688455481918022415410800137177692576254265569877610100076810133804419782648916766137897439232928602933690368 rfl
  have hInt114 : (15416003415728548500814390118043173423537457242051723676425716732602475580820002331588909652681600533083147258661658404844270487655135328468944082494637467309750188577921043 : Int) * 1099511627776 < ((1556281246760 : Int)+1) * 10891395783833346244181000184221861780494765898615424430207562295811485916009858578489884864050608824698000751322719024383110364254620383289729130954752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3586537656409167714431333622677299815748918455204157524846734997123030434091836163079084726872916248443735181445108924306300230450200600640812364816854560767071397066309631 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogP6) / ((1 : Rat) - (q11EdgeS001G012082P01LogY ^ 2))))) + ((q11EdgeS001G012082P01LogK : Rat) * L2.lo))) = N3.frac (1556281246760) 1099511627776 := root129_rdn_cert (1556281246760 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10891395783833346244181000184221861780494765898615424430207562295811485916009858578489884864050608824698000751322719024383110364254620383289729130954752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1556281246762 : Int)-1) * 10891395783833346244181000184221861780494765898615424430207562295811485916009858578489884864050608824698000751322719024383110364254620383289729130954752000000000000000000000 < (15416003415738169727863305153218410738847793836790232320771036262703153788783197641295493952233986050668743984603928727794615463716858217147084934307921257416577754749986797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6992113357345883385814144341287056063649558159565176862993390602060490039603119982729103897554813304638075010705906526062386947089288325986048915375847652429299083978473471 rfl
  have hInt118 : (15416003415738169727863305153218410738847793836790232320771036262703153788783197641295493952233986050668743984603928727794615463716858217147084934307921257416577754749986797 : Int) * 1099511627776 ≤ (1556281246762 : Int) * 10891395783833346244181000184221861780494765898615424430207562295811485916009858578489884864050608824698000751322719024383110364254620383289729130954752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3899282426487462858366855842934805716845207739050247567214171693750995876406738595760780966495795520059925740616812498320723417165332057303680215578904347570700916021526528 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogP6) / ((1 : Rat) - (q11EdgeS001G012082P01LogY ^ 2))))) + ((q11EdgeS001G012082P01LogUp - q11EdgeS001G012082P01LogDown) / q11EdgeS001G012082P01LogDown)) + ((q11EdgeS001G012082P01LogK : Rat) * L2.hi))) = N3.frac (1556281246762) 1099511627776 := root129_rup_cert (1556281246762 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G012082P01LogPositive.lo = N3.frac (194535155845) (137438953472) := rfl
  have hBridge121 : q11EdgeS001G012082P01LogPositive.hi = N3.frac (778140623381) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1556281246760 : Int) * 137438953472 = (194535155845 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogP6) / ((1 : Rat) - (q11EdgeS001G012082P01LogY ^ 2))))) + ((q11EdgeS001G012082P01LogK : Rat) * L2.lo))) = q11EdgeS001G012082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1556281246762 : Int) * 549755813888 = (778140623381 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082P01LogY * q11EdgeS001G012082P01LogP6) / ((1 : Rat) - (q11EdgeS001G012082P01LogY ^ 2))))) + ((q11EdgeS001G012082P01LogUp - q11EdgeS001G012082P01LogDown) / q11EdgeS001G012082P01LogDown)) + ((q11EdgeS001G012082P01LogK : Rat) * L2.hi))) = q11EdgeS001G012082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G012082P01LogValue : QI := ⟨((194535155845 : Rat) / 137438953472), ((778140623381 : Rat) / 549755813888)⟩
theorem q11EdgeS001G012082P01LogValue_exact : logI q11EdgeS001G012082P01LogArgument = q11EdgeS001G012082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082P01LogArgument q11EdgeS001G012082P01LogK q11EdgeS001G012082P01LogPositive q11EdgeS001G012082P01LogValue q11EdgeS001G012082P01LogK_exact q11EdgeS001G012082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P01LogArgument = N3.frac (25822720675497962474554149026905410445898929) (6270306282437384041767554357508061506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6270306282437384041767554357508061506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6270306282437384041767554357508061506249999 rfl
  have hInt7 : (0 : Int) * 6270306282437384041767554357508061506250000 < (25822720675497962474554149026905410445898929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25822720675497962474554149026905410445898928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P01LogPositive.lo = N3.frac (194535155845) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G012082P01LogPositive.hi = N3.frac (778140623381) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G012082P01LogValue.lo = N3.frac (194535155845) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G012082P01LogValue.hi = N3.frac (778140623381) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (194535155845 : Int) * 137438953472 = (194535155845 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G012082P01LogPositive.lo = q11EdgeS001G012082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (778140623381 : Int) * 549755813888 = (778140623381 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G012082P01LogPositive.hi = q11EdgeS001G012082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082P01AtanMagnitude : Rat := ((725195536827601831489 : Rat) / 32950460775000000000)
def q11EdgeS001G012082P01AtanReduced : Rat := ((32950460775000000000 : Rat) / 725195536827601831489)
def q11EdgeS001G012082P01AtanRatio : Rat := ((32950460775000000000 : Rat) / 725195536827601831489)
def q11EdgeS001G012082P01AtanDown : Rat := ((24979066281 : Rat) / 549755813888)
def q11EdgeS001G012082P01AtanUp : Rat := ((49958132563 : Rat) / 1099511627776)
def q11EdgeS001G012082P01AtanIndex : Nat := 0
theorem q11EdgeS001G012082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082P01AtanArgument = q11EdgeS001G012082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082P01AtanArgument = N3.frac (725195536827601831489) (32950460775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32950460775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32950460774999999999 rfl
  have hInt5 : (0 : Int) * 32950460775000000000 ≤ (725195536827601831489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 725195536827601831489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082P01AtanMagnitude = N3.frac (725195536827601831489) (32950460775000000000) := rfl
  have hInt8 : (32950460775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32950460775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (725195536827601831489 : Int) * 32950460775000000000 = (725195536827601831489 : Int) * 32950460775000000000 := rfl
  have hBridge11 : q11EdgeS001G012082P01AtanArgument = q11EdgeS001G012082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082P01AtanMagnitude = q11EdgeS001G012082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G012082P01AtanMagnitude = N3.frac (725195536827601831489) (32950460775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32950460775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32950460774999999999 rfl
  have hInt5 : (1 : Int) * 32950460775000000000 < (725195536827601831489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 692245076052601831488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32950460775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (725195536827601831489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (725195536827601831489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32950460775000000000 * (725195536827601831489 : Int) = (32950460775000000000 : Int) * 1 * (725195536827601831489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082P01AtanMagnitude) = N3.frac (32950460775000000000) (725195536827601831489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082P01AtanReduced = N3.frac (32950460775000000000) (725195536827601831489) := rfl
  have hInt14 : (725195536827601831489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (725195536827601831489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32950460775000000000 : Int) * 725195536827601831489 = (32950460775000000000 : Int) * 725195536827601831489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082P01AtanMagnitude) = q11EdgeS001G012082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082P01AtanIndex_exact : atIdx q11EdgeS001G012082P01AtanReduced = q11EdgeS001G012082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G012082P01AtanReduced = N3.frac (32950460775000000000) (725195536827601831489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (725195536827601831489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725195536827601831488 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (32950460775000000000 : Int) * 8 < (1 : Int) * 725195536827601831489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461591850627601831488 rfl
  have hBridge13 : q11EdgeS001G012082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G012082P01AtanIndex]
theorem q11EdgeS001G012082P01AtanRatio_exact : (q11EdgeS001G012082P01AtanReduced - (q11EdgeS001G012082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082P01AtanReduced * ((q11EdgeS001G012082P01AtanIndex : Rat) / 4)) = q11EdgeS001G012082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G012082P01AtanReduced = N3.frac (32950460775000000000) (725195536827601831489) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G012082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G012082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G012082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (725195536827601831489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (725195536827601831489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32950460775000000000 : Int) * 1 - (0 : Int) * 725195536827601831489) * (725195536827601831489 : Int) = (32950460775000000000 : Int) * 725195536827601831489 * 1 := rfl
  have hBridge16 : (q11EdgeS001G012082P01AtanReduced - ((q11EdgeS001G012082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (32950460775000000000) (725195536827601831489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (725195536827601831489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32950460775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 725195536827601831489 * 1 := rfl
  have hBridge22 : (q11EdgeS001G012082P01AtanReduced * ((q11EdgeS001G012082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082P01AtanReduced * ((q11EdgeS001G012082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (725195536827601831489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (725195536827601831489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32950460775000000000 : Int) * 1 * (725195536827601831489 : Int) = (32950460775000000000 : Int) * 725195536827601831489 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P01AtanReduced - ((q11EdgeS001G012082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P01AtanReduced * ((q11EdgeS001G012082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32950460775000000000) (725195536827601831489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082P01AtanRatio = N3.frac (32950460775000000000) (725195536827601831489) := rfl
  have hInt35 : (725195536827601831489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (725195536827601831489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32950460775000000000 : Int) * 725195536827601831489 = (32950460775000000000 : Int) * 725195536827601831489 := rfl
  have hBridge38 : ((q11EdgeS001G012082P01AtanReduced - ((q11EdgeS001G012082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P01AtanReduced * ((q11EdgeS001G012082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082P01AtanDown_exact : rdn q11EdgeS001G012082P01AtanRatio = q11EdgeS001G012082P01AtanDown := by
  have hBridge1 : q11EdgeS001G012082P01AtanRatio = N3.frac (32950460775000000000) (725195536827601831489) := rfl
  have hInt2 : 0 < (725195536827601831489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49958132562 : Int) * 725195536827601831489 ≤ (32950460775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485403248318552155182 rfl
  have hInt4 : (32950460775000000000 : Int) * 1099511627776 < ((49958132562 : Int)+1) * 725195536827601831489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239792288509049676306 rfl
  have hBridge5 : (rdn q11EdgeS001G012082P01AtanRatio) = N3.frac (49958132562) 1099511627776 := root129_rdn_cert (49958132562 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P01AtanDown = N3.frac (24979066281) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49958132562 : Int) * 549755813888 = (24979066281 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082P01AtanRatio) = q11EdgeS001G012082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082P01AtanUp_exact : rup q11EdgeS001G012082P01AtanRatio = q11EdgeS001G012082P01AtanUp := by
  have hBridge1 : q11EdgeS001G012082P01AtanRatio = N3.frac (32950460775000000000) (725195536827601831489) := rfl
  have hInt2 : 0 < (725195536827601831489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49958132563 : Int)-1) * 725195536827601831489 < (32950460775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485403248318552155181 rfl
  have hInt4 : (32950460775000000000 : Int) * 1099511627776 ≤ (49958132563 : Int) * 725195536827601831489 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239792288509049676307 rfl
  have hBridge5 : (rup q11EdgeS001G012082P01AtanRatio) = N3.frac (49958132563) 1099511627776 := root129_rup_cert (49958132563 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P01AtanUp = N3.frac (49958132563) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49958132563 : Int) * 1099511627776 = (49958132563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082P01AtanRatio) = q11EdgeS001G012082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082P01AtanH0 : Rat := ((970198145125575300922965913296903962067680921544557849908045291894333822095522154081914071285607003396829910054143862893 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G012082P01AtanH1 : Rat := ((3208351025166764510481066428002241656972054026913371268270101241178122930545240787410324163610281 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G012082P01AtanH2 : Rat := ((2122608211056210352407809350087776530242091641278277472396556426955422413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G012082P01AtanH3 : Rat := ((1003171707484514681491827143095362557525588802791 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G012082P01AtanH4 : Rat := ((3318930420169794909903335 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G012082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P01AtanP1 : Rat := ((623953752270591170961 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G012082P01AtanP2 : Rat := ((389318284972550256831598373146045129663521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G012082P01AtanP3 : Rat := ((242916604736174040365890100820054396189731394582595223316213681 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G012082P01AtanP4 : Rat := ((151568727013967851132728313284027900610614272938697998269597382001100661518678117441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G012082P01AtanP5 : Rat := ((94571875947242156445420994911014534780879427629673325035186739951481133245959082848779413003207266830801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G012082P01AtanP6 : Rat := ((59008476856550612219234099165489645602649261691995963565689060104552487536799588753298098413253595226871517095682818051569761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G012082P01AtanH6_exact : hsum (-q11EdgeS001G012082P01AtanDown ^ 2) 6 0 = q11EdgeS001G012082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G012082P01AtanDown = N3.frac (24979066281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24979066281 : Int) * (24979066281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (623953752270591170961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P01AtanDown ^ 2) = (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) := pow_two q11EdgeS001G012082P01AtanDown
  have hBridge8 : (q11EdgeS001G012082P01AtanDown ^ 2) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P01AtanDown ^ 2)) = N3.frac (-623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082P01AtanH5_exact : hsum (-q11EdgeS001G012082P01AtanDown ^ 2) 5 1 = q11EdgeS001G012082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G012082P01AtanDown = N3.frac (24979066281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24979066281 : Int) * (24979066281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (623953752270591170961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P01AtanDown ^ 2) = (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) := pow_two q11EdgeS001G012082P01AtanDown
  have hBridge8 : (q11EdgeS001G012082P01AtanDown ^ 2) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P01AtanDown ^ 2)) = N3.frac (-623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-623953752270591170961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH6)) = q11EdgeS001G012082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P01AtanDown ^ 2) 5 0 q11EdgeS001G012082P01AtanH6 q11EdgeS001G012082P01AtanH5 q11EdgeS001G012082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a36c8a53c6632611 : q11EdgeS001G012082P01AtanH4 = N3.frac (3318930420169794909903335) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P01AtanH4_exact : hsum (-q11EdgeS001G012082P01AtanDown ^ 2) 4 2 = q11EdgeS001G012082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G012082P01AtanDown = N3.frac (24979066281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24979066281 : Int) * (24979066281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (623953752270591170961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P01AtanDown ^ 2) = (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) := pow_two q11EdgeS001G012082P01AtanDown
  have hBridge8 : (q11EdgeS001G012082P01AtanDown ^ 2) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P01AtanDown ^ 2)) = N3.frac (-623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P01AtanH4 = N3.frac (3318930420169794909903335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a36c8a53c6632611
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-623953752270591170961 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-623953752270591170961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH5) = N3.frac (-623953752270591170961) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-623953752270591170961 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318930420169794909903335 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH5)) = N3.frac (3318930420169794909903335) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318930420169794909903335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318930420169794909903335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH5)) = q11EdgeS001G012082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P01AtanDown ^ 2) 4 1 q11EdgeS001G012082P01AtanH5 q11EdgeS001G012082P01AtanH4 q11EdgeS001G012082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b921869a6ba6b59 : q11EdgeS001G012082P01AtanH3 = N3.frac (1003171707484514681491827143095362557525588802791) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P01AtanH3_exact : hsum (-q11EdgeS001G012082P01AtanDown ^ 2) 3 3 = q11EdgeS001G012082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G012082P01AtanDown = N3.frac (24979066281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24979066281 : Int) * (24979066281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (623953752270591170961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P01AtanDown ^ 2) = (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) := pow_two q11EdgeS001G012082P01AtanDown
  have hBridge8 : (q11EdgeS001G012082P01AtanDown ^ 2) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P01AtanDown ^ 2)) = N3.frac (-623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P01AtanH3 = N3.frac (1003171707484514681491827143095362557525588802791) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1b921869a6ba6b59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P01AtanH4 = N3.frac (3318930420169794909903335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a36c8a53c6632611
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-623953752270591170961 : Int) * (3318930420169794909903335 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-230095454354439253315168485297431212552117215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH4) = N3.frac (-230095454354439253315168485297431212552117215) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-230095454354439253315168485297431212552117215 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003171707484514681491827143095362557525588802791 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH4)) = N3.frac (1003171707484514681491827143095362557525588802791) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003171707484514681491827143095362557525588802791 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003171707484514681491827143095362557525588802791 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH4)) = q11EdgeS001G012082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P01AtanDown ^ 2) 3 2 q11EdgeS001G012082P01AtanH4 q11EdgeS001G012082P01AtanH3 q11EdgeS001G012082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_93e6aa66c51a3ffd : q11EdgeS001G012082P01AtanH2 = N3.frac (2122608211056210352407809350087776530242091641278277472396556426955422413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P01AtanH2_exact : hsum (-q11EdgeS001G012082P01AtanDown ^ 2) 2 4 = q11EdgeS001G012082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G012082P01AtanDown = N3.frac (24979066281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24979066281 : Int) * (24979066281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (623953752270591170961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P01AtanDown ^ 2) = (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) := pow_two q11EdgeS001G012082P01AtanDown
  have hBridge8 : (q11EdgeS001G012082P01AtanDown ^ 2) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P01AtanDown ^ 2)) = N3.frac (-623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P01AtanH2 = N3.frac (2122608211056210352407809350087776530242091641278277472396556426955422413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_93e6aa66c51a3ffd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P01AtanH3 = N3.frac (1003171707484514681491827143095362557525588802791) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1b921869a6ba6b59
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-623953752270591170961 : Int) * (1003171707484514681491827143095362557525588802791 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-625932751056658824419091098709461822569984430040317318700206794952151 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH3) = N3.frac (-625932751056658824419091098709461822569984430040317318700206794952151) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-625932751056658824419091098709461822569984430040317318700206794952151 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122608211056210352407809350087776530242091641278277472396556426955422413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH3)) = N3.frac (2122608211056210352407809350087776530242091641278277472396556426955422413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122608211056210352407809350087776530242091641278277472396556426955422413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122608211056210352407809350087776530242091641278277472396556426955422413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH3)) = q11EdgeS001G012082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P01AtanDown ^ 2) 2 3 q11EdgeS001G012082P01AtanH3 q11EdgeS001G012082P01AtanH2 q11EdgeS001G012082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_361b95f0099a7c94 : q11EdgeS001G012082P01AtanH1 = N3.frac (3208351025166764510481066428002241656972054026913371268270101241178122930545240787410324163610281) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P01AtanH1_exact : hsum (-q11EdgeS001G012082P01AtanDown ^ 2) 1 5 = q11EdgeS001G012082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G012082P01AtanDown = N3.frac (24979066281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24979066281 : Int) * (24979066281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (623953752270591170961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P01AtanDown ^ 2) = (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) := pow_two q11EdgeS001G012082P01AtanDown
  have hBridge8 : (q11EdgeS001G012082P01AtanDown ^ 2) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P01AtanDown ^ 2)) = N3.frac (-623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P01AtanH1 = N3.frac (3208351025166764510481066428002241656972054026913371268270101241178122930545240787410324163610281) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_361b95f0099a7c94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P01AtanH2 = N3.frac (2122608211056210352407809350087776530242091641278277472396556426955422413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_93e6aa66c51a3ffd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-623953752270591170961 : Int) * (2122608211056210352407809350087776530242091641278277472396556426955422413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1324409357888889373607228263937109293223190387354520511022267278587401309850221590882054148893 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH2) = N3.frac (-1324409357888889373607228263937109293223190387354520511022267278587401309850221590882054148893) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1324409357888889373607228263937109293223190387354520511022267278587401309850221590882054148893 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3208351025166764510481066428002241656972054026913371268270101241178122930545240787410324163610281 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH2)) = N3.frac (3208351025166764510481066428002241656972054026913371268270101241178122930545240787410324163610281) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3208351025166764510481066428002241656972054026913371268270101241178122930545240787410324163610281 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3208351025166764510481066428002241656972054026913371268270101241178122930545240787410324163610281 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH2)) = q11EdgeS001G012082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P01AtanDown ^ 2) 1 4 q11EdgeS001G012082P01AtanH2 q11EdgeS001G012082P01AtanH1 q11EdgeS001G012082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_56d3586b7c51e4c5 : q11EdgeS001G012082P01AtanH0 = N3.frac (970198145125575300922965913296903962067680921544557849908045291894333822095522154081914071285607003396829910054143862893) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P01AtanH0_exact : hsum (-q11EdgeS001G012082P01AtanDown ^ 2) 0 6 = q11EdgeS001G012082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G012082P01AtanDown = N3.frac (24979066281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24979066281 : Int) * (24979066281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (623953752270591170961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P01AtanDown ^ 2) = (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) := pow_two q11EdgeS001G012082P01AtanDown
  have hBridge8 : (q11EdgeS001G012082P01AtanDown ^ 2) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P01AtanDown ^ 2)) = N3.frac (-623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P01AtanH0 = N3.frac (970198145125575300922965913296903962067680921544557849908045291894333822095522154081914071285607003396829910054143862893) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_56d3586b7c51e4c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P01AtanH1 = N3.frac (3208351025166764510481066428002241656972054026913371268270101241178122930545240787410324163610281) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_361b95f0099a7c94
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-623953752270591170961 : Int) * (3208351025166764510481066428002241656972054026913371268270101241178122930545240787410324163610281 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-667287553584666867589634770634682089483854079710755990200657586280762354169115383333449234757317992645403627016083347 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH1) = N3.frac (-667287553584666867589634770634682089483854079710755990200657586280762354169115383333449234757317992645403627016083347) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-667287553584666867589634770634682089483854079710755990200657586280762354169115383333449234757317992645403627016083347 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970198145125575300922965913296903962067680921544557849908045291894333822095522154081914071285607003396829910054143862893 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH1)) = N3.frac (970198145125575300922965913296903962067680921544557849908045291894333822095522154081914071285607003396829910054143862893) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970198145125575300922965913296903962067680921544557849908045291894333822095522154081914071285607003396829910054143862893 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970198145125575300922965913296903962067680921544557849908045291894333822095522154081914071285607003396829910054143862893 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P01AtanDown ^ 2)) * q11EdgeS001G012082P01AtanH1)) = q11EdgeS001G012082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P01AtanDown ^ 2) 0 5 q11EdgeS001G012082P01AtanH1 q11EdgeS001G012082P01AtanH0 q11EdgeS001G012082P01AtanH1_exact hBridge33
theorem q11EdgeS001G012082P01AtanP0_exact : (q11EdgeS001G012082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G012082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ab4de4a481c64e2a : q11EdgeS001G012082P01AtanP1 = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P01AtanP1_exact : (q11EdgeS001G012082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G012082P01AtanP1 = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ab4de4a481c64e2a
  have hBridge2 : q11EdgeS001G012082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P01AtanDown = N3.frac (24979066281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24979066281 : Int) * (24979066281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (623953752270591170961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P01AtanDown ^ 2) = (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) := pow_two q11EdgeS001G012082P01AtanDown
  have hBridge10 : (q11EdgeS001G012082P01AtanDown ^ 2) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (623953752270591170961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (623953752270591170961 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P01AtanP0 * (q11EdgeS001G012082P01AtanDown ^ 2)) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (623953752270591170961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (623953752270591170961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P01AtanP0 * (q11EdgeS001G012082P01AtanDown ^ 2)) = q11EdgeS001G012082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P01AtanDown ^ 2) 0 q11EdgeS001G012082P01AtanP0 q11EdgeS001G012082P01AtanP1 q11EdgeS001G012082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ae6b70ce31b1f4a3 : q11EdgeS001G012082P01AtanP2 = N3.frac (389318284972550256831598373146045129663521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P01AtanP2_exact : (q11EdgeS001G012082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G012082P01AtanP2 = N3.frac (389318284972550256831598373146045129663521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ae6b70ce31b1f4a3
  have hBridge2 : q11EdgeS001G012082P01AtanP1 = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ab4de4a481c64e2a
  have hBridge3 : q11EdgeS001G012082P01AtanDown = N3.frac (24979066281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24979066281 : Int) * (24979066281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (623953752270591170961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P01AtanDown ^ 2) = (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) := pow_two q11EdgeS001G012082P01AtanDown
  have hBridge10 : (q11EdgeS001G012082P01AtanDown ^ 2) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (623953752270591170961 : Int) * (623953752270591170961 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (389318284972550256831598373146045129663521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P01AtanP1 * (q11EdgeS001G012082P01AtanDown ^ 2)) = N3.frac (389318284972550256831598373146045129663521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (389318284972550256831598373146045129663521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (389318284972550256831598373146045129663521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P01AtanP1 * (q11EdgeS001G012082P01AtanDown ^ 2)) = q11EdgeS001G012082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P01AtanDown ^ 2) 1 q11EdgeS001G012082P01AtanP1 q11EdgeS001G012082P01AtanP2 q11EdgeS001G012082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5a8ef8c1794b26da : q11EdgeS001G012082P01AtanP3 = N3.frac (242916604736174040365890100820054396189731394582595223316213681) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P01AtanP3_exact : (q11EdgeS001G012082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G012082P01AtanP3 = N3.frac (242916604736174040365890100820054396189731394582595223316213681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a8ef8c1794b26da
  have hBridge2 : q11EdgeS001G012082P01AtanP2 = N3.frac (389318284972550256831598373146045129663521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ae6b70ce31b1f4a3
  have hBridge3 : q11EdgeS001G012082P01AtanDown = N3.frac (24979066281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24979066281 : Int) * (24979066281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (623953752270591170961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P01AtanDown ^ 2) = (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) := pow_two q11EdgeS001G012082P01AtanDown
  have hBridge10 : (q11EdgeS001G012082P01AtanDown ^ 2) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (389318284972550256831598373146045129663521 : Int) * (623953752270591170961 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (242916604736174040365890100820054396189731394582595223316213681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P01AtanP2 * (q11EdgeS001G012082P01AtanDown ^ 2)) = N3.frac (242916604736174040365890100820054396189731394582595223316213681) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (242916604736174040365890100820054396189731394582595223316213681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (242916604736174040365890100820054396189731394582595223316213681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P01AtanP2 * (q11EdgeS001G012082P01AtanDown ^ 2)) = q11EdgeS001G012082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P01AtanDown ^ 2) 2 q11EdgeS001G012082P01AtanP2 q11EdgeS001G012082P01AtanP3 q11EdgeS001G012082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e66c22b24cb341db : q11EdgeS001G012082P01AtanP4 = N3.frac (151568727013967851132728313284027900610614272938697998269597382001100661518678117441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P01AtanP4_exact : (q11EdgeS001G012082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G012082P01AtanP4 = N3.frac (151568727013967851132728313284027900610614272938697998269597382001100661518678117441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e66c22b24cb341db
  have hBridge2 : q11EdgeS001G012082P01AtanP3 = N3.frac (242916604736174040365890100820054396189731394582595223316213681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a8ef8c1794b26da
  have hBridge3 : q11EdgeS001G012082P01AtanDown = N3.frac (24979066281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24979066281 : Int) * (24979066281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (623953752270591170961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P01AtanDown ^ 2) = (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) := pow_two q11EdgeS001G012082P01AtanDown
  have hBridge10 : (q11EdgeS001G012082P01AtanDown ^ 2) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (242916604736174040365890100820054396189731394582595223316213681 : Int) * (623953752270591170961 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (151568727013967851132728313284027900610614272938697998269597382001100661518678117441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P01AtanP3 * (q11EdgeS001G012082P01AtanDown ^ 2)) = N3.frac (151568727013967851132728313284027900610614272938697998269597382001100661518678117441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151568727013967851132728313284027900610614272938697998269597382001100661518678117441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (151568727013967851132728313284027900610614272938697998269597382001100661518678117441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P01AtanP3 * (q11EdgeS001G012082P01AtanDown ^ 2)) = q11EdgeS001G012082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P01AtanDown ^ 2) 3 q11EdgeS001G012082P01AtanP3 q11EdgeS001G012082P01AtanP4 q11EdgeS001G012082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cf3dfd2b7f3d7a2f : q11EdgeS001G012082P01AtanP5 = N3.frac (94571875947242156445420994911014534780879427629673325035186739951481133245959082848779413003207266830801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P01AtanP5_exact : (q11EdgeS001G012082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G012082P01AtanP5 = N3.frac (94571875947242156445420994911014534780879427629673325035186739951481133245959082848779413003207266830801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cf3dfd2b7f3d7a2f
  have hBridge2 : q11EdgeS001G012082P01AtanP4 = N3.frac (151568727013967851132728313284027900610614272938697998269597382001100661518678117441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e66c22b24cb341db
  have hBridge3 : q11EdgeS001G012082P01AtanDown = N3.frac (24979066281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24979066281 : Int) * (24979066281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (623953752270591170961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P01AtanDown ^ 2) = (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) := pow_two q11EdgeS001G012082P01AtanDown
  have hBridge10 : (q11EdgeS001G012082P01AtanDown ^ 2) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151568727013967851132728313284027900610614272938697998269597382001100661518678117441 : Int) * (623953752270591170961 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (94571875947242156445420994911014534780879427629673325035186739951481133245959082848779413003207266830801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P01AtanP4 * (q11EdgeS001G012082P01AtanDown ^ 2)) = N3.frac (94571875947242156445420994911014534780879427629673325035186739951481133245959082848779413003207266830801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94571875947242156445420994911014534780879427629673325035186739951481133245959082848779413003207266830801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (94571875947242156445420994911014534780879427629673325035186739951481133245959082848779413003207266830801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P01AtanP4 * (q11EdgeS001G012082P01AtanDown ^ 2)) = q11EdgeS001G012082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P01AtanDown ^ 2) 4 q11EdgeS001G012082P01AtanP4 q11EdgeS001G012082P01AtanP5 q11EdgeS001G012082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b2f4244c4e507746 : q11EdgeS001G012082P01AtanP6 = N3.frac (59008476856550612219234099165489645602649261691995963565689060104552487536799588753298098413253595226871517095682818051569761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P01AtanP6_exact : (q11EdgeS001G012082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G012082P01AtanP6 = N3.frac (59008476856550612219234099165489645602649261691995963565689060104552487536799588753298098413253595226871517095682818051569761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b2f4244c4e507746
  have hBridge2 : q11EdgeS001G012082P01AtanP5 = N3.frac (94571875947242156445420994911014534780879427629673325035186739951481133245959082848779413003207266830801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cf3dfd2b7f3d7a2f
  have hBridge3 : q11EdgeS001G012082P01AtanDown = N3.frac (24979066281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24979066281 : Int) * (24979066281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (623953752270591170961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P01AtanDown ^ 2) = (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanDown) := pow_two q11EdgeS001G012082P01AtanDown
  have hBridge10 : (q11EdgeS001G012082P01AtanDown ^ 2) = N3.frac (623953752270591170961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94571875947242156445420994911014534780879427629673325035186739951481133245959082848779413003207266830801 : Int) * (623953752270591170961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (59008476856550612219234099165489645602649261691995963565689060104552487536799588753298098413253595226871517095682818051569761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P01AtanP5 * (q11EdgeS001G012082P01AtanDown ^ 2)) = N3.frac (59008476856550612219234099165489645602649261691995963565689060104552487536799588753298098413253595226871517095682818051569761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59008476856550612219234099165489645602649261691995963565689060104552487536799588753298098413253595226871517095682818051569761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (59008476856550612219234099165489645602649261691995963565689060104552487536799588753298098413253595226871517095682818051569761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P01AtanP5 * (q11EdgeS001G012082P01AtanDown ^ 2)) = q11EdgeS001G012082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P01AtanDown ^ 2) 5 q11EdgeS001G012082P01AtanP5 q11EdgeS001G012082P01AtanP6 q11EdgeS001G012082P01AtanP5_exact hBridge19
def q11EdgeS001G012082P01AtanSeries : QI := ⟨((7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107 : Rat) / (385 * 2 ^ 507)), ((7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS001G012082P01AtanShifted : QI := ⟨((7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107 : Rat) / (385 * 2 ^ 507)), ((7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS001G012082P01AtanPositive : QI := ⟨((4693315657553550311472962309095472738926936492528339349401189623378313353274677441069662572695801509573620080424141477598813747191282813202837377716142151187776206457863 : Rat) / (7343292236328125 * 2 ^ 507)), ((4693315657556348642242090729990372183264956627496425075808954741479797303598769681033038798613295139991265149801253584233068071701761757789114198623191260281410623976441 : Rat) / (7343292236328125 * 2 ^ 507))⟩
def q11EdgeS001G012082P01AtanValue : QI := ⟨((419296257611 : Rat) / 274877906944), ((838592515223 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9915feb814a16d41 : q11EdgeS001G012082P01AtanSeries.lo = N3.frac (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e326117ca2e7f385 : q11EdgeS001G012082P01AtanSeries.hi = N3.frac (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P01AtanSeries_exact : atser q11EdgeS001G012082P01AtanRatio = q11EdgeS001G012082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082P01AtanRatio q11EdgeS001G012082P01AtanDown q11EdgeS001G012082P01AtanUp q11EdgeS001G012082P01AtanH0 q11EdgeS001G012082P01AtanP6 q11EdgeS001G012082P01AtanSeries
    q11EdgeS001G012082P01AtanDown_exact q11EdgeS001G012082P01AtanUp_exact q11EdgeS001G012082P01AtanH0_exact q11EdgeS001G012082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P01AtanDown = N3.frac (24979066281) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G012082P01AtanUp = N3.frac (49958132563) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082P01AtanH0 = N3.frac (970198145125575300922965913296903962067680921544557849908045291894333822095522154081914071285607003396829910054143862893) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_56d3586b7c51e4c5
  have hBridge7 : q11EdgeS001G012082P01AtanP6 = N3.frac (59008476856550612219234099165489645602649261691995963565689060104552487536799588753298098413253595226871517095682818051569761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b2f4244c4e507746
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (24979066281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24979066281 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G012082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (24979066281 : Int) * (970198145125575300922965913296903962067680921544557849908045291894333822095522154081914071285607003396829910054143862893 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (24234643772795002510011286023347063300580111547220671427691913101378556590464110200116026289989736219167206468525727849913623410933 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanH0) = N3.frac (24234643772795002510011286023347063300580111547220671427691913101378556590464110200116026289989736219167206468525727849913623410933) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24979066281 : Int) * (59008476856550612219234099165489645602649261691995963565689060104552487536799588753298098413253595226871517095682818051569761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1473976654540632271655377066110092645327776097000081381091808129788209376025143354082175357615922484033568857804085731063024336114328841 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanP6) = N3.frac (1473976654540632271655377066110092645327776097000081381091808129788209376025143354082175357615922484033568857804085731063024336114328841) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1473976654540632271655377066110092645327776097000081381091808129788209376025143354082175357615922484033568857804085731063024336114328841 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (113382819580048636281182851239237895794444315153852413930139086906785336617318719544782719816609421848736065984929671620232641239563757 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanP6) / (13 : Rat)) = N3.frac (113382819580048636281182851239237895794444315153852413930139086906785336617318719544782719816609421848736065984929671620232641239563757) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((24234643772795002510011286023347063300580111547220671427691913101378556590464110200116026289989736219167206468525727849913623410933 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (113382819580048636281182851239237895794444315153852413930139086906785336617318719544782719816609421848736065984929671620232641239563757 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanH0) - ((q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanP6) / (13 : Rat))) = N3.frac (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((24234643772795002510011286023347063300580111547220671427691913101378556590464110200116026289989736219167206468525727849913623410933 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (113382819580048636281182851239237895794444315153852413930139086906785336617318719544782719816609421848736065984929671620232641239563757 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (7324471646523691901125787918311612161659381396586467589335788697497851287420177693754813819023018221692969529426871988631381044842568898208670698527301997 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanH0) + ((q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanP6) / (13 : Rat))) = N3.frac (7324471646523691901125787918311612161659381396586467589335788697497851287420177693754813819023018221692969529426871988631381044842568898208670698527301997) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49958132563 : Int) * 549755813888 - (24979066281 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G012082P01AtanUp - q11EdgeS001G012082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((7324471646523691901125787918311612161659381396586467589335788697497851287420177693754813819023018221692969529426871988631381044842568898208670698527301997 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanH0) + ((q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P01AtanUp - q11EdgeS001G012082P01AtanDown)) = N3.frac (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G012082P01AtanSeries.lo = N3.frac (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9915feb814a16d41
  have hBridge52 : q11EdgeS001G012082P01AtanSeries.hi = N3.frac (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e326117ca2e7f385
  have hInt53 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanH0) - ((q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanP6) / (13 : Rat))) = q11EdgeS001G012082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanH0) + ((q11EdgeS001G012082P01AtanDown * q11EdgeS001G012082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P01AtanUp - q11EdgeS001G012082P01AtanDown)) = q11EdgeS001G012082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b036322f83877bfc : q11EdgeS001G012082P01AtanShifted.lo = N3.frac (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21ad55085d7a6c81 : q11EdgeS001G012082P01AtanShifted.hi = N3.frac (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P01AtanShifted_exact : atanS q11EdgeS001G012082P01AtanReduced = q11EdgeS001G012082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082P01AtanReduced q11EdgeS001G012082P01AtanRatio q11EdgeS001G012082P01AtanIndex q11EdgeS001G012082P01AtanSeries q11EdgeS001G012082P01AtanShifted
    q11EdgeS001G012082P01AtanIndex_exact q11EdgeS001G012082P01AtanRatio_exact q11EdgeS001G012082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P01AtanSeries.lo = N3.frac (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9915feb814a16d41
  have hBridge5 : q11EdgeS001G012082P01AtanSeries.hi = N3.frac (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e326117ca2e7f385
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G012082P01AtanSeries.lo) = N3.frac (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G012082P01AtanSeries.hi) = N3.frac (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G012082P01AtanShifted.lo = N3.frac (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b036322f83877bfc
  have hBridge17 : q11EdgeS001G012082P01AtanShifted.hi = N3.frac (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21ad55085d7a6c81
  have hInt18 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G012082P01AtanSeries.lo) = q11EdgeS001G012082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G012082P01AtanSeries.hi) = q11EdgeS001G012082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G012082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fc58ab317239c8bb : q11EdgeS001G012082P01AtanPositive.lo = N3.frac (4693315657553550311472962309095472738926936492528339349401189623378313353274677441069662572695801509573620080424141477598813747191282813202837377716142151187776206457863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45d9d9eb1a51ed3d : q11EdgeS001G012082P01AtanPositive.hi = N3.frac (4693315657556348642242090729990372183264956627496425075808954741479797303598769681033038798613295139991265149801253584233068071701761757789114198623191260281410623976441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P01AtanPositive_exact : atanP q11EdgeS001G012082P01AtanMagnitude = q11EdgeS001G012082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082P01AtanMagnitude q11EdgeS001G012082P01AtanReduced q11EdgeS001G012082P01AtanShifted q11EdgeS001G012082P01AtanPositive
    q11EdgeS001G012082P01AtanReduced_exact q11EdgeS001G012082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P01AtanMagnitude = N3.frac (725195536827601831489) (32950460775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32950460775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32950460774999999999 rfl
  have hInt7 : (1 : Int) * 32950460775000000000 < (725195536827601831489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 692245076052601831488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082P01AtanShifted.lo = N3.frac (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b036322f83877bfc
  have hBridge24 : q11EdgeS001G012082P01AtanShifted.hi = N3.frac (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21ad55085d7a6c81
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (7324471646670404937242933549303056855686526053289740329194921252805563131836165013023076729636582412327667333247249597088624886372689439057856000021799277 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4693315657553550311472962309095472738926936492528339349401189623378313353274677441069662572695801509573620080424141477598813747191282813202837377716142151187776206457863 : Int) * 100000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P01AtanShifted.hi) = N3.frac (4693315657553550311472962309095472738926936492528339349401189623378313353274677441069662572695801509573620080424141477598813747191282813202837377716142151187776206457863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (7324471646523691813821016841674162225148585942373287827613666029031492561213080775530104623687604172210275270637617165104610236446721750629536944063209107 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4693315657556348642242090729990372183264956627496425075808954741479797303598769681033038798613295139991265149801253584233068071701761757789114198623191260281410623976441 : Int) * 200000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P01AtanShifted.lo) = N3.frac (4693315657556348642242090729990372183264956627496425075808954741479797303598769681033038798613295139991265149801253584233068071701761757789114198623191260281410623976441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082P01AtanPositive.lo = N3.frac (4693315657553550311472962309095472738926936492528339349401189623378313353274677441069662572695801509573620080424141477598813747191282813202837377716142151187776206457863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc58ab317239c8bb
  have hBridge46 : q11EdgeS001G012082P01AtanPositive.hi = N3.frac (4693315657556348642242090729990372183264956627496425075808954741479797303598769681033038798613295139991265149801253584233068071701761757789114198623191260281410623976441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_45d9d9eb1a51ed3d
  have hInt47 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (4693315657553550311472962309095472738926936492528339349401189623378313353274677441069662572695801509573620080424141477598813747191282813202837377716142151187776206457863 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4693315657553550311472962309095472738926936492528339349401189623378313353274677441069662572695801509573620080424141477598813747191282813202837377716142151187776206457863 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P01AtanShifted.hi) = q11EdgeS001G012082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (4693315657556348642242090729990372183264956627496425075808954741479797303598769681033038798613295139991265149801253584233068071701761757789114198623191260281410623976441 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4693315657556348642242090729990372183264956627496425075808954741479797303598769681033038798613295139991265149801253584233068071701761757789114198623191260281410623976441 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P01AtanShifted.lo) = q11EdgeS001G012082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082P01AtanValue_exact : atanI q11EdgeS001G012082P01AtanArgument = q11EdgeS001G012082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082P01AtanArgument q11EdgeS001G012082P01AtanMagnitude q11EdgeS001G012082P01AtanPositive q11EdgeS001G012082P01AtanValue
    q11EdgeS001G012082P01AtanMagnitude_exact q11EdgeS001G012082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P01AtanArgument = N3.frac (725195536827601831489) (32950460775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32950460775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32950460774999999999 rfl
  have hInt7 : (0 : Int) * 32950460775000000000 ≤ (725195536827601831489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 725195536827601831489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P01AtanPositive.lo = N3.frac (4693315657553550311472962309095472738926936492528339349401189623378313353274677441069662572695801509573620080424141477598813747191282813202837377716142151187776206457863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc58ab317239c8bb
  have hBridge10 : q11EdgeS001G012082P01AtanPositive.hi = N3.frac (4693315657556348642242090729990372183264956627496425075808954741479797303598769681033038798613295139991265149801253584233068071701761757789114198623191260281410623976441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_45d9d9eb1a51ed3d
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1677185030444 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) ≤ (4693315657553550311472962309095472738926936492528339349401189623378313353274677441069662572695801509573620080424141477598813747191282813202837377716142151187776206457863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1615056714038242299521953838025127585807514451341726688106652241136054843660929384574508637376033054582206034470876565717287849493655527702004680751708596087190284402688 rfl
  have hInt13 : (4693315657553550311472962309095472738926936492528339349401189623378313353274677441069662572695801509573620080424141477598813747191282813202837377716142151187776206457863 : Int) * 1099511627776 < ((1677185030444 : Int)+1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1461738657153199643727748391659017125138303878068868878180132858270711542119831610616065057803344632192919388842381801808465675335851006295874916713891403912809715597311 rfl
  have hBridge14 : (rdn q11EdgeS001G012082P01AtanPositive.lo) = N3.frac (1677185030444) 1099511627776 := root129_rdn_cert (1677185030444 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1677185030446 : Int)-1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) < (4693315657556348642242090729990372183264956627496425075808954741479797303598769681033038798613295139991265149801253584233068071701761757789114198623191260281410623976441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1615058561866856463207590268275408238684850975244345251855368123710669969581961172626875596813332311256063374623079220675573056095879220552119815598691001796497785225215 rfl
  have hInt17 : (4693315657556348642242090729990372183264956627496425075808954741479797303598769681033038798613295139991265149801253584233068071701761757789114198623191260281410623976441 : Int) * 1099511627776 ≤ (1677185030446 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1461736809324585480042111961408736472260967354166250314431416975696096416198799822563698098366045375519062048690179146850180468733627313445759781866908998203502214774784 rfl
  have hBridge18 : (rup q11EdgeS001G012082P01AtanPositive.hi) = N3.frac (1677185030446) 1099511627776 := root129_rup_cert (1677185030446 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082P01AtanValue.lo = N3.frac (419296257611) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G012082P01AtanValue.hi = N3.frac (838592515223) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677185030444 : Int) * 274877906944 = (419296257611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082P01AtanPositive.lo) = q11EdgeS001G012082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677185030446 : Int) * 549755813888 = (838592515223 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082P01AtanPositive.hi) = q11EdgeS001G012082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082P01 : EV := ⟨⟨((-497013091479 : Rat) / 1099511627776), ((-124253272869 : Rat) / 274877906944)⟩, ⟨((194535155845 : Rat) / 274877906944), ((778140623381 : Rat) / 1099511627776)⟩, ⟨((419296257611 : Rat) / 274877906944), ((838592515223 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G012082P01AtU_exact : edge q11EdgeS001G012082P01U q11EdgeS001G012082Y = q11EdgeS001G012082P01 := by
  refine q11Edge082_exact q11EdgeS001G012082P01U q11EdgeS001G012082Y q11EdgeS001G012082P01LogArgument q11EdgeS001G012082P01AtanArgument q11EdgeS001G012082P01LogValue q11EdgeS001G012082P01AtanValue q11EdgeS001G012082P01
    q11EdgeS001G012082P01LogArgument_exact q11EdgeS001G012082P01AtanArgument_exact q11EdgeS001G012082P01LogValue_exact q11EdgeS001G012082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P01U = N3.frac (5076368757793212820423) (2504057963074613822500) := rfl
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
  have hInt18 : (0 : Int) * 2504057963074613822500 ≤ (5076368757793212820423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076368757793212820423 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082P01LogValue.lo = N3.frac (194535155845) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G012082P01LogValue.hi = N3.frac (778140623381) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (194535155845 : Int) * (274877906944 : Int) = (194535155845 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P01LogValue.lo) = N3.frac (194535155845) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (778140623381 : Int) * (1099511627776 : Int) = (778140623381 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P01LogValue.hi) = N3.frac (778140623381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082P01AtanValue.lo = N3.frac (419296257611) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G012082P01AtanValue.hi = N3.frac (838592515223) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((194535155845 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80342751099 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P01LogValue.lo) - (1 : Rat)) = N3.frac (-80342751099) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (52946939365877375879222394880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5076368757793212820423 : Int) * (-80342751099 : Int) * (52946939365877375879222394880000 : Int) = (-31373033199547685703290836376529 : Int) * 2504057963074613822500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P01LogValue.lo) - (1 : Rat))) = N3.frac (-31373033199547685703290836376529) (52946939365877375879222394880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150969411738768395093409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (419296257611 : Int) * (2150969411738768395093409792 : Int) = (302225106958152671748984375 : Int) * 1001623185229845529 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082P01AtanValue.lo) = N3.frac (302225106958152671748984375) (2150969411738768395093409792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (52946939365877375879222394880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150969411738768395093409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688310211756405886429891133440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-31373033199547685703290836376529 : Int) * 2150969411738768395093409792 + (302225106958152671748984375 : Int) * 52946939365877375879222394880000) * (688310211756405886429891133440000 : Int) = (-311137397367511059183105872894877 : Int) * 52946939365877375879222394880000 * 2150969411738768395093409792 := rfl
  have hBridge57 : ((q11EdgeS001G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P01AtanValue.lo)) = N3.frac (-311137397367511059183105872894877) (688310211756405886429891133440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((778140623381 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321371004395 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P01LogValue.hi) - (1 : Rat)) = N3.frac (-321371004395) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2504057963074613822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550648169405124709143912906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5076368757793212820423 : Int) * (-321371004395 : Int) * (550648169405124709143912906752000 : Int) = (-326279545274280657562666055751817 : Int) * 2504057963074613822500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P01LogValue.hi) - (1 : Rat))) = N3.frac (-326279545274280657562666055751817) (550648169405124709143912906752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (838592515223 : Int) * (4301938823477536790186819584 : Int) = (604450213917026134827421875 : Int) * 1001623185229845529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082P01AtanValue.hi) = N3.frac (604450213917026134827421875) (4301938823477536790186819584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550648169405124709143912906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550648169405124709143912906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-326279545274280657562666055751817 : Int) * 4301938823477536790186819584 + (604450213917026134827421875 : Int) * 550648169405124709143912906752000) * (550648169405124709143912906752000 : Int) = (-248909917892901312304756055751817 : Int) * 550648169405124709143912906752000 * 4301938823477536790186819584 := rfl
  have hBridge77 : ((q11EdgeS001G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P01AtanValue.hi)) = N3.frac (-248909917892901312304756055751817) (550648169405124709143912906752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688310211756405886429891133440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-497013091479 : Int) * 688310211756405886429891133440000 ≤ (-311137397367511059183105872894877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76198116334955478434148356456448 rfl
  have hInt80 : (-311137397367511059183105872894877 : Int) * 1099511627776 < ((-497013091479 : Int)+1) * 688310211756405886429891133440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 612112095421450407995742776983551 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P01AtanValue.lo))) = N3.frac (-497013091479) 1099511627776 := root129_rdn_cert (-497013091479 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550648169405124709143912906752000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-497013091476 : Int)-1) * 550648169405124709143912906752000 < (-248909917892901312304756055751817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177409810807734834979029813035007 rfl
  have hInt84 : (-248909917892901312304756055751817 : Int) * 1099511627776 ≤ (-497013091476 : Int) * 550648169405124709143912906752000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373238358597389874164883093716992 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P01AtanValue.hi))) = N3.frac (-497013091476) 1099511627776 := root129_rup_cert (-497013091476 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082P01.g.lo = N3.frac (-497013091479) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-497013091479 : Int) * 1099511627776 = (-497013091479 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P01AtanValue.lo))) = q11EdgeS001G012082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082P01.g.hi = N3.frac (-124253272869) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-497013091476 : Int) * 274877906944 = (-124253272869 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P01AtanValue.hi))) = q11EdgeS001G012082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082P01.l.lo = N3.frac (194535155845) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (194535155845 : Int) * 274877906944 = (194535155845 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P01LogValue.lo) = q11EdgeS001G012082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082P01.l.hi = N3.frac (778140623381) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (778140623381 : Int) * 1099511627776 = (778140623381 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P01LogValue.hi) = q11EdgeS001G012082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082P01.a.lo = N3.frac (419296257611) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (419296257611 : Int) * 274877906944 = (419296257611 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G012082P01AtanValue.lo = q11EdgeS001G012082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082P01.a.hi = N3.frac (838592515223) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (838592515223 : Int) * 549755813888 = (838592515223 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G012082P01AtanValue.hi = q11EdgeS001G012082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082P01_exact : edge (q11EdgeS001G012082X - pinnedEdge 1) q11EdgeS001G012082Y = q11EdgeS001G012082P01 := by
  rw [q11EdgeS001G012082P01U_exact]
  exact q11EdgeS001G012082P01AtU_exact

end Li2Lean.P0.Q11Data
end
