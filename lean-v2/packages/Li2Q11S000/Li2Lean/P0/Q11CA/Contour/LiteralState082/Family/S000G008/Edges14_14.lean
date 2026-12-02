/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G008.Coordinates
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
def q11EdgeS000G008082E0U : Rat := ((12031968079478216980129 : Rat) / 5000212520118395605000)
def q11EdgeS000G008082E0LogArgument : Rat := ((144773828249347125081627002084465700380856641 : Rat) / 25002125246348756772881966719283316025000000)
def q11EdgeS000G008082E0AtanArgument : Rat := ((255999320839962063407 : Rat) / 1588263850000000000)
theorem q11EdgeS000G008082E0U_exact : q11EdgeS000G008082X = q11EdgeS000G008082E0U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : q11EdgeS000G008082E0U = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031968079478216980129 : Int) * 5000212520118395605000 = (12031968079478216980129 : Int) * 5000212520118395605000 := rfl
  have hBridge6 : q11EdgeS000G008082X = q11EdgeS000G008082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G008082E0LogArgument_exact : q11EdgeS000G008082E0U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082E0LogArgument := by
  have hBridge1 : q11EdgeS000G008082E0U = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hInt2 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031968079478216980129 : Int) * (12031968079478216980129 : Int) * (25002125246348756772881966719283316025000000 : Int) = (144768255865582733120724502084465700380856641 : Int) * 5000212520118395605000 * 5000212520118395605000 := rfl
  have hBridge6 : (q11EdgeS000G008082E0U * q11EdgeS000G008082E0U) = N3.frac (144768255865582733120724502084465700380856641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E0U ^ 2) = (q11EdgeS000G008082E0U * q11EdgeS000G008082E0U) := pow_two q11EdgeS000G008082E0U
  have hBridge8 : (q11EdgeS000G008082E0U ^ 2) = N3.frac (144768255865582733120724502084465700380856641) (25002125246348756772881966719283316025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt10 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14929680190000000 : Int) * (14929680190000000 : Int) * (1000085009853950270915278668771332641 : Int) = (222895350575678436100000000000000 : Int) * 1000042504023679121 * 1000042504023679121 := rfl
  have hBridge14 : (q11EdgeS000G008082Y * q11EdgeS000G008082Y) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G008082Y ^ 2) = (q11EdgeS000G008082Y * q11EdgeS000G008082Y) := pow_two q11EdgeS000G008082Y
  have hBridge16 : (q11EdgeS000G008082Y ^ 2) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := hBridge15.trans hBridge14
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144768255865582733120724502084465700380856641 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 25002125246348756772881966719283316025000000) * (25002125246348756772881966719283316025000000 : Int) = (144773828249347125081627002084465700380856641 : Int) * 25002125246348756772881966719283316025000000 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082E0U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (144773828249347125081627002084465700380856641) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082E0LogArgument = N3.frac (144773828249347125081627002084465700380856641) (25002125246348756772881966719283316025000000) := rfl
  have hInt23 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144773828249347125081627002084465700380856641 : Int) * 25002125246348756772881966719283316025000000 = (144773828249347125081627002084465700380856641 : Int) * 25002125246348756772881966719283316025000000 := rfl
  have hBridge26 : ((q11EdgeS000G008082E0U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082E0AtanArgument_exact : q11EdgeS000G008082E0U / q11EdgeS000G008082Y = q11EdgeS000G008082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G008082E0U = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1588263850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031968079478216980129 : Int) * 1000042504023679121 * (1588263850000000000 : Int) = (255999320839962063407 : Int) * 5000212520118395605000 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082E0U / q11EdgeS000G008082Y) = N3.frac (255999320839962063407) (1588263850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082E0AtanArgument = N3.frac (255999320839962063407) (1588263850000000000) := rfl
  have hInt10 : (1588263850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1588263850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (255999320839962063407 : Int) * 1588263850000000000 = (255999320839962063407 : Int) * 1588263850000000000 := rfl
  have hBridge13 : (q11EdgeS000G008082E0U / q11EdgeS000G008082Y) = q11EdgeS000G008082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082E0LogK : Int := 3
def q11EdgeS000G008082E0LogDown : Rat := ((795834883981 : Rat) / 1099511627776)
def q11EdgeS000G008082E0LogUp : Rat := ((397917441991 : Rat) / 549755813888)
def q11EdgeS000G008082E0LogY : Rat := ((-303676743795 : Rat) / 1895346511757)
theorem q11EdgeS000G008082E0LogK_exact : logRed q11EdgeS000G008082E0LogArgument = q11EdgeS000G008082E0LogK := by
  have hBridge1 : q11EdgeS000G008082E0LogArgument = N3.frac (144773828249347125081627002084465700380856641) (25002125246348756772881966719283316025000000) := rfl
  have hInt2 : (25002125246348756772881966719283316025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1039502827535177615893720349976969633048961 : Int) * 144773828249347125081627002084465700380856641 + (-6019200461379421119020422593911014941356395 : Int) * 25002125246348756772881966719283316025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082E0LogArgument.num = (144773828249347125081627002084465700380856641 : Int) ∧ q11EdgeS000G008082E0LogArgument.den = (25002125246348756772881966719283316025000000 : Nat) := N3.canonical hInt2 (1039502827535177615893720349976969633048961) (-6019200461379421119020422593911014941356395) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144773828249347125081627002084465700380856641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144773828249347125081627002084465700380856641 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144773828249347125081627002084465700380856641 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25002125246348756772881966719283316025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25002125246348756772881966719283316025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25002125246348756772881966719283316025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100008500985395027091527866877133264100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144773828249347125081627002084465700380856641 : Int) * 1 * (100008500985395027091527866877133264100000000 : Int) = (144773828249347125081627002084465700380856641 : Int) * 25002125246348756772881966719283316025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G008082E0LogArgument / pow2z (2 : Int)) = N3.frac (144773828249347125081627002084465700380856641) (100008500985395027091527866877133264100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100008500985395027091527866877133264100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100008500985395027091527866877133264099999999 rfl
  have hInt41 : (4 : Int) * 100008500985395027091527866877133264100000000 < (144773828249347125081627002084465700380856641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34287480806461266878769538744864044742569922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G008082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G008082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144773828249347125081627002084465700380856641 : Int) - (Nat.log2 25002125246348756772881966719283316025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G008082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G008082E0LogDown_exact : rdn (q11EdgeS000G008082E0LogArgument / pow2z q11EdgeS000G008082E0LogK) = q11EdgeS000G008082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G008082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G008082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E0LogArgument = N3.frac (144773828249347125081627002084465700380856641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200017001970790054183055733754266528200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144773828249347125081627002084465700380856641 : Int) * 1 * (200017001970790054183055733754266528200000000 : Int) = (144773828249347125081627002084465700380856641 : Int) * 25002125246348756772881966719283316025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082E0LogArgument / pow2z q11EdgeS000G008082E0LogK) = N3.frac (144773828249347125081627002084465700380856641) (200017001970790054183055733754266528200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200017001970790054183055733754266528200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795834883981 : Int) * 200017001970790054183055733754266528200000000 ≤ (144773828249347125081627002084465700380856641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151558786084718323982299235196923731009660416 rfl
  have hInt18 : (144773828249347125081627002084465700380856641 : Int) * 1099511627776 < ((795834883981 : Int)+1) * 200017001970790054183055733754266528200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48458215886071730200756498557342797190339583 rfl
  have hBridge19 : (rdn (q11EdgeS000G008082E0LogArgument / pow2z q11EdgeS000G008082E0LogK)) = N3.frac (795834883981) 1099511627776 := root129_rdn_cert (795834883981 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082E0LogDown = N3.frac (795834883981) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795834883981 : Int) * 1099511627776 = (795834883981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G008082E0LogArgument / pow2z q11EdgeS000G008082E0LogK)) = q11EdgeS000G008082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082E0LogUp_exact : rup (q11EdgeS000G008082E0LogArgument / pow2z q11EdgeS000G008082E0LogK) = q11EdgeS000G008082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G008082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G008082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E0LogArgument = N3.frac (144773828249347125081627002084465700380856641) (25002125246348756772881966719283316025000000) := rfl
  have hInt10 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200017001970790054183055733754266528200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144773828249347125081627002084465700380856641 : Int) * 1 * (200017001970790054183055733754266528200000000 : Int) = (144773828249347125081627002084465700380856641 : Int) * 25002125246348756772881966719283316025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082E0LogArgument / pow2z q11EdgeS000G008082E0LogK) = N3.frac (144773828249347125081627002084465700380856641) (200017001970790054183055733754266528200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200017001970790054183055733754266528200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795834883982 : Int)-1) * 200017001970790054183055733754266528200000000 < (144773828249347125081627002084465700380856641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151558786084718323982299235196923731009660415 rfl
  have hInt18 : (144773828249347125081627002084465700380856641 : Int) * 1099511627776 ≤ (795834883982 : Int) * 200017001970790054183055733754266528200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48458215886071730200756498557342797190339584 rfl
  have hBridge19 : (rup (q11EdgeS000G008082E0LogArgument / pow2z q11EdgeS000G008082E0LogK)) = N3.frac (795834883982) 1099511627776 := root129_rup_cert (795834883982 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082E0LogUp = N3.frac (397917441991) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795834883982 : Int) * 549755813888 = (397917441991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G008082E0LogArgument / pow2z q11EdgeS000G008082E0LogK)) = q11EdgeS000G008082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082E0LogY_exact : logCoordinate q11EdgeS000G008082E0LogDown = q11EdgeS000G008082E0LogY := by
  have hBridge1 : q11EdgeS000G008082E0LogDown = N3.frac (795834883981) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795834883981 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-303676743795 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082E0LogDown - (1 : Rat)) = N3.frac (-303676743795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795834883981 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1895346511757 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082E0LogDown + (1 : Rat)) = N3.frac (1895346511757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-303676743795 : Int) * 1099511627776 * (1895346511757 : Int) = (-303676743795 : Int) * 1099511627776 * (1895346511757 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082E0LogDown - (1 : Rat)) / (q11EdgeS000G008082E0LogDown + (1 : Rat))) = N3.frac (-303676743795) (1895346511757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082E0LogDown = ((q11EdgeS000G008082E0LogDown - (1 : Rat)) / (q11EdgeS000G008082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082E0LogDown = N3.frac (-303676743795) (1895346511757) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082E0LogY = N3.frac (-303676743795) (1895346511757) := rfl
  have hInt23 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-303676743795 : Int) * 1895346511757 = (-303676743795 : Int) * 1895346511757 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082E0LogDown = q11EdgeS000G008082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082E0LogH0 : Rat := ((46465992216519714464625874026830715623735726628222879685580926397736102101768000232329642030528819038766814339629847639937148 : Rat) / 46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173)
def q11EdgeS000G008082E0LogH1 : Rat := ((13024505644951352831379906922544057563569357370062952462401562478702298380366714615262045141345913997 : Rat) / 38469889813977221770521639786751427941659371707402145704659498906228146020940752232557151411332121031)
def q11EdgeS000G008082E0LogH2 : Rat := ((3636412744934266402811368671192953363111832139605998708755116760929989994848 : Rat) / 17848118938324236770972189236332329827719095096963163574920361747484851479865)
def q11EdgeS000G008082E0LogH3 : Rat := ((144847695759148493141014427855862350891981680060711 : Rat) / 993676928663813091808753156607753351882649940126877)
def q11EdgeS000G008082E0LogH4 : Rat := ((40345698478421111770515764 : Rat) / 355641501563313346183477851)
def q11EdgeS000G008082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082E0LogP1 : Rat := ((92219564721934071002025 : Rat) / 3592338399629427739227049)
def q11EdgeS000G008082E0LogP2 : Rat := ((8504448117502987050292380107756873987554100625 : Rat) / 12904895177452118075438352683217575998475973248401)
def q11EdgeS000G008082E0LogP3 : Rat := ((784276503596397085570048669375415197384361371836770366774691428765625 : Rat) / 46358750489153861742784907107356700851218428823280944350442498045415198649)
def q11EdgeS000G008082E0LogP4 : Rat := ((72325637783300100234721828586484237470365615447674615072049839951088578617792911252625390625 : Rat) / 166536319541026934071522250159097090656534076655420544176015146780208424333076849491589400049056801)
def q11EdgeS000G008082E0LogP5 : Rat := ((6669838834612203847518061287200280639369632814375639015249977540163610411821304287055551206017775837158050791015625 : Rat) / 598254815620187690266272797295619276494489411251069817119124467369559346957237713784600916162734411153861792027741236610249)
def q11EdgeS000G008082E0LogP6 : Rat := ((615089634093389450696228547591555605127531641410996821959858183718638678078783602446565815566338290443110542714446728740425433711181640625 : Rat) / 2149133746915623415408160082605876871082006352098036111058937744047668723846929958572795230062234911381389942524111211703324637506110672328131425201)
theorem q11EdgeS000G008082E0LogH6_exact : hsum (q11EdgeS000G008082E0LogY ^ 2) 6 0 = q11EdgeS000G008082E0LogH6 := by
  have hBridge1 : q11EdgeS000G008082E0LogY = N3.frac (-303676743795) (1895346511757) := rfl
  have hInt2 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303676743795 : Int) * (-303676743795 : Int) * (3592338399629427739227049 : Int) = (92219564721934071002025 : Int) * 1895346511757 * 1895346511757 := rfl
  have hBridge6 : (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) = N3.frac (92219564721934071002025) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E0LogY ^ 2) = (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) := pow_two q11EdgeS000G008082E0LogY
  have hBridge8 : (q11EdgeS000G008082E0LogY ^ 2) = N3.frac (92219564721934071002025) (3592338399629427739227049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082E0LogH5_exact : hsum (q11EdgeS000G008082E0LogY ^ 2) 5 1 = q11EdgeS000G008082E0LogH5 := by
  have hBridge1 : q11EdgeS000G008082E0LogY = N3.frac (-303676743795) (1895346511757) := rfl
  have hInt2 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303676743795 : Int) * (-303676743795 : Int) * (3592338399629427739227049 : Int) = (92219564721934071002025 : Int) * 1895346511757 * 1895346511757 := rfl
  have hBridge6 : (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) = N3.frac (92219564721934071002025) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E0LogY ^ 2) = (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) := pow_two q11EdgeS000G008082E0LogY
  have hBridge8 : (q11EdgeS000G008082E0LogY ^ 2) = N3.frac (92219564721934071002025) (3592338399629427739227049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92219564721934071002025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3592338399629427739227049 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH6)) = q11EdgeS000G008082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082E0LogY ^ 2) 5 0 q11EdgeS000G008082E0LogH6 q11EdgeS000G008082E0LogH5 q11EdgeS000G008082E0LogH6_exact hBridge32
theorem q11EdgeS000G008082E0LogH4_exact : hsum (q11EdgeS000G008082E0LogY ^ 2) 4 2 = q11EdgeS000G008082E0LogH4 := by
  have hBridge1 : q11EdgeS000G008082E0LogY = N3.frac (-303676743795) (1895346511757) := rfl
  have hInt2 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303676743795 : Int) * (-303676743795 : Int) * (3592338399629427739227049 : Int) = (92219564721934071002025 : Int) * 1895346511757 * 1895346511757 := rfl
  have hBridge6 : (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) = N3.frac (92219564721934071002025) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E0LogY ^ 2) = (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) := pow_two q11EdgeS000G008082E0LogY
  have hBridge8 : (q11EdgeS000G008082E0LogY ^ 2) = N3.frac (92219564721934071002025) (3592338399629427739227049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E0LogH4 = N3.frac (40345698478421111770515764) (355641501563313346183477851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39515722395923705131497539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92219564721934071002025 : Int) * (1 : Int) * (39515722395923705131497539 : Int) = (92219564721934071002025 : Int) * 3592338399629427739227049 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH5) = N3.frac (92219564721934071002025) (39515722395923705131497539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39515722395923705131497539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355641501563313346183477851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39515722395923705131497539 + (92219564721934071002025 : Int) * 9) * (355641501563313346183477851 : Int) = (40345698478421111770515764 : Int) * 9 * 39515722395923705131497539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH5)) = N3.frac (40345698478421111770515764) (355641501563313346183477851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355641501563313346183477851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355641501563313346183477851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40345698478421111770515764 : Int) * 355641501563313346183477851 = (40345698478421111770515764 : Int) * 355641501563313346183477851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH5)) = q11EdgeS000G008082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082E0LogY ^ 2) 4 1 q11EdgeS000G008082E0LogH5 q11EdgeS000G008082E0LogH4 q11EdgeS000G008082E0LogH5_exact hBridge32
theorem q11EdgeS000G008082E0LogH3_exact : hsum (q11EdgeS000G008082E0LogY ^ 2) 3 3 = q11EdgeS000G008082E0LogH3 := by
  have hBridge1 : q11EdgeS000G008082E0LogY = N3.frac (-303676743795) (1895346511757) := rfl
  have hInt2 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303676743795 : Int) * (-303676743795 : Int) * (3592338399629427739227049 : Int) = (92219564721934071002025 : Int) * 1895346511757 * 1895346511757 := rfl
  have hBridge6 : (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) = N3.frac (92219564721934071002025) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E0LogY ^ 2) = (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) := pow_two q11EdgeS000G008082E0LogY
  have hBridge8 : (q11EdgeS000G008082E0LogY ^ 2) = N3.frac (92219564721934071002025) (3592338399629427739227049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E0LogH3 = N3.frac (144847695759148493141014427855862350891981680060711) (993676928663813091808753156607753351882649940126877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082E0LogH4 = N3.frac (40345698478421111770515764) (355641501563313346183477851) := rfl
  have hInt19 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355641501563313346183477851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141953846951973298829821879515393335983235705732411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92219564721934071002025 : Int) * (40345698478421111770515764 : Int) * (141953846951973298829821879515393335983235705732411 : Int) = (413406972453599187313221191495573558392282046900 : Int) * 3592338399629427739227049 * 355641501563313346183477851 := rfl
  have hBridge23 : ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH4) = N3.frac (413406972453599187313221191495573558392282046900) (141953846951973298829821879515393335983235705732411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141953846951973298829821879515393335983235705732411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (993676928663813091808753156607753351882649940126877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141953846951973298829821879515393335983235705732411 + (413406972453599187313221191495573558392282046900 : Int) * 7) * (993676928663813091808753156607753351882649940126877 : Int) = (144847695759148493141014427855862350891981680060711 : Int) * 7 * 141953846951973298829821879515393335983235705732411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH4)) = N3.frac (144847695759148493141014427855862350891981680060711) (993676928663813091808753156607753351882649940126877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (993676928663813091808753156607753351882649940126877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (993676928663813091808753156607753351882649940126877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144847695759148493141014427855862350891981680060711 : Int) * 993676928663813091808753156607753351882649940126877 = (144847695759148493141014427855862350891981680060711 : Int) * 993676928663813091808753156607753351882649940126877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH4)) = q11EdgeS000G008082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082E0LogY ^ 2) 3 2 q11EdgeS000G008082E0LogH4 q11EdgeS000G008082E0LogH3 q11EdgeS000G008082E0LogH4_exact hBridge32
theorem q11EdgeS000G008082E0LogH2_exact : hsum (q11EdgeS000G008082E0LogY ^ 2) 2 4 = q11EdgeS000G008082E0LogH2 := by
  have hBridge1 : q11EdgeS000G008082E0LogY = N3.frac (-303676743795) (1895346511757) := rfl
  have hInt2 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303676743795 : Int) * (-303676743795 : Int) * (3592338399629427739227049 : Int) = (92219564721934071002025 : Int) * 1895346511757 * 1895346511757 := rfl
  have hBridge6 : (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) = N3.frac (92219564721934071002025) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E0LogY ^ 2) = (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) := pow_two q11EdgeS000G008082E0LogY
  have hBridge8 : (q11EdgeS000G008082E0LogY ^ 2) = N3.frac (92219564721934071002025) (3592338399629427739227049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E0LogH2 = N3.frac (3636412744934266402811368671192953363111832139605998708755116760929989994848) (17848118938324236770972189236332329827719095096963163574920361747484851479865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082E0LogH3 = N3.frac (144847695759148493141014427855862350891981680060711) (993676928663813091808753156607753351882649940126877) := rfl
  have hInt19 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (993676928663813091808753156607753351882649940126877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3569623787664847354194437847266465965543819019392632714984072349496970295973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92219564721934071002025 : Int) * (144847695759148493141014427855862350891981680060711 : Int) * (3569623787664847354194437847266465965543819019392632714984072349496970295973 : Int) = (13357791453883809723386164785297479513602624042673198754208882286603939775 : Int) * 3592338399629427739227049 * 993676928663813091808753156607753351882649940126877 := rfl
  have hBridge23 : ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH3) = N3.frac (13357791453883809723386164785297479513602624042673198754208882286603939775) (3569623787664847354194437847266465965543819019392632714984072349496970295973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3569623787664847354194437847266465965543819019392632714984072349496970295973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17848118938324236770972189236332329827719095096963163574920361747484851479865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3569623787664847354194437847266465965543819019392632714984072349496970295973 + (13357791453883809723386164785297479513602624042673198754208882286603939775 : Int) * 5) * (17848118938324236770972189236332329827719095096963163574920361747484851479865 : Int) = (3636412744934266402811368671192953363111832139605998708755116760929989994848 : Int) * 5 * 3569623787664847354194437847266465965543819019392632714984072349496970295973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH3)) = N3.frac (3636412744934266402811368671192953363111832139605998708755116760929989994848) (17848118938324236770972189236332329827719095096963163574920361747484851479865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17848118938324236770972189236332329827719095096963163574920361747484851479865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17848118938324236770972189236332329827719095096963163574920361747484851479865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3636412744934266402811368671192953363111832139605998708755116760929989994848 : Int) * 17848118938324236770972189236332329827719095096963163574920361747484851479865 = (3636412744934266402811368671192953363111832139605998708755116760929989994848 : Int) * 17848118938324236770972189236332329827719095096963163574920361747484851479865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH3)) = q11EdgeS000G008082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082E0LogY ^ 2) 2 3 q11EdgeS000G008082E0LogH3 q11EdgeS000G008082E0LogH2 q11EdgeS000G008082E0LogH3_exact hBridge32
theorem q11EdgeS000G008082E0LogH1_exact : hsum (q11EdgeS000G008082E0LogY ^ 2) 1 5 = q11EdgeS000G008082E0LogH1 := by
  have hBridge1 : q11EdgeS000G008082E0LogY = N3.frac (-303676743795) (1895346511757) := rfl
  have hInt2 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303676743795 : Int) * (-303676743795 : Int) * (3592338399629427739227049 : Int) = (92219564721934071002025 : Int) * 1895346511757 * 1895346511757 := rfl
  have hBridge6 : (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) = N3.frac (92219564721934071002025) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E0LogY ^ 2) = (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) := pow_two q11EdgeS000G008082E0LogY
  have hBridge8 : (q11EdgeS000G008082E0LogY ^ 2) = N3.frac (92219564721934071002025) (3592338399629427739227049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E0LogH1 = N3.frac (13024505644951352831379906922544057563569357370062952462401562478702298380366714615262045141345913997) (38469889813977221770521639786751427941659371707402145704659498906228146020940752232557151411332121031) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082E0LogH2 = N3.frac (3636412744934266402811368671192953363111832139605998708755116760929989994848) (17848118938324236770972189236332329827719095096963163574920361747484851479865) := rfl
  have hInt19 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17848118938324236770972189236332329827719095096963163574920361747484851479865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12823296604659073923507213262250475980553123902467381901553166302076048673646917410852383803777373677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92219564721934071002025 : Int) * (3636412744934266402811368671192953363111832139605998708755116760929989994848 : Int) * (12823296604659073923507213262250475980553123902467381901553166302076048673646917410852383803777373677 : Int) = (67069680097426302624231220097860527672077822531856853616132058875416568906599068136553779189513440 : Int) * 3592338399629427739227049 * 17848118938324236770972189236332329827719095096963163574920361747484851479865 := rfl
  have hBridge23 : ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH2) = N3.frac (67069680097426302624231220097860527672077822531856853616132058875416568906599068136553779189513440) (12823296604659073923507213262250475980553123902467381901553166302076048673646917410852383803777373677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12823296604659073923507213262250475980553123902467381901553166302076048673646917410852383803777373677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38469889813977221770521639786751427941659371707402145704659498906228146020940752232557151411332121031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12823296604659073923507213262250475980553123902467381901553166302076048673646917410852383803777373677 + (67069680097426302624231220097860527672077822531856853616132058875416568906599068136553779189513440 : Int) * 3) * (38469889813977221770521639786751427941659371707402145704659498906228146020940752232557151411332121031 : Int) = (13024505644951352831379906922544057563569357370062952462401562478702298380366714615262045141345913997 : Int) * 3 * 12823296604659073923507213262250475980553123902467381901553166302076048673646917410852383803777373677 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH2)) = N3.frac (13024505644951352831379906922544057563569357370062952462401562478702298380366714615262045141345913997) (38469889813977221770521639786751427941659371707402145704659498906228146020940752232557151411332121031) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38469889813977221770521639786751427941659371707402145704659498906228146020940752232557151411332121031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38469889813977221770521639786751427941659371707402145704659498906228146020940752232557151411332121031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13024505644951352831379906922544057563569357370062952462401562478702298380366714615262045141345913997 : Int) * 38469889813977221770521639786751427941659371707402145704659498906228146020940752232557151411332121031 = (13024505644951352831379906922544057563569357370062952462401562478702298380366714615262045141345913997 : Int) * 38469889813977221770521639786751427941659371707402145704659498906228146020940752232557151411332121031 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH2)) = q11EdgeS000G008082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082E0LogY ^ 2) 1 4 q11EdgeS000G008082E0LogH2 q11EdgeS000G008082E0LogH1 q11EdgeS000G008082E0LogH2_exact hBridge32
theorem q11EdgeS000G008082E0LogH0_exact : hsum (q11EdgeS000G008082E0LogY ^ 2) 0 6 = q11EdgeS000G008082E0LogH0 := by
  have hBridge1 : q11EdgeS000G008082E0LogY = N3.frac (-303676743795) (1895346511757) := rfl
  have hInt2 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303676743795 : Int) * (-303676743795 : Int) * (3592338399629427739227049 : Int) = (92219564721934071002025 : Int) * 1895346511757 * 1895346511757 := rfl
  have hBridge6 : (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) = N3.frac (92219564721934071002025) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E0LogY ^ 2) = (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) := pow_two q11EdgeS000G008082E0LogY
  have hBridge8 : (q11EdgeS000G008082E0LogY ^ 2) = N3.frac (92219564721934071002025) (3592338399629427739227049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082E0LogH0 = N3.frac (46465992216519714464625874026830715623735726628222879685580926397736102101768000232329642030528819038766814339629847639937148) (46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082E0LogH1 = N3.frac (13024505644951352831379906922544057563569357370062952462401562478702298380366714615262045141345913997) (38469889813977221770521639786751427941659371707402145704659498906228146020940752232557151411332121031) := rfl
  have hInt19 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38469889813977221770521639786751427941659371707402145704659498906228146020940752232557151411332121031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92219564721934071002025 : Int) * (13024505644951352831379906922544057563569357370062952462401562478702298380366714615262045141345913997 : Int) * (46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173 : Int) = (400371413765262314122868635068031333660041961890503767408342410280032386060696270915371485998269379919456353493772420947975 : Int) * 3592338399629427739227049 * 38469889813977221770521639786751427941659371707402145704659498906228146020940752232557151411332121031 := rfl
  have hBridge23 : ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH1) = N3.frac (400371413765262314122868635068031333660041961890503767408342410280032386060696270915371485998269379919456353493772420947975) (46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173 + (400371413765262314122868635068031333660041961890503767408342410280032386060696270915371485998269379919456353493772420947975 : Int) * 1) * (46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173 : Int) = (46465992216519714464625874026830715623735726628222879685580926397736102101768000232329642030528819038766814339629847639937148 : Int) * 1 * 46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH1)) = N3.frac (46465992216519714464625874026830715623735726628222879685580926397736102101768000232329642030528819038766814339629847639937148) (46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46465992216519714464625874026830715623735726628222879685580926397736102101768000232329642030528819038766814339629847639937148 : Int) * 46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173 = (46465992216519714464625874026830715623735726628222879685580926397736102101768000232329642030528819038766814339629847639937148 : Int) * 46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082E0LogY ^ 2) * q11EdgeS000G008082E0LogH1)) = q11EdgeS000G008082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082E0LogY ^ 2) 0 5 q11EdgeS000G008082E0LogH1 q11EdgeS000G008082E0LogH0 q11EdgeS000G008082E0LogH1_exact hBridge32
theorem q11EdgeS000G008082E0LogP0_exact : (q11EdgeS000G008082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082E0LogP0 := by
  have hBridge1 : q11EdgeS000G008082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082E0LogP1_exact : (q11EdgeS000G008082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082E0LogP1 := by
  have hBridge1 : q11EdgeS000G008082E0LogP1 = N3.frac (92219564721934071002025) (3592338399629427739227049) := rfl
  have hBridge2 : q11EdgeS000G008082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082E0LogY = N3.frac (-303676743795) (1895346511757) := rfl
  have hInt4 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303676743795 : Int) * (-303676743795 : Int) * (3592338399629427739227049 : Int) = (92219564721934071002025 : Int) * 1895346511757 * 1895346511757 := rfl
  have hBridge8 : (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) = N3.frac (92219564721934071002025) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E0LogY ^ 2) = (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) := pow_two q11EdgeS000G008082E0LogY
  have hBridge10 : (q11EdgeS000G008082E0LogY ^ 2) = N3.frac (92219564721934071002025) (3592338399629427739227049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92219564721934071002025 : Int) * (3592338399629427739227049 : Int) = (92219564721934071002025 : Int) * 1 * 3592338399629427739227049 := rfl
  have hBridge15 : (q11EdgeS000G008082E0LogP0 * (q11EdgeS000G008082E0LogY ^ 2)) = N3.frac (92219564721934071002025) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92219564721934071002025 : Int) * 3592338399629427739227049 = (92219564721934071002025 : Int) * 3592338399629427739227049 := rfl
  have hBridge19 : (q11EdgeS000G008082E0LogP0 * (q11EdgeS000G008082E0LogY ^ 2)) = q11EdgeS000G008082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E0LogY ^ 2) 0 q11EdgeS000G008082E0LogP0 q11EdgeS000G008082E0LogP1 q11EdgeS000G008082E0LogP0_exact hBridge19
theorem q11EdgeS000G008082E0LogP2_exact : (q11EdgeS000G008082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082E0LogP2 := by
  have hBridge1 : q11EdgeS000G008082E0LogP2 = N3.frac (8504448117502987050292380107756873987554100625) (12904895177452118075438352683217575998475973248401) := rfl
  have hBridge2 : q11EdgeS000G008082E0LogP1 = N3.frac (92219564721934071002025) (3592338399629427739227049) := rfl
  have hBridge3 : q11EdgeS000G008082E0LogY = N3.frac (-303676743795) (1895346511757) := rfl
  have hInt4 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303676743795 : Int) * (-303676743795 : Int) * (3592338399629427739227049 : Int) = (92219564721934071002025 : Int) * 1895346511757 * 1895346511757 := rfl
  have hBridge8 : (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) = N3.frac (92219564721934071002025) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E0LogY ^ 2) = (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) := pow_two q11EdgeS000G008082E0LogY
  have hBridge10 : (q11EdgeS000G008082E0LogY ^ 2) = N3.frac (92219564721934071002025) (3592338399629427739227049) := hBridge9.trans hBridge8
  have hInt11 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12904895177452118075438352683217575998475973248401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92219564721934071002025 : Int) * (92219564721934071002025 : Int) * (12904895177452118075438352683217575998475973248401 : Int) = (8504448117502987050292380107756873987554100625 : Int) * 3592338399629427739227049 * 3592338399629427739227049 := rfl
  have hBridge15 : (q11EdgeS000G008082E0LogP1 * (q11EdgeS000G008082E0LogY ^ 2)) = N3.frac (8504448117502987050292380107756873987554100625) (12904895177452118075438352683217575998475973248401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12904895177452118075438352683217575998475973248401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12904895177452118075438352683217575998475973248401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8504448117502987050292380107756873987554100625 : Int) * 12904895177452118075438352683217575998475973248401 = (8504448117502987050292380107756873987554100625 : Int) * 12904895177452118075438352683217575998475973248401 := rfl
  have hBridge19 : (q11EdgeS000G008082E0LogP1 * (q11EdgeS000G008082E0LogY ^ 2)) = q11EdgeS000G008082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E0LogY ^ 2) 1 q11EdgeS000G008082E0LogP1 q11EdgeS000G008082E0LogP2 q11EdgeS000G008082E0LogP1_exact hBridge19
theorem q11EdgeS000G008082E0LogP3_exact : (q11EdgeS000G008082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082E0LogP3 := by
  have hBridge1 : q11EdgeS000G008082E0LogP3 = N3.frac (784276503596397085570048669375415197384361371836770366774691428765625) (46358750489153861742784907107356700851218428823280944350442498045415198649) := rfl
  have hBridge2 : q11EdgeS000G008082E0LogP2 = N3.frac (8504448117502987050292380107756873987554100625) (12904895177452118075438352683217575998475973248401) := rfl
  have hBridge3 : q11EdgeS000G008082E0LogY = N3.frac (-303676743795) (1895346511757) := rfl
  have hInt4 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303676743795 : Int) * (-303676743795 : Int) * (3592338399629427739227049 : Int) = (92219564721934071002025 : Int) * 1895346511757 * 1895346511757 := rfl
  have hBridge8 : (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) = N3.frac (92219564721934071002025) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E0LogY ^ 2) = (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) := pow_two q11EdgeS000G008082E0LogY
  have hBridge10 : (q11EdgeS000G008082E0LogY ^ 2) = N3.frac (92219564721934071002025) (3592338399629427739227049) := hBridge9.trans hBridge8
  have hInt11 : (12904895177452118075438352683217575998475973248401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46358750489153861742784907107356700851218428823280944350442498045415198649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8504448117502987050292380107756873987554100625 : Int) * (92219564721934071002025 : Int) * (46358750489153861742784907107356700851218428823280944350442498045415198649 : Int) = (784276503596397085570048669375415197384361371836770366774691428765625 : Int) * 12904895177452118075438352683217575998475973248401 * 3592338399629427739227049 := rfl
  have hBridge15 : (q11EdgeS000G008082E0LogP2 * (q11EdgeS000G008082E0LogY ^ 2)) = N3.frac (784276503596397085570048669375415197384361371836770366774691428765625) (46358750489153861742784907107356700851218428823280944350442498045415198649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46358750489153861742784907107356700851218428823280944350442498045415198649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46358750489153861742784907107356700851218428823280944350442498045415198649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (784276503596397085570048669375415197384361371836770366774691428765625 : Int) * 46358750489153861742784907107356700851218428823280944350442498045415198649 = (784276503596397085570048669375415197384361371836770366774691428765625 : Int) * 46358750489153861742784907107356700851218428823280944350442498045415198649 := rfl
  have hBridge19 : (q11EdgeS000G008082E0LogP2 * (q11EdgeS000G008082E0LogY ^ 2)) = q11EdgeS000G008082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E0LogY ^ 2) 2 q11EdgeS000G008082E0LogP2 q11EdgeS000G008082E0LogP3 q11EdgeS000G008082E0LogP2_exact hBridge19
theorem q11EdgeS000G008082E0LogP4_exact : (q11EdgeS000G008082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082E0LogP4 := by
  have hBridge1 : q11EdgeS000G008082E0LogP4 = N3.frac (72325637783300100234721828586484237470365615447674615072049839951088578617792911252625390625) (166536319541026934071522250159097090656534076655420544176015146780208424333076849491589400049056801) := rfl
  have hBridge2 : q11EdgeS000G008082E0LogP3 = N3.frac (784276503596397085570048669375415197384361371836770366774691428765625) (46358750489153861742784907107356700851218428823280944350442498045415198649) := rfl
  have hBridge3 : q11EdgeS000G008082E0LogY = N3.frac (-303676743795) (1895346511757) := rfl
  have hInt4 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303676743795 : Int) * (-303676743795 : Int) * (3592338399629427739227049 : Int) = (92219564721934071002025 : Int) * 1895346511757 * 1895346511757 := rfl
  have hBridge8 : (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) = N3.frac (92219564721934071002025) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E0LogY ^ 2) = (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) := pow_two q11EdgeS000G008082E0LogY
  have hBridge10 : (q11EdgeS000G008082E0LogY ^ 2) = N3.frac (92219564721934071002025) (3592338399629427739227049) := hBridge9.trans hBridge8
  have hInt11 : (46358750489153861742784907107356700851218428823280944350442498045415198649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166536319541026934071522250159097090656534076655420544176015146780208424333076849491589400049056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (784276503596397085570048669375415197384361371836770366774691428765625 : Int) * (92219564721934071002025 : Int) * (166536319541026934071522250159097090656534076655420544176015146780208424333076849491589400049056801 : Int) = (72325637783300100234721828586484237470365615447674615072049839951088578617792911252625390625 : Int) * 46358750489153861742784907107356700851218428823280944350442498045415198649 * 3592338399629427739227049 := rfl
  have hBridge15 : (q11EdgeS000G008082E0LogP3 * (q11EdgeS000G008082E0LogY ^ 2)) = N3.frac (72325637783300100234721828586484237470365615447674615072049839951088578617792911252625390625) (166536319541026934071522250159097090656534076655420544176015146780208424333076849491589400049056801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166536319541026934071522250159097090656534076655420544176015146780208424333076849491589400049056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166536319541026934071522250159097090656534076655420544176015146780208424333076849491589400049056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72325637783300100234721828586484237470365615447674615072049839951088578617792911252625390625 : Int) * 166536319541026934071522250159097090656534076655420544176015146780208424333076849491589400049056801 = (72325637783300100234721828586484237470365615447674615072049839951088578617792911252625390625 : Int) * 166536319541026934071522250159097090656534076655420544176015146780208424333076849491589400049056801 := rfl
  have hBridge19 : (q11EdgeS000G008082E0LogP3 * (q11EdgeS000G008082E0LogY ^ 2)) = q11EdgeS000G008082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E0LogY ^ 2) 3 q11EdgeS000G008082E0LogP3 q11EdgeS000G008082E0LogP4 q11EdgeS000G008082E0LogP3_exact hBridge19
theorem q11EdgeS000G008082E0LogP5_exact : (q11EdgeS000G008082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082E0LogP5 := by
  have hBridge1 : q11EdgeS000G008082E0LogP5 = N3.frac (6669838834612203847518061287200280639369632814375639015249977540163610411821304287055551206017775837158050791015625) (598254815620187690266272797295619276494489411251069817119124467369559346957237713784600916162734411153861792027741236610249) := rfl
  have hBridge2 : q11EdgeS000G008082E0LogP4 = N3.frac (72325637783300100234721828586484237470365615447674615072049839951088578617792911252625390625) (166536319541026934071522250159097090656534076655420544176015146780208424333076849491589400049056801) := rfl
  have hBridge3 : q11EdgeS000G008082E0LogY = N3.frac (-303676743795) (1895346511757) := rfl
  have hInt4 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303676743795 : Int) * (-303676743795 : Int) * (3592338399629427739227049 : Int) = (92219564721934071002025 : Int) * 1895346511757 * 1895346511757 := rfl
  have hBridge8 : (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) = N3.frac (92219564721934071002025) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E0LogY ^ 2) = (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) := pow_two q11EdgeS000G008082E0LogY
  have hBridge10 : (q11EdgeS000G008082E0LogY ^ 2) = N3.frac (92219564721934071002025) (3592338399629427739227049) := hBridge9.trans hBridge8
  have hInt11 : (166536319541026934071522250159097090656534076655420544176015146780208424333076849491589400049056801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598254815620187690266272797295619276494489411251069817119124467369559346957237713784600916162734411153861792027741236610249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72325637783300100234721828586484237470365615447674615072049839951088578617792911252625390625 : Int) * (92219564721934071002025 : Int) * (598254815620187690266272797295619276494489411251069817119124467369559346957237713784600916162734411153861792027741236610249 : Int) = (6669838834612203847518061287200280639369632814375639015249977540163610411821304287055551206017775837158050791015625 : Int) * 166536319541026934071522250159097090656534076655420544176015146780208424333076849491589400049056801 * 3592338399629427739227049 := rfl
  have hBridge15 : (q11EdgeS000G008082E0LogP4 * (q11EdgeS000G008082E0LogY ^ 2)) = N3.frac (6669838834612203847518061287200280639369632814375639015249977540163610411821304287055551206017775837158050791015625) (598254815620187690266272797295619276494489411251069817119124467369559346957237713784600916162734411153861792027741236610249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598254815620187690266272797295619276494489411251069817119124467369559346957237713784600916162734411153861792027741236610249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598254815620187690266272797295619276494489411251069817119124467369559346957237713784600916162734411153861792027741236610249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6669838834612203847518061287200280639369632814375639015249977540163610411821304287055551206017775837158050791015625 : Int) * 598254815620187690266272797295619276494489411251069817119124467369559346957237713784600916162734411153861792027741236610249 = (6669838834612203847518061287200280639369632814375639015249977540163610411821304287055551206017775837158050791015625 : Int) * 598254815620187690266272797295619276494489411251069817119124467369559346957237713784600916162734411153861792027741236610249 := rfl
  have hBridge19 : (q11EdgeS000G008082E0LogP4 * (q11EdgeS000G008082E0LogY ^ 2)) = q11EdgeS000G008082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E0LogY ^ 2) 4 q11EdgeS000G008082E0LogP4 q11EdgeS000G008082E0LogP5 q11EdgeS000G008082E0LogP4_exact hBridge19
theorem q11EdgeS000G008082E0LogP6_exact : (q11EdgeS000G008082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082E0LogP6 := by
  have hBridge1 : q11EdgeS000G008082E0LogP6 = N3.frac (615089634093389450696228547591555605127531641410996821959858183718638678078783602446565815566338290443110542714446728740425433711181640625) (2149133746915623415408160082605876871082006352098036111058937744047668723846929958572795230062234911381389942524111211703324637506110672328131425201) := rfl
  have hBridge2 : q11EdgeS000G008082E0LogP5 = N3.frac (6669838834612203847518061287200280639369632814375639015249977540163610411821304287055551206017775837158050791015625) (598254815620187690266272797295619276494489411251069817119124467369559346957237713784600916162734411153861792027741236610249) := rfl
  have hBridge3 : q11EdgeS000G008082E0LogY = N3.frac (-303676743795) (1895346511757) := rfl
  have hInt4 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303676743795 : Int) * (-303676743795 : Int) * (3592338399629427739227049 : Int) = (92219564721934071002025 : Int) * 1895346511757 * 1895346511757 := rfl
  have hBridge8 : (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) = N3.frac (92219564721934071002025) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E0LogY ^ 2) = (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) := pow_two q11EdgeS000G008082E0LogY
  have hBridge10 : (q11EdgeS000G008082E0LogY ^ 2) = N3.frac (92219564721934071002025) (3592338399629427739227049) := hBridge9.trans hBridge8
  have hInt11 : (598254815620187690266272797295619276494489411251069817119124467369559346957237713784600916162734411153861792027741236610249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2149133746915623415408160082605876871082006352098036111058937744047668723846929958572795230062234911381389942524111211703324637506110672328131425201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6669838834612203847518061287200280639369632814375639015249977540163610411821304287055551206017775837158050791015625 : Int) * (92219564721934071002025 : Int) * (2149133746915623415408160082605876871082006352098036111058937744047668723846929958572795230062234911381389942524111211703324637506110672328131425201 : Int) = (615089634093389450696228547591555605127531641410996821959858183718638678078783602446565815566338290443110542714446728740425433711181640625 : Int) * 598254815620187690266272797295619276494489411251069817119124467369559346957237713784600916162734411153861792027741236610249 * 3592338399629427739227049 := rfl
  have hBridge15 : (q11EdgeS000G008082E0LogP5 * (q11EdgeS000G008082E0LogY ^ 2)) = N3.frac (615089634093389450696228547591555605127531641410996821959858183718638678078783602446565815566338290443110542714446728740425433711181640625) (2149133746915623415408160082605876871082006352098036111058937744047668723846929958572795230062234911381389942524111211703324637506110672328131425201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2149133746915623415408160082605876871082006352098036111058937744047668723846929958572795230062234911381389942524111211703324637506110672328131425201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2149133746915623415408160082605876871082006352098036111058937744047668723846929958572795230062234911381389942524111211703324637506110672328131425201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (615089634093389450696228547591555605127531641410996821959858183718638678078783602446565815566338290443110542714446728740425433711181640625 : Int) * 2149133746915623415408160082605876871082006352098036111058937744047668723846929958572795230062234911381389942524111211703324637506110672328131425201 = (615089634093389450696228547591555605127531641410996821959858183718638678078783602446565815566338290443110542714446728740425433711181640625 : Int) * 2149133746915623415408160082605876871082006352098036111058937744047668723846929958572795230062234911381389942524111211703324637506110672328131425201 := rfl
  have hBridge19 : (q11EdgeS000G008082E0LogP5 * (q11EdgeS000G008082E0LogY ^ 2)) = q11EdgeS000G008082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E0LogY ^ 2) 5 q11EdgeS000G008082E0LogP5 q11EdgeS000G008082E0LogP6 q11EdgeS000G008082E0LogP5_exact hBridge19
def q11EdgeS000G008082E0LogPositive : QI := ⟨((965487696003 : Rat) / 549755813888), ((241371924027 : Rat) / 137438953472)⟩
theorem q11EdgeS000G008082E0LogPositive_exact : logPos q11EdgeS000G008082E0LogArgument q11EdgeS000G008082E0LogK = q11EdgeS000G008082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082E0LogArgument q11EdgeS000G008082E0LogK q11EdgeS000G008082E0LogDown q11EdgeS000G008082E0LogUp q11EdgeS000G008082E0LogY q11EdgeS000G008082E0LogH0 q11EdgeS000G008082E0LogP6 q11EdgeS000G008082E0LogPositive
    q11EdgeS000G008082E0LogDown_exact q11EdgeS000G008082E0LogUp_exact q11EdgeS000G008082E0LogY_exact q11EdgeS000G008082E0LogH0_exact q11EdgeS000G008082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082E0LogDown = N3.frac (795834883981) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082E0LogUp = N3.frac (397917441991) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G008082E0LogY = N3.frac (-303676743795) (1895346511757) := rfl
  have hBridge7 : q11EdgeS000G008082E0LogH0 = N3.frac (46465992216519714464625874026830715623735726628222879685580926397736102101768000232329642030528819038766814339629847639937148) (46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173) := rfl
  have hBridge8 : q11EdgeS000G008082E0LogP6 = N3.frac (615089634093389450696228547591555605127531641410996821959858183718638678078783602446565815566338290443110542714446728740425433711181640625) (2149133746915623415408160082605876871082006352098036111058937744047668723846929958572795230062234911381389942524111211703324637506110672328131425201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795834883981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795834883980 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1895346511757 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1895346511756 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-303676743795 : Int) * 1 < (0 : Int) * 1895346511757 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303676743794 rfl
  have hBridge16 : q11EdgeS000G008082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G008082E0LogY) = N3.frac (303676743795) (1895346511757) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-303676743795) (1895346511757))
  have hInt18 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87310313700421345020857438442222366890753812865856561155262437126535975579942845235273445400976650231018206332338446533049698933100206961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-303676743795 : Int) * (46465992216519714464625874026830715623735726628222879685580926397736102101768000232329642030528819038766814339629847639937148 : Int) * (87310313700421345020857438442222366890753812865856561155262437126535975579942845235273445400976650231018206332338446533049698933100206961 : Int) = (-14110641213516521496040747137373816184305697876066998650435269141424058545980562023082669178888963747599508050964105356888078703098996660 : Int) * 1895346511757 * 46065620802754452150503005391762684290075684666332375918172583987456069715707303961414270544530549658847357986136075218989173 := rfl
  have hBridge22 : (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogH0) = N3.frac (-14110641213516521496040747137373816184305697876066998650435269141424058545980562023082669178888963747599508050964105356888078703098996660) (87310313700421345020857438442222366890753812865856561155262437126535975579942845235273445400976650231018206332338446533049698933100206961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (87310313700421345020857438442222366890753812865856561155262437126535975579942845235273445400976650231018206332338446533049698933100206961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87310313700421345020857438442222366890753812865856561155262437126535975579942845235273445400976650231018206332338446533049698933100206961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14110641213516521496040747137373816184305697876066998650435269141424058545980562023082669178888963747599508050964105356888078703098996660 : Int) * (87310313700421345020857438442222366890753812865856561155262437126535975579942845235273445400976650231018206332338446533049698933100206961 : Int) = (-28221282427033042992081494274747632368611395752133997300870538282848117091961124046165338357777927495199016101928210713776157406197993320 : Int) * 1 * 87310313700421345020857438442222366890753812865856561155262437126535975579942845235273445400976650231018206332338446533049698933100206961 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogH0)) = N3.frac (-28221282427033042992081494274747632368611395752133997300870538282848117091961124046165338357777927495199016101928210713776157406197993320) (87310313700421345020857438442222366890753812865856561155262437126535975579942845235273445400976650231018206332338446533049698933100206961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2149133746915623415408160082605876871082006352098036111058937744047668723846929958572795230062234911381389942524111211703324637506110672328131425201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4073353150515778098198886778960497698233526325737929081585779504618575805671186418994447957455505241306223445809276904968630906056963354569113922856568312588157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303676743795 : Int) * (615089634093389450696228547591555605127531641410996821959858183718638678078783602446565815566338290443110542714446728740425433711181640625 : Int) * (4073353150515778098198886778960497698233526325737929081585779504618575805671186418994447957455505241306223445809276904968630906056963354569113922856568312588157 : Int) = (186788417223538525322234381019725795803809614569523094197863083431659078209108250865412902351344135853190777302758443088882037492412263106785888671875 : Int) * 1895346511757 * 2149133746915623415408160082605876871082006352098036111058937744047668723846929958572795230062234911381389942524111211703324637506110672328131425201 := rfl
  have hBridge32 : ((-q11EdgeS000G008082E0LogY) * q11EdgeS000G008082E0LogP6) = N3.frac (186788417223538525322234381019725795803809614569523094197863083431659078209108250865412902351344135853190777302758443088882037492412263106785888671875) (4073353150515778098198886778960497698233526325737929081585779504618575805671186418994447957455505241306223445809276904968630906056963354569113922856568312588157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1895346511757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-303676743795 : Int) * (-303676743795 : Int) * (3592338399629427739227049 : Int) = (92219564721934071002025 : Int) * 1895346511757 * 1895346511757 := rfl
  have hBridge37 : (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) = N3.frac (92219564721934071002025) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G008082E0LogY ^ 2) = (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogY) := pow_two q11EdgeS000G008082E0LogY
  have hBridge39 : (q11EdgeS000G008082E0LogY ^ 2) = N3.frac (92219564721934071002025) (3592338399629427739227049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3592338399629427739227049 - (92219564721934071002025 : Int) * 1) * (3592338399629427739227049 : Int) = (3500118834907493668225024 : Int) * 1 * 3592338399629427739227049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G008082E0LogY ^ 2)) = N3.frac (3500118834907493668225024) (3592338399629427739227049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4073353150515778098198886778960497698233526325737929081585779504618575805671186418994447957455505241306223445809276904968630906056963354569113922856568312588157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3592338399629427739227049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3968785369669175848012833489470301210771109699979878494179916922471575879141601461253118683244736834077525686482142716279591421002610668795347692900246284664832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3500118834907493668225024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (186788417223538525322234381019725795803809614569523094197863083431659078209108250865412902351344135853190777302758443088882037492412263106785888671875 : Int) * 3592338399629427739227049 * (3968785369669175848012833489470301210771109699979878494179916922471575879141601461253118683244736834077525686482142716279591421002610668795347692900246284664832 : Int) = (186788417223538525322234381019725795803809614569523094197863083431659078209108250865412902351344135853190777302758443088882037492412263106785888671875 : Int) * 4073353150515778098198886778960497698233526325737929081585779504618575805671186418994447957455505241306223445809276904968630906056963354569113922856568312588157 * (3500118834907493668225024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G008082E0LogY) * q11EdgeS000G008082E0LogP6) / ((1 : Rat) - (q11EdgeS000G008082E0LogY ^ 2))) = N3.frac (186788417223538525322234381019725795803809614569523094197863083431659078209108250865412902351344135853190777302758443088882037492412263106785888671875) (3968785369669175848012833489470301210771109699979878494179916922471575879141601461253118683244736834077525686482142716279591421002610668795347692900246284664832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3968785369669175848012833489470301210771109699979878494179916922471575879141601461253118683244736834077525686482142716279591421002610668795347692900246284664832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1984392684834587924006416744735150605385554849989939247089958461235787939570800730626559341622368417038762843241071358139795710501305334397673846450123142332416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (186788417223538525322234381019725795803809614569523094197863083431659078209108250865412902351344135853190777302758443088882037492412263106785888671875 : Int) * (1984392684834587924006416744735150605385554849989939247089958461235787939570800730626559341622368417038762843241071358139795710501305334397673846450123142332416 : Int) = (186788417223538525322234381019725795803809614569523094197863083431659078209108250865412902351344135853190777302758443088882037492412263106785888671875 : Int) * 1 * 3968785369669175848012833489470301210771109699979878494179916922471575879141601461253118683244736834077525686482142716279591421002610668795347692900246284664832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G008082E0LogY) * q11EdgeS000G008082E0LogP6) / ((1 : Rat) - (q11EdgeS000G008082E0LogY ^ 2)))) = N3.frac (186788417223538525322234381019725795803809614569523094197863083431659078209108250865412902351344135853190777302758443088882037492412263106785888671875) (1984392684834587924006416744735150605385554849989939247089958461235787939570800730626559341622368417038762843241071358139795710501305334397673846450123142332416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G008082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G008082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G008082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G008082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((397917441991 : Int) * 1099511627776 - (795834883981 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G008082E0LogUp - q11EdgeS000G008082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795834883981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795834883981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795834883981 : Int) = (1 : Int) * 1099511627776 * (795834883981 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G008082E0LogUp - q11EdgeS000G008082E0LogDown) / q11EdgeS000G008082E0LogDown) = N3.frac (1) (795834883981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (87310313700421345020857438442222366890753812865856561155262437126535975579942845235273445400976650231018206332338446533049698933100206961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1984392684834587924006416744735150605385554849989939247089958461235787939570800730626559341622368417038762843241071358139795710501305334397673846450123142332416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-28221282427033042992081494274747632368611395752133997300870538282848117091961124046165338357777927495199016101928210713776157406197993320 : Int) * 1984392684834587924006416744735150605385554849989939247089958461235787939570800730626559341622368417038762843241071358139795710501305334397673846450123142332416 - (186788417223538525322234381019725795803809614569523094197863083431659078209108250865412902351344135853190777302758443088882037492412263106785888671875 : Int) * 87310313700421345020857438442222366890753812865856561155262437126535975579942845235273445400976650231018206332338446533049698933100206961) * (152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032 : Int) = (-49388921098433817940531854136238933493942212046522987556003401450891466815776644793616582685936892797832407304348200804421434622955967714661213167411810932154215 : Int) * 87310313700421345020857438442222366890753812865856561155262437126535975579942845235273445400976650231018206332338446533049698933100206961 * 1984392684834587924006416744735150605385554849989939247089958461235787939570800730626559341622368417038762843241071358139795710501305334397673846450123142332416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082E0LogY) * q11EdgeS000G008082E0LogP6) / ((1 : Rat) - (q11EdgeS000G008082E0LogY ^ 2))))) = N3.frac (-49388921098433817940531854136238933493942212046522987556003401450891466815776644793616582685936892797832407304348200804421434622955967714661213167411810932154215) (152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G008082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (72859876981860766481635136291793154055923330044377003682101631887033305810428455475924048092328247123710984673291442192442068914699797987280314529733410816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-49388921098433817940531854136238933493942212046522987556003401450891466815776644793616582685936892797832407304348200804421434622955967714661213167411810932154215 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032) * (72859876981860766481635136291793154055923330044377003682101631887033305810428455475924048092328247123710984673291442192442068914699797987280314529733410816000000000000000000000 : Int) = (127957382134468198804257506876666901420901758511772200577454159217517528658606215488172913025230686806429922233928771344287116899273676864239986186737043160517392543748888440941 : Int) * 152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082E0LogY) * q11EdgeS000G008082E0LogP6) / ((1 : Rat) - (q11EdgeS000G008082E0LogY ^ 2))))) + ((q11EdgeS000G008082E0LogK : Rat) * L2.lo)) = N3.frac (127957382134468198804257506876666901420901758511772200577454159217517528658606215488172913025230686806429922233928771344287116899273676864239986186737043160517392543748888440941) (72859876981860766481635136291793154055923330044377003682101631887033305810428455475924048092328247123710984673291442192442068914699797987280314529733410816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (87310313700421345020857438442222366890753812865856561155262437126535975579942845235273445400976650231018206332338446533049698933100206961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1984392684834587924006416744735150605385554849989939247089958461235787939570800730626559341622368417038762843241071358139795710501305334397673846450123142332416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-28221282427033042992081494274747632368611395752133997300870538282848117091961124046165338357777927495199016101928210713776157406197993320 : Int) * 1984392684834587924006416744735150605385554849989939247089958461235787939570800730626559341622368417038762843241071358139795710501305334397673846450123142332416 + (186788417223538525322234381019725795803809614569523094197863083431659078209108250865412902351344135853190777302758443088882037492412263106785888671875 : Int) * 87310313700421345020857438442222366890753812865856561155262437126535975579942845235273445400976650231018206332338446533049698933100206961) * (152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032 : Int) = (-49388921069668401688106921236614838816904439492736306912296844944420551967301146749413912052663305835725410382956821099796634387268133940829724648966784076685465 : Int) * 87310313700421345020857438442222366890753812865856561155262437126535975579942845235273445400976650231018206332338446533049698933100206961 * 1984392684834587924006416744735150605385554849989939247089958461235787939570800730626559341622368417038762843241071358139795710501305334397673846450123142332416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082E0LogY) * q11EdgeS000G008082E0LogP6) / ((1 : Rat) - (q11EdgeS000G008082E0LogY ^ 2))))) = N3.frac (-49388921069668401688106921236614838816904439492736306912296844944420551967301146749413912052663305835725410382956821099796634387268133940829724648966784076685465) (152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795834883981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-49388921069668401688106921236614838816904439492736306912296844944420551967301146749413912052663305835725410382956821099796634387268133940829724648966784076685465 : Int) * 795834883981 + (1 : Int) * 152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032) * (152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032 : Int) = (-49388921069476404277830154302452962267278748228042290486801212066243847380674213896225657765899945132434818987525471830815911834915932704318845170803160884387993 : Int) * 152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032 * 795834883981 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082E0LogY) * q11EdgeS000G008082E0LogP6) / ((1 : Rat) - (q11EdgeS000G008082E0LogY ^ 2))))) + ((q11EdgeS000G008082E0LogUp - q11EdgeS000G008082E0LogDown) / q11EdgeS000G008082E0LogDown)) = N3.frac (-49388921069476404277830154302452962267278748228042290486801212066243847380674213896225657765899945132434818987525471830815911834915932704318845170803160884387993) (152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G008082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (72859876981860766481635136291793154055923330044377003682101631887033305810428455475924048092328247123710984673291442192442068914699797987280314529733410816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-49388921069476404277830154302452962267278748228042290486801212066243847380674213896225657765899945132434818987525471830815911834915932704318845170803160884387993 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032) * (72859876981860766481635136291793154055923330044377003682101631887033305810428455475924048092328247123710984673291442192442068914699797987280314529733410816000000000000000000000 : Int) = (127957382148276169644311110308360341399076419235703759596088122113385494071308876669592472472556299177003120325787394886091181175410419691690099867449958380783775075167678517139 : Int) * 152798236732263270148494089344606596614687723449225322025926801515155671346951656258245069304922368111984738929562494576764269708600510748620886176659481959596032 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082E0LogY) * q11EdgeS000G008082E0LogP6) / ((1 : Rat) - (q11EdgeS000G008082E0LogY ^ 2))))) + ((q11EdgeS000G008082E0LogUp - q11EdgeS000G008082E0LogDown) / q11EdgeS000G008082E0LogDown)) + ((q11EdgeS000G008082E0LogK : Rat) * L2.hi)) = N3.frac (127957382148276169644311110308360341399076419235703759596088122113385494071308876669592472472556299177003120325787394886091181175410419691690099867449958380783775075167678517139) (72859876981860766481635136291793154055923330044377003682101631887033305810428455475924048092328247123710984673291442192442068914699797987280314529733410816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (72859876981860766481635136291793154055923330044377003682101631887033305810428455475924048092328247123710984673291442192442068914699797987280314529733410816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930975392006 : Int) * 72859876981860766481635136291793154055923330044377003682101631887033305810428455475924048092328247123710984673291442192442068914699797987280314529733410816000000000000000000000 ≤ (127957382134468198804257506876666901420901758511772200577454159217517528658606215488172913025230686806429922233928771344287116899273676864239986186737043160517392543748888440941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67260875188915484123015600834118732337713454324285728277725193566685447352466016357131537509550211742917210560919507218288886811523426428050934396605593240505623089669751177216 rfl
  have hInt115 : (127957382134468198804257506876666901420901758511772200577454159217517528658606215488172913025230686806429922233928771344287116899273676864239986186737043160517392543748888440941 : Int) * 1099511627776 < ((1930975392006 : Int)+1) * 72859876981860766481635136291793154055923330044377003682101631887033305810428455475924048092328247123710984673291442192442068914699797987280314529733410816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5599001792945282358619535457674421718209875720091275404376438320347858457962439118792510582778035380793774112371934974153182103176371559229380133127817575494376910330248822783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082E0LogY) * q11EdgeS000G008082E0LogP6) / ((1 : Rat) - (q11EdgeS000G008082E0LogY ^ 2))))) + ((q11EdgeS000G008082E0LogK : Rat) * L2.lo))) = N3.frac (1930975392006) 1099511627776 := root129_rdn_cert (1930975392006 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (72859876981860766481635136291793154055923330044377003682101631887033305810428455475924048092328247123710984673291442192442068914699797987280314529733410816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930975392216 : Int)-1) * 72859876981860766481635136291793154055923330044377003682101631887033305810428455475924048092328247123710984673291442192442068914699797987280314529733410816000000000000000000000 < (127957382148276169644311110308360341399076419235703759596088122113385494071308876669592472472556299177003120325787394886091181175410419691690099867449958380783775075167678517139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21571080610894937736905934473124660456260490045133618271857564470695156042545876222788473677885719024893757554789184905537742611632835603369347663698574147870962522567804452863 rfl
  have hInt119 : (127957382148276169644311110308360341399076419235703759596088122113385494071308876669592472472556299177003120325787394886091181175410419691690099867449958380783775075167678517139 : Int) * 1099511627776 ≤ (1930975392216 : Int) * 72859876981860766481635136291793154055923330044377003682101631887033305810428455475924048092328247123710984673291442192442068914699797987280314529733410816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51288796370965828744729201818668493599662839999243385410244067416338149767882579253135574414442528098817227118502257286904326303066962383910966866034836668129037477432195547136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082E0LogY) * q11EdgeS000G008082E0LogP6) / ((1 : Rat) - (q11EdgeS000G008082E0LogY ^ 2))))) + ((q11EdgeS000G008082E0LogUp - q11EdgeS000G008082E0LogDown) / q11EdgeS000G008082E0LogDown)) + ((q11EdgeS000G008082E0LogK : Rat) * L2.hi))) = N3.frac (1930975392216) 1099511627776 := root129_rup_cert (1930975392216 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G008082E0LogPositive.lo = N3.frac (965487696003) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G008082E0LogPositive.hi = N3.frac (241371924027) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930975392006 : Int) * 549755813888 = (965487696003 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082E0LogY) * q11EdgeS000G008082E0LogP6) / ((1 : Rat) - (q11EdgeS000G008082E0LogY ^ 2))))) + ((q11EdgeS000G008082E0LogK : Rat) * L2.lo))) = q11EdgeS000G008082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930975392216 : Int) * 137438953472 = (241371924027 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G008082E0LogY * q11EdgeS000G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082E0LogY) * q11EdgeS000G008082E0LogP6) / ((1 : Rat) - (q11EdgeS000G008082E0LogY ^ 2))))) + ((q11EdgeS000G008082E0LogUp - q11EdgeS000G008082E0LogDown) / q11EdgeS000G008082E0LogDown)) + ((q11EdgeS000G008082E0LogK : Rat) * L2.hi))) = q11EdgeS000G008082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G008082E0LogValue : QI := ⟨((965487696003 : Rat) / 549755813888), ((241371924027 : Rat) / 137438953472)⟩
theorem q11EdgeS000G008082E0LogValue_exact : logI q11EdgeS000G008082E0LogArgument = q11EdgeS000G008082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082E0LogArgument q11EdgeS000G008082E0LogK q11EdgeS000G008082E0LogPositive q11EdgeS000G008082E0LogValue q11EdgeS000G008082E0LogK_exact q11EdgeS000G008082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082E0LogArgument = N3.frac (144773828249347125081627002084465700380856641) (25002125246348756772881966719283316025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25002125246348756772881966719283316025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002125246348756772881966719283316024999999 rfl
  have hInt7 : (0 : Int) * 25002125246348756772881966719283316025000000 < (144773828249347125081627002084465700380856641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144773828249347125081627002084465700380856640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082E0LogPositive.lo = N3.frac (965487696003) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G008082E0LogPositive.hi = N3.frac (241371924027) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G008082E0LogValue.lo = N3.frac (965487696003) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G008082E0LogValue.hi = N3.frac (241371924027) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (965487696003 : Int) * 549755813888 = (965487696003 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G008082E0LogPositive.lo = q11EdgeS000G008082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (241371924027 : Int) * 137438953472 = (241371924027 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G008082E0LogPositive.hi = q11EdgeS000G008082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082E0AtanMagnitude : Rat := ((255999320839962063407 : Rat) / 1588263850000000000)
def q11EdgeS000G008082E0AtanReduced : Rat := ((1588263850000000000 : Rat) / 255999320839962063407)
def q11EdgeS000G008082E0AtanRatio : Rat := ((1588263850000000000 : Rat) / 255999320839962063407)
def q11EdgeS000G008082E0AtanDown : Rat := ((3410779695 : Rat) / 549755813888)
def q11EdgeS000G008082E0AtanUp : Rat := ((6821559391 : Rat) / 1099511627776)
def q11EdgeS000G008082E0AtanIndex : Nat := 0
theorem q11EdgeS000G008082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082E0AtanArgument = q11EdgeS000G008082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082E0AtanArgument = N3.frac (255999320839962063407) (1588263850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1588263850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588263849999999999 rfl
  have hInt5 : (0 : Int) * 1588263850000000000 ≤ (255999320839962063407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255999320839962063407 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082E0AtanMagnitude = N3.frac (255999320839962063407) (1588263850000000000) := rfl
  have hInt8 : (1588263850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1588263850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (255999320839962063407 : Int) * 1588263850000000000 = (255999320839962063407 : Int) * 1588263850000000000 := rfl
  have hBridge11 : q11EdgeS000G008082E0AtanArgument = q11EdgeS000G008082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082E0AtanMagnitude = q11EdgeS000G008082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G008082E0AtanMagnitude = N3.frac (255999320839962063407) (1588263850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1588263850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588263849999999999 rfl
  have hInt5 : (1 : Int) * 1588263850000000000 < (255999320839962063407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254411056989962063406 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1588263850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (255999320839962063407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (255999320839962063407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1588263850000000000 * (255999320839962063407 : Int) = (1588263850000000000 : Int) * 1 * (255999320839962063407 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082E0AtanMagnitude) = N3.frac (1588263850000000000) (255999320839962063407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082E0AtanReduced = N3.frac (1588263850000000000) (255999320839962063407) := rfl
  have hInt14 : (255999320839962063407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (255999320839962063407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1588263850000000000 : Int) * 255999320839962063407 = (1588263850000000000 : Int) * 255999320839962063407 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082E0AtanMagnitude) = q11EdgeS000G008082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082E0AtanIndex_exact : atIdx q11EdgeS000G008082E0AtanReduced = q11EdgeS000G008082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G008082E0AtanReduced = N3.frac (1588263850000000000) (255999320839962063407) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (255999320839962063407 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255999320839962063406 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1588263850000000000 : Int) * 8 < (1 : Int) * 255999320839962063407 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243293210039962063406 rfl
  have hBridge13 : q11EdgeS000G008082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082E0AtanIndex]
theorem q11EdgeS000G008082E0AtanRatio_exact : (q11EdgeS000G008082E0AtanReduced - (q11EdgeS000G008082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082E0AtanReduced * ((q11EdgeS000G008082E0AtanIndex : Rat) / 4)) = q11EdgeS000G008082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G008082E0AtanReduced = N3.frac (1588263850000000000) (255999320839962063407) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (255999320839962063407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (255999320839962063407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1588263850000000000 : Int) * 1 - (0 : Int) * 255999320839962063407) * (255999320839962063407 : Int) = (1588263850000000000 : Int) * 255999320839962063407 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082E0AtanReduced - ((q11EdgeS000G008082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1588263850000000000) (255999320839962063407) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (255999320839962063407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1588263850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 255999320839962063407 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082E0AtanReduced * ((q11EdgeS000G008082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082E0AtanReduced * ((q11EdgeS000G008082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (255999320839962063407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (255999320839962063407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1588263850000000000 : Int) * 1 * (255999320839962063407 : Int) = (1588263850000000000 : Int) * 255999320839962063407 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082E0AtanReduced - ((q11EdgeS000G008082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082E0AtanReduced * ((q11EdgeS000G008082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1588263850000000000) (255999320839962063407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082E0AtanRatio = N3.frac (1588263850000000000) (255999320839962063407) := rfl
  have hInt35 : (255999320839962063407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (255999320839962063407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1588263850000000000 : Int) * 255999320839962063407 = (1588263850000000000 : Int) * 255999320839962063407 := rfl
  have hBridge38 : ((q11EdgeS000G008082E0AtanReduced - ((q11EdgeS000G008082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082E0AtanReduced * ((q11EdgeS000G008082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082E0AtanDown_exact : rdn q11EdgeS000G008082E0AtanRatio = q11EdgeS000G008082E0AtanDown := by
  have hBridge1 : q11EdgeS000G008082E0AtanRatio = N3.frac (1588263850000000000) (255999320839962063407) := rfl
  have hInt2 : 0 < (255999320839962063407 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6821559390 : Int) * 255999320839962063407 ≤ (1588263850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141810796722203758270 rfl
  have hInt4 : (1588263850000000000 : Int) * 1099511627776 < ((6821559390 : Int)+1) * 255999320839962063407 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114188524117758305136 rfl
  have hBridge5 : (rdn q11EdgeS000G008082E0AtanRatio) = N3.frac (6821559390) 1099511627776 := root129_rdn_cert (6821559390 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082E0AtanDown = N3.frac (3410779695) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6821559390 : Int) * 549755813888 = (3410779695 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082E0AtanRatio) = q11EdgeS000G008082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082E0AtanUp_exact : rup q11EdgeS000G008082E0AtanRatio = q11EdgeS000G008082E0AtanUp := by
  have hBridge1 : q11EdgeS000G008082E0AtanRatio = N3.frac (1588263850000000000) (255999320839962063407) := rfl
  have hInt2 : 0 < (255999320839962063407 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6821559391 : Int)-1) * 255999320839962063407 < (1588263850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141810796722203758269 rfl
  have hInt4 : (1588263850000000000 : Int) * 1099511627776 ≤ (6821559391 : Int) * 255999320839962063407 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114188524117758305137 rfl
  have hBridge5 : (rup q11EdgeS000G008082E0AtanRatio) = N3.frac (6821559391) 1099511627776 := root129_rup_cert (6821559391 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082E0AtanUp = N3.frac (6821559391) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6821559391 : Int) * 1099511627776 = (6821559391 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082E0AtanRatio) = q11EdgeS000G008082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082E0AtanH0 : Rat := ((194170595239288354827866672873818946860658007639101266686408833764333680512052011865716053644862135336755664129593077273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS000G008082E0AtanH1 : Rat := ((642450013297508262804136873557815288420041431635587621887268055658971266694941188933621383912597 : Rat) / (231 * 2 ^ 312))
def q11EdgeS000G008082E0AtanH2 : Rat := ((2125679431293656765221760088969641291445139659907675572432854459366559293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G008082E0AtanH3 : Rat := ((1004752295408323658887559695596427971837949340871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G008082E0AtanH4 : Rat := ((3324441303177079811804759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G008082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082E0AtanP1 : Rat := ((11633418127824293025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G008082E0AtanP2 : Rat := ((135336417336790878967668787341063650625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G008082E0AtanP3 : Rat := ((1574425130800616940229946915002306586557116942666224390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G008082E0AtanP4 : Rat := ((18315945857558030788958001198763948829021727939882664796495497527652062890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G008082E0AtanP5 : Rat := ((213077056567563861751350850899461579707724555133912886810908386922235475236689233426978525390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G008082E0AtanP6 : Rat := ((2478814492496539761044460288074373386636139358026431979283033183313310194234960063260309467325481876163652587890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G008082E0AtanH6_exact : hsum (-q11EdgeS000G008082E0AtanDown ^ 2) 6 0 = q11EdgeS000G008082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G008082E0AtanDown = N3.frac (3410779695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3410779695 : Int) * (3410779695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11633418127824293025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E0AtanDown ^ 2) = (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) := pow_two q11EdgeS000G008082E0AtanDown
  have hBridge8 : (q11EdgeS000G008082E0AtanDown ^ 2) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082E0AtanDown ^ 2)) = N3.frac (-11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082E0AtanH5_exact : hsum (-q11EdgeS000G008082E0AtanDown ^ 2) 5 1 = q11EdgeS000G008082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G008082E0AtanDown = N3.frac (3410779695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3410779695 : Int) * (3410779695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11633418127824293025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E0AtanDown ^ 2) = (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) := pow_two q11EdgeS000G008082E0AtanDown
  have hBridge8 : (q11EdgeS000G008082E0AtanDown ^ 2) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082E0AtanDown ^ 2)) = N3.frac (-11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11633418127824293025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH6)) = q11EdgeS000G008082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082E0AtanDown ^ 2) 5 0 q11EdgeS000G008082E0AtanH6 q11EdgeS000G008082E0AtanH5 q11EdgeS000G008082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_74dc12f5ea9b7afa : q11EdgeS000G008082E0AtanH4 = N3.frac (3324441303177079811804759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E0AtanH4_exact : hsum (-q11EdgeS000G008082E0AtanDown ^ 2) 4 2 = q11EdgeS000G008082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G008082E0AtanDown = N3.frac (3410779695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3410779695 : Int) * (3410779695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11633418127824293025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E0AtanDown ^ 2) = (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) := pow_two q11EdgeS000G008082E0AtanDown
  have hBridge8 : (q11EdgeS000G008082E0AtanDown ^ 2) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082E0AtanDown ^ 2)) = N3.frac (-11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082E0AtanH4 = N3.frac (3324441303177079811804759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_74dc12f5ea9b7afa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11633418127824293025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-11633418127824293025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH5) = N3.frac (-11633418127824293025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-11633418127824293025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324441303177079811804759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH5)) = N3.frac (3324441303177079811804759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324441303177079811804759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324441303177079811804759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH5)) = q11EdgeS000G008082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082E0AtanDown ^ 2) 4 1 q11EdgeS000G008082E0AtanH5 q11EdgeS000G008082E0AtanH4 q11EdgeS000G008082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e78a5ce84fd8806c : q11EdgeS000G008082E0AtanH3 = N3.frac (1004752295408323658887559695596427971837949340871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E0AtanH3_exact : hsum (-q11EdgeS000G008082E0AtanDown ^ 2) 3 3 = q11EdgeS000G008082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G008082E0AtanDown = N3.frac (3410779695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3410779695 : Int) * (3410779695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11633418127824293025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E0AtanDown ^ 2) = (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) := pow_two q11EdgeS000G008082E0AtanDown
  have hBridge8 : (q11EdgeS000G008082E0AtanDown ^ 2) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082E0AtanDown ^ 2)) = N3.frac (-11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082E0AtanH3 = N3.frac (1004752295408323658887559695596427971837949340871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e78a5ce84fd8806c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082E0AtanH4 = N3.frac (3324441303177079811804759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_74dc12f5ea9b7afa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11633418127824293025 : Int) * (3324441303177079811804759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-4297179524585339639089556573800596500611775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH4) = N3.frac (-4297179524585339639089556573800596500611775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-4297179524585339639089556573800596500611775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004752295408323658887559695596427971837949340871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH4)) = N3.frac (1004752295408323658887559695596427971837949340871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004752295408323658887559695596427971837949340871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004752295408323658887559695596427971837949340871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH4)) = q11EdgeS000G008082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082E0AtanDown ^ 2) 3 2 q11EdgeS000G008082E0AtanH4 q11EdgeS000G008082E0AtanH3 q11EdgeS000G008082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c2f1de032d78e1f1 : q11EdgeS000G008082E0AtanH2 = N3.frac (2125679431293656765221760088969641291445139659907675572432854459366559293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E0AtanH2_exact : hsum (-q11EdgeS000G008082E0AtanDown ^ 2) 2 4 = q11EdgeS000G008082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G008082E0AtanDown = N3.frac (3410779695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3410779695 : Int) * (3410779695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11633418127824293025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E0AtanDown ^ 2) = (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) := pow_two q11EdgeS000G008082E0AtanDown
  have hBridge8 : (q11EdgeS000G008082E0AtanDown ^ 2) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082E0AtanDown ^ 2)) = N3.frac (-11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082E0AtanH2 = N3.frac (2125679431293656765221760088969641291445139659907675572432854459366559293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c2f1de032d78e1f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082E0AtanH3 = N3.frac (1004752295408323658887559695596427971837949340871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e78a5ce84fd8806c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11633418127824293025 : Int) * (1004752295408323658887559695596427971837949340871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-11688703567376261628943322336509581960380704160697311440600312724775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH3) = N3.frac (-11688703567376261628943322336509581960380704160697311440600312724775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-11688703567376261628943322336509581960380704160697311440600312724775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125679431293656765221760088969641291445139659907675572432854459366559293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH3)) = N3.frac (2125679431293656765221760088969641291445139659907675572432854459366559293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125679431293656765221760088969641291445139659907675572432854459366559293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125679431293656765221760088969641291445139659907675572432854459366559293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH3)) = q11EdgeS000G008082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082E0AtanDown ^ 2) 2 3 q11EdgeS000G008082E0AtanH3 q11EdgeS000G008082E0AtanH2 q11EdgeS000G008082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_70ee121b349b0c24 : q11EdgeS000G008082E0AtanH1 = N3.frac (642450013297508262804136873557815288420041431635587621887268055658971266694941188933621383912597) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E0AtanH1_exact : hsum (-q11EdgeS000G008082E0AtanDown ^ 2) 1 5 = q11EdgeS000G008082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G008082E0AtanDown = N3.frac (3410779695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3410779695 : Int) * (3410779695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11633418127824293025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E0AtanDown ^ 2) = (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) := pow_two q11EdgeS000G008082E0AtanDown
  have hBridge8 : (q11EdgeS000G008082E0AtanDown ^ 2) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082E0AtanDown ^ 2)) = N3.frac (-11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082E0AtanH1 = N3.frac (642450013297508262804136873557815288420041431635587621887268055658971266694941188933621383912597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_70ee121b349b0c24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082E0AtanH2 = N3.frac (2125679431293656765221760088969641291445139659907675572432854459366559293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c2f1de032d78e1f1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11633418127824293025 : Int) * (2125679431293656765221760088969641291445139659907675572432854459366559293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-4945783525990972080249666998436183434429326499781357788517647935253400005700500990893766265 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH2) = N3.frac (-4945783525990972080249666998436183434429326499781357788517647935253400005700500990893766265) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-4945783525990972080249666998436183434429326499781357788517647935253400005700500990893766265 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (642450013297508262804136873557815288420041431635587621887268055658971266694941188933621383912597 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH2)) = N3.frac (642450013297508262804136873557815288420041431635587621887268055658971266694941188933621383912597) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (642450013297508262804136873557815288420041431635587621887268055658971266694941188933621383912597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (642450013297508262804136873557815288420041431635587621887268055658971266694941188933621383912597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH2)) = q11EdgeS000G008082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082E0AtanDown ^ 2) 1 4 q11EdgeS000G008082E0AtanH2 q11EdgeS000G008082E0AtanH1 q11EdgeS000G008082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c6f3e4a57b5c9703 : q11EdgeS000G008082E0AtanH0 = N3.frac (194170595239288354827866672873818946860658007639101266686408833764333680512052011865716053644862135336755664129593077273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E0AtanH0_exact : hsum (-q11EdgeS000G008082E0AtanDown ^ 2) 0 6 = q11EdgeS000G008082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G008082E0AtanDown = N3.frac (3410779695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3410779695 : Int) * (3410779695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11633418127824293025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082E0AtanDown ^ 2) = (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) := pow_two q11EdgeS000G008082E0AtanDown
  have hBridge8 : (q11EdgeS000G008082E0AtanDown ^ 2) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082E0AtanDown ^ 2)) = N3.frac (-11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082E0AtanH0 = N3.frac (194170595239288354827866672873818946860658007639101266686408833764333680512052011865716053644862135336755664129593077273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c6f3e4a57b5c9703
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082E0AtanH1 = N3.frac (642450013297508262804136873557815288420041431635587621887268055658971266694941188933621383912597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_70ee121b349b0c24
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11633418127824293025 : Int) * (642450013297508262804136873557815288420041431635587621887268055658971266694941188933621383912597 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-2491296543638730244436739688781970774947485752454493240356131789236377886242027333450459210728941139398606638911975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH1) = N3.frac (-2491296543638730244436739688781970774947485752454493240356131789236377886242027333450459210728941139398606638911975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-2491296543638730244436739688781970774947485752454493240356131789236377886242027333450459210728941139398606638911975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194170595239288354827866672873818946860658007639101266686408833764333680512052011865716053644862135336755664129593077273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH1)) = N3.frac (194170595239288354827866672873818946860658007639101266686408833764333680512052011865716053644862135336755664129593077273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194170595239288354827866672873818946860658007639101266686408833764333680512052011865716053644862135336755664129593077273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194170595239288354827866672873818946860658007639101266686408833764333680512052011865716053644862135336755664129593077273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082E0AtanDown ^ 2)) * q11EdgeS000G008082E0AtanH1)) = q11EdgeS000G008082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082E0AtanDown ^ 2) 0 5 q11EdgeS000G008082E0AtanH1 q11EdgeS000G008082E0AtanH0 q11EdgeS000G008082E0AtanH1_exact hBridge33
theorem q11EdgeS000G008082E0AtanP0_exact : (q11EdgeS000G008082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G008082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7c2ba2dc1cf08192 : q11EdgeS000G008082E0AtanP1 = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E0AtanP1_exact : (q11EdgeS000G008082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G008082E0AtanP1 = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7c2ba2dc1cf08192
  have hBridge2 : q11EdgeS000G008082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082E0AtanDown = N3.frac (3410779695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3410779695 : Int) * (3410779695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11633418127824293025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E0AtanDown ^ 2) = (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) := pow_two q11EdgeS000G008082E0AtanDown
  have hBridge10 : (q11EdgeS000G008082E0AtanDown ^ 2) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11633418127824293025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11633418127824293025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082E0AtanP0 * (q11EdgeS000G008082E0AtanDown ^ 2)) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11633418127824293025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (11633418127824293025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082E0AtanP0 * (q11EdgeS000G008082E0AtanDown ^ 2)) = q11EdgeS000G008082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E0AtanDown ^ 2) 0 q11EdgeS000G008082E0AtanP0 q11EdgeS000G008082E0AtanP1 q11EdgeS000G008082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_73612d08ac44b230 : q11EdgeS000G008082E0AtanP2 = N3.frac (135336417336790878967668787341063650625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E0AtanP2_exact : (q11EdgeS000G008082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G008082E0AtanP2 = N3.frac (135336417336790878967668787341063650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_73612d08ac44b230
  have hBridge2 : q11EdgeS000G008082E0AtanP1 = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7c2ba2dc1cf08192
  have hBridge3 : q11EdgeS000G008082E0AtanDown = N3.frac (3410779695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3410779695 : Int) * (3410779695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11633418127824293025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E0AtanDown ^ 2) = (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) := pow_two q11EdgeS000G008082E0AtanDown
  have hBridge10 : (q11EdgeS000G008082E0AtanDown ^ 2) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11633418127824293025 : Int) * (11633418127824293025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (135336417336790878967668787341063650625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082E0AtanP1 * (q11EdgeS000G008082E0AtanDown ^ 2)) = N3.frac (135336417336790878967668787341063650625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135336417336790878967668787341063650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (135336417336790878967668787341063650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082E0AtanP1 * (q11EdgeS000G008082E0AtanDown ^ 2)) = q11EdgeS000G008082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E0AtanDown ^ 2) 1 q11EdgeS000G008082E0AtanP1 q11EdgeS000G008082E0AtanP2 q11EdgeS000G008082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e8c9b57549d2d520 : q11EdgeS000G008082E0AtanP3 = N3.frac (1574425130800616940229946915002306586557116942666224390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E0AtanP3_exact : (q11EdgeS000G008082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G008082E0AtanP3 = N3.frac (1574425130800616940229946915002306586557116942666224390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e8c9b57549d2d520
  have hBridge2 : q11EdgeS000G008082E0AtanP2 = N3.frac (135336417336790878967668787341063650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_73612d08ac44b230
  have hBridge3 : q11EdgeS000G008082E0AtanDown = N3.frac (3410779695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3410779695 : Int) * (3410779695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11633418127824293025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E0AtanDown ^ 2) = (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) := pow_two q11EdgeS000G008082E0AtanDown
  have hBridge10 : (q11EdgeS000G008082E0AtanDown ^ 2) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135336417336790878967668787341063650625 : Int) * (11633418127824293025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1574425130800616940229946915002306586557116942666224390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082E0AtanP2 * (q11EdgeS000G008082E0AtanDown ^ 2)) = N3.frac (1574425130800616940229946915002306586557116942666224390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1574425130800616940229946915002306586557116942666224390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1574425130800616940229946915002306586557116942666224390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082E0AtanP2 * (q11EdgeS000G008082E0AtanDown ^ 2)) = q11EdgeS000G008082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E0AtanDown ^ 2) 2 q11EdgeS000G008082E0AtanP2 q11EdgeS000G008082E0AtanP3 q11EdgeS000G008082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_977888c0ac341839 : q11EdgeS000G008082E0AtanP4 = N3.frac (18315945857558030788958001198763948829021727939882664796495497527652062890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E0AtanP4_exact : (q11EdgeS000G008082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G008082E0AtanP4 = N3.frac (18315945857558030788958001198763948829021727939882664796495497527652062890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_977888c0ac341839
  have hBridge2 : q11EdgeS000G008082E0AtanP3 = N3.frac (1574425130800616940229946915002306586557116942666224390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e8c9b57549d2d520
  have hBridge3 : q11EdgeS000G008082E0AtanDown = N3.frac (3410779695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3410779695 : Int) * (3410779695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11633418127824293025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E0AtanDown ^ 2) = (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) := pow_two q11EdgeS000G008082E0AtanDown
  have hBridge10 : (q11EdgeS000G008082E0AtanDown ^ 2) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1574425130800616940229946915002306586557116942666224390625 : Int) * (11633418127824293025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (18315945857558030788958001198763948829021727939882664796495497527652062890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082E0AtanP3 * (q11EdgeS000G008082E0AtanDown ^ 2)) = N3.frac (18315945857558030788958001198763948829021727939882664796495497527652062890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18315945857558030788958001198763948829021727939882664796495497527652062890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (18315945857558030788958001198763948829021727939882664796495497527652062890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082E0AtanP3 * (q11EdgeS000G008082E0AtanDown ^ 2)) = q11EdgeS000G008082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E0AtanDown ^ 2) 3 q11EdgeS000G008082E0AtanP3 q11EdgeS000G008082E0AtanP4 q11EdgeS000G008082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ce9949bd13d4dfe6 : q11EdgeS000G008082E0AtanP5 = N3.frac (213077056567563861751350850899461579707724555133912886810908386922235475236689233426978525390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E0AtanP5_exact : (q11EdgeS000G008082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G008082E0AtanP5 = N3.frac (213077056567563861751350850899461579707724555133912886810908386922235475236689233426978525390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ce9949bd13d4dfe6
  have hBridge2 : q11EdgeS000G008082E0AtanP4 = N3.frac (18315945857558030788958001198763948829021727939882664796495497527652062890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_977888c0ac341839
  have hBridge3 : q11EdgeS000G008082E0AtanDown = N3.frac (3410779695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3410779695 : Int) * (3410779695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11633418127824293025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E0AtanDown ^ 2) = (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) := pow_two q11EdgeS000G008082E0AtanDown
  have hBridge10 : (q11EdgeS000G008082E0AtanDown ^ 2) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18315945857558030788958001198763948829021727939882664796495497527652062890625 : Int) * (11633418127824293025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (213077056567563861751350850899461579707724555133912886810908386922235475236689233426978525390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082E0AtanP4 * (q11EdgeS000G008082E0AtanDown ^ 2)) = N3.frac (213077056567563861751350850899461579707724555133912886810908386922235475236689233426978525390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213077056567563861751350850899461579707724555133912886810908386922235475236689233426978525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (213077056567563861751350850899461579707724555133912886810908386922235475236689233426978525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082E0AtanP4 * (q11EdgeS000G008082E0AtanDown ^ 2)) = q11EdgeS000G008082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E0AtanDown ^ 2) 4 q11EdgeS000G008082E0AtanP4 q11EdgeS000G008082E0AtanP5 q11EdgeS000G008082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_32d41e1c30e11d2e : q11EdgeS000G008082E0AtanP6 = N3.frac (2478814492496539761044460288074373386636139358026431979283033183313310194234960063260309467325481876163652587890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E0AtanP6_exact : (q11EdgeS000G008082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G008082E0AtanP6 = N3.frac (2478814492496539761044460288074373386636139358026431979283033183313310194234960063260309467325481876163652587890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_32d41e1c30e11d2e
  have hBridge2 : q11EdgeS000G008082E0AtanP5 = N3.frac (213077056567563861751350850899461579707724555133912886810908386922235475236689233426978525390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ce9949bd13d4dfe6
  have hBridge3 : q11EdgeS000G008082E0AtanDown = N3.frac (3410779695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3410779695 : Int) * (3410779695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11633418127824293025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082E0AtanDown ^ 2) = (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanDown) := pow_two q11EdgeS000G008082E0AtanDown
  have hBridge10 : (q11EdgeS000G008082E0AtanDown ^ 2) = N3.frac (11633418127824293025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213077056567563861751350850899461579707724555133912886810908386922235475236689233426978525390625 : Int) * (11633418127824293025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2478814492496539761044460288074373386636139358026431979283033183313310194234960063260309467325481876163652587890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082E0AtanP5 * (q11EdgeS000G008082E0AtanDown ^ 2)) = N3.frac (2478814492496539761044460288074373386636139358026431979283033183313310194234960063260309467325481876163652587890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2478814492496539761044460288074373386636139358026431979283033183313310194234960063260309467325481876163652587890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2478814492496539761044460288074373386636139358026431979283033183313310194234960063260309467325481876163652587890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082E0AtanP5 * (q11EdgeS000G008082E0AtanDown ^ 2)) = q11EdgeS000G008082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082E0AtanDown ^ 2) 5 q11EdgeS000G008082E0AtanP5 q11EdgeS000G008082E0AtanP6 q11EdgeS000G008082E0AtanP5_exact hBridge19
def q11EdgeS000G008082E0AtanSeries : QI := ⟨((2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045 : Rat) / (1001 * 2 ^ 507)), ((2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS000G008082E0AtanShifted : QI := ⟨((2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045 : Rat) / (1001 * 2 ^ 507)), ((2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS000G008082E0AtanPositive : QI := ⟨((62581091874742769654421895472504423270364779166400948326865370304109902406978919878730370401258398868585170257838865000728947314666152349336792815477973442011220078483469 : Rat) / (95462799072265625 * 2 ^ 507)), ((62581091874779147932772882296628031174172646294459634984246494267209674555821766156946076671460179215692631333591875997731907619150658485720441202268400907088208717162483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G008082E0AtanValue : QI := ⟨((860143677155 : Rat) / 549755813888), ((215035919289 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_7565e8014a22979a : q11EdgeS000G008082E0AtanSeries.lo = N3.frac (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8dcec2a7ddad411 : q11EdgeS000G008082E0AtanSeries.hi = N3.frac (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E0AtanSeries_exact : atser q11EdgeS000G008082E0AtanRatio = q11EdgeS000G008082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082E0AtanRatio q11EdgeS000G008082E0AtanDown q11EdgeS000G008082E0AtanUp q11EdgeS000G008082E0AtanH0 q11EdgeS000G008082E0AtanP6 q11EdgeS000G008082E0AtanSeries
    q11EdgeS000G008082E0AtanDown_exact q11EdgeS000G008082E0AtanUp_exact q11EdgeS000G008082E0AtanH0_exact q11EdgeS000G008082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082E0AtanDown = N3.frac (3410779695) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G008082E0AtanUp = N3.frac (6821559391) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G008082E0AtanH0 = N3.frac (194170595239288354827866672873818946860658007639101266686408833764333680512052011865716053644862135336755664129593077273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c6f3e4a57b5c9703
  have hBridge7 : q11EdgeS000G008082E0AtanP6 = N3.frac (2478814492496539761044460288074373386636139358026431979283033183313310194234960063260309467325481876163652587890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_32d41e1c30e11d2e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3410779695 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3410779695 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (3410779695 : Int) * (194170595239288354827866672873818946860658007639101266686408833764333680512052011865716053644862135336755664129593077273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (662273123608228386896842868005228961058616326794601488462783182672019732695124204855483382407426512280948206389455916575314371735 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanH0) = N3.frac (662273123608228386896842868005228961058616326794601488462783182672019732695124204855483382407426512280948206389455916575314371735) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3410779695 : Int) * (2478814492496539761044460288074373386636139358026431979283033183313310194234960063260309467325481876163652587890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8454690138678927674730597142797923396986928475546889468237230239656251233733107842904179030570019539309490743811546630859375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanP6) = N3.frac (8454690138678927674730597142797923396986928475546889468237230239656251233733107842904179030570019539309490743811546630859375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8454690138678927674730597142797923396986928475546889468237230239656251233733107842904179030570019539309490743811546630859375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8454690138678927674730597142797923396986928475546889468237230239656251233733107842904179030570019539309490743811546630859375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanP6) / (13 : Rat)) = N3.frac (8454690138678927674730597142797923396986928475546889468237230239656251233733107842904179030570019539309490743811546630859375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((662273123608228386896842868005228961058616326794601488462783182672019732695124204855483382407426512280948206389455916575314371735 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8454690138678927674730597142797923396986928475546889468237230239656251233733107842904179030570019539309490743811546630859375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanH0) - ((q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanP6) / (13 : Rat))) = N3.frac (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((662273123608228386896842868005228961058616326794601488462783182672019732695124204855483382407426512280948206389455916575314371735 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8454690138678927674730597142797923396986928475546889468237230239656251233733107842904179030570019539309490743811546630859375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (2602077005992158893775594326714485218950881585865882817262460661530942438324445514284872428280038137492958322280604722303008213086979204567967986235261795 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanH0) + ((q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanP6) / (13 : Rat))) = N3.frac (2602077005992158893775594326714485218950881585865882817262460661530942438324445514284872428280038137492958322280604722303008213086979204567967986235261795) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6821559391 : Int) * 549755813888 - (3410779695 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G008082E0AtanUp - q11EdgeS000G008082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((2602077005992158893775594326714485218950881585865882817262460661530942438324445514284872428280038137492958322280604722303008213086979204567967986235261795 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanH0) + ((q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G008082E0AtanUp - q11EdgeS000G008082E0AtanDown)) = N3.frac (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082E0AtanSeries.lo = N3.frac (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7565e8014a22979a
  have hBridge52 : q11EdgeS000G008082E0AtanSeries.hi = N3.frac (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8dcec2a7ddad411
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanH0) - ((q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanP6) / (13 : Rat))) = q11EdgeS000G008082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanH0) + ((q11EdgeS000G008082E0AtanDown * q11EdgeS000G008082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G008082E0AtanUp - q11EdgeS000G008082E0AtanDown)) = q11EdgeS000G008082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_334c5fd596c88084 : q11EdgeS000G008082E0AtanShifted.lo = N3.frac (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af5def95841feeb3 : q11EdgeS000G008082E0AtanShifted.hi = N3.frac (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E0AtanShifted_exact : atanS q11EdgeS000G008082E0AtanReduced = q11EdgeS000G008082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082E0AtanReduced q11EdgeS000G008082E0AtanRatio q11EdgeS000G008082E0AtanIndex q11EdgeS000G008082E0AtanSeries q11EdgeS000G008082E0AtanShifted
    q11EdgeS000G008082E0AtanIndex_exact q11EdgeS000G008082E0AtanRatio_exact q11EdgeS000G008082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082E0AtanSeries.lo = N3.frac (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7565e8014a22979a
  have hBridge5 : q11EdgeS000G008082E0AtanSeries.hi = N3.frac (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8dcec2a7ddad411
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082E0AtanSeries.lo) = N3.frac (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082E0AtanSeries.hi) = N3.frac (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082E0AtanShifted.lo = N3.frac (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_334c5fd596c88084
  have hBridge17 : q11EdgeS000G008082E0AtanShifted.hi = N3.frac (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af5def95841feeb3
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082E0AtanSeries.lo) = q11EdgeS000G008082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082E0AtanSeries.hi) = q11EdgeS000G008082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_41cc60d4e186cef7 : q11EdgeS000G008082E0AtanPositive.lo = N3.frac (62581091874742769654421895472504423270364779166400948326865370304109902406978919878730370401258398868585170257838865000728947314666152349336792815477973442011220078483469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ba9ceca44d8e40d : q11EdgeS000G008082E0AtanPositive.hi = N3.frac (62581091874779147932772882296628031174172646294459634984246494267209674555821766156946076671460179215692631333591875997731907619150658485720441202268400907088208717162483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082E0AtanPositive_exact : atanP q11EdgeS000G008082E0AtanMagnitude = q11EdgeS000G008082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082E0AtanMagnitude q11EdgeS000G008082E0AtanReduced q11EdgeS000G008082E0AtanShifted q11EdgeS000G008082E0AtanPositive
    q11EdgeS000G008082E0AtanReduced_exact q11EdgeS000G008082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082E0AtanMagnitude = N3.frac (255999320839962063407) (1588263850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1588263850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588263849999999999 rfl
  have hInt7 : (1 : Int) * 1588263850000000000 < (255999320839962063407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254411056989962063406 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082E0AtanShifted.lo = N3.frac (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_334c5fd596c88084
  have hBridge24 : q11EdgeS000G008082E0AtanShifted.hi = N3.frac (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af5def95841feeb3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (2602077006373612787680172967292241423421457693294391940896205305330993233806012544382355995875305033143172612213586504291842201065292610775849770120954723 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62581091874742769654421895472504423270364779166400948326865370304109902406978919878730370401258398868585170257838865000728947314666152349336792815477973442011220078483469 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082E0AtanShifted.hi) = N3.frac (62581091874742769654421895472504423270364779166400948326865370304109902406978919878730370401258398868585170257838865000728947314666152349336792815477973442011220078483469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (2602077005992158893775594325412462937594326723957370857271580458394955453090224536176338971372975447498059714473361151595225204033317630020989805082918045 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62581091874779147932772882296628031174172646294459634984246494267209674555821766156946076671460179215692631333591875997731907619150658485720441202268400907088208717162483 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082E0AtanShifted.lo) = N3.frac (62581091874779147932772882296628031174172646294459634984246494267209674555821766156946076671460179215692631333591875997731907619150658485720441202268400907088208717162483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082E0AtanPositive.lo = N3.frac (62581091874742769654421895472504423270364779166400948326865370304109902406978919878730370401258398868585170257838865000728947314666152349336792815477973442011220078483469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_41cc60d4e186cef7
  have hBridge46 : q11EdgeS000G008082E0AtanPositive.hi = N3.frac (62581091874779147932772882296628031174172646294459634984246494267209674555821766156946076671460179215692631333591875997731907619150658485720441202268400907088208717162483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ba9ceca44d8e40d
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62581091874742769654421895472504423270364779166400948326865370304109902406978919878730370401258398868585170257838865000728947314666152349336792815477973442011220078483469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62581091874742769654421895472504423270364779166400948326865370304109902406978919878730370401258398868585170257838865000728947314666152349336792815477973442011220078483469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082E0AtanShifted.hi) = q11EdgeS000G008082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62581091874779147932772882296628031174172646294459634984246494267209674555821766156946076671460179215692631333591875997731907619150658485720441202268400907088208717162483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62581091874779147932772882296628031174172646294459634984246494267209674555821766156946076671460179215692631333591875997731907619150658485720441202268400907088208717162483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082E0AtanShifted.lo) = q11EdgeS000G008082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082E0AtanValue_exact : atanI q11EdgeS000G008082E0AtanArgument = q11EdgeS000G008082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082E0AtanArgument q11EdgeS000G008082E0AtanMagnitude q11EdgeS000G008082E0AtanPositive q11EdgeS000G008082E0AtanValue
    q11EdgeS000G008082E0AtanMagnitude_exact q11EdgeS000G008082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082E0AtanArgument = N3.frac (255999320839962063407) (1588263850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1588263850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588263849999999999 rfl
  have hInt7 : (0 : Int) * 1588263850000000000 ≤ (255999320839962063407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255999320839962063407 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082E0AtanPositive.lo = N3.frac (62581091874742769654421895472504423270364779166400948326865370304109902406978919878730370401258398868585170257838865000728947314666152349336792815477973442011220078483469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_41cc60d4e186cef7
  have hBridge10 : q11EdgeS000G008082E0AtanPositive.hi = N3.frac (62581091874779147932772882296628031174172646294459634984246494267209674555821766156946076671460179215692631333591875997731907619150658485720441202268400907088208717162483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ba9ceca44d8e40d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1720287354310 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62581091874742769654421895472504423270364779166400948326865370304109902406978919878730370401258398868585170257838865000728947314666152349336792815477973442011220078483469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15489474149094926046274808632772030972731453025980012814936486306552848888263547789275877279388185220719672455274312276112288107188984231126118621886131749133473697234944 rfl
  have hInt13 : (62581091874742769654421895472504423270364779166400948326865370304109902406978919878730370401258398868585170257838865000728947314666152349336792815477973442011220078483469 : Int) * 1099511627776 < ((1720287354310 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24508865676393819215971320353121850269564185256357729546791719985735114126886345148201580757943724707356958047798046501722507715594600710846316145166668250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G008082E0AtanPositive.lo) = N3.frac (1720287354310) 1099511627776 := root129_rdn_cert (1720287354310 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1720287354312 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62581091874779147932772882296628031174172646294459634984246494267209674555821766156946076671460179215692631333591875997731907619150658485720441202268400907088208717162483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15489474368988124832105430592645364456964624257494284337478914083172152047008224850847612663387095888396208200155495372749426871051295078733042156490503023354471207927807 rfl
  have hInt17 : (62581091874779147932772882296628031174172646294459634984246494267209674555821766156946076671460179215692631333591875997731907619150658485720441202268400907088208717162483 : Int) * 1099511627776 ≤ (1720287354312 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24508865456500620430140698393248516785331014024843458024249292209115810968141668086629845373944814039680422302916863405085368951732289863239392610562296976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G008082E0AtanPositive.hi) = N3.frac (1720287354312) 1099511627776 := root129_rup_cert (1720287354312 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082E0AtanValue.lo = N3.frac (860143677155) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G008082E0AtanValue.hi = N3.frac (215035919289) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720287354310 : Int) * 549755813888 = (860143677155 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082E0AtanPositive.lo) = q11EdgeS000G008082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720287354312 : Int) * 137438953472 = (215035919289 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082E0AtanPositive.hi) = q11EdgeS000G008082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082E0 : EV := ⟨⟨((-148409188893 : Rat) / 549755813888), ((-74204594383 : Rat) / 274877906944)⟩, ⟨((965487696003 : Rat) / 1099511627776), ((241371924027 : Rat) / 274877906944)⟩, ⟨((860143677155 : Rat) / 549755813888), ((215035919289 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G008082E0AtU_exact : edge q11EdgeS000G008082E0U q11EdgeS000G008082Y = q11EdgeS000G008082E0 := by
  refine q11Edge082_exact q11EdgeS000G008082E0U q11EdgeS000G008082Y q11EdgeS000G008082E0LogArgument q11EdgeS000G008082E0AtanArgument q11EdgeS000G008082E0LogValue q11EdgeS000G008082E0AtanValue q11EdgeS000G008082E0
    q11EdgeS000G008082E0LogArgument_exact q11EdgeS000G008082E0AtanArgument_exact q11EdgeS000G008082E0LogValue_exact q11EdgeS000G008082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082E0U = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge5 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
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
  have hInt17 : 0 < (5000212520118395605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000212520118395604999 rfl
  have hInt18 : (0 : Int) * 5000212520118395605000 ≤ (12031968079478216980129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031968079478216980129 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082E0LogValue.lo = N3.frac (965487696003) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G008082E0LogValue.hi = N3.frac (241371924027) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (965487696003 : Int) * (1099511627776 : Int) = (965487696003 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E0LogValue.lo) = N3.frac (965487696003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (241371924027 : Int) * (274877906944 : Int) = (241371924027 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E0LogValue.hi) = N3.frac (241371924027) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082E0AtanValue.lo = N3.frac (860143677155) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G008082E0AtanValue.hi = N3.frac (215035919289) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((965487696003 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134023931773 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E0LogValue.lo) - (1 : Rat)) = N3.frac (-134023931773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031968079478216980129 : Int) * (-134023931773 : Int) * (5497791807221312299895074324480000 : Int) = (-1612571668978902393984499192738717 : Int) * 5000212520118395605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1612571668978902393984499192738717) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (860143677155 : Int) * (4295149849391650234293026816 : Int) = (100325547010740305151953125 : Int) * 1000042504023679121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082E0AtanValue.lo) = N3.frac (100325547010740305151953125) (4295149849391650234293026816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1612571668978902393984499192738717 : Int) * 4295149849391650234293026816 + (100325547010740305151953125 : Int) * 5497791807221312299895074324480000) * (5497791807221312299895074324480000 : Int) = (-1484154968805154803389999192738717 : Int) * 5497791807221312299895074324480000 * 4295149849391650234293026816 := rfl
  have hBridge57 : ((q11EdgeS000G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082E0AtanValue.lo)) = N3.frac (-1484154968805154803389999192738717) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((241371924027 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-33505982917 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E0LogValue.hi) - (1 : Rat)) = N3.frac (-33505982917) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374447951805328074973768581120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031968079478216980129 : Int) * (-33505982917 : Int) * (1374447951805328074973768581120000 : Int) = (-403142916928886436409821602456293 : Int) * 5000212520118395605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E0LogValue.hi) - (1 : Rat))) = N3.frac (-403142916928886436409821602456293) (1374447951805328074973768581120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073787462347912558573256704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (215035919289 : Int) * (1073787462347912558573256704 : Int) = (25081386752714235819609375 : Int) * 1000042504023679121 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082E0AtanValue.hi) = N3.frac (25081386752714235819609375) (1073787462347912558573256704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374447951805328074973768581120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073787462347912558573256704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374447951805328074973768581120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-403142916928886436409821602456293 : Int) * 1073787462347912558573256704 + (25081386752714235819609375 : Int) * 1374447951805328074973768581120000) * (1374447951805328074973768581120000 : Int) = (-371038741885412214560721602456293 : Int) * 1374447951805328074973768581120000 * 1073787462347912558573256704 := rfl
  have hBridge77 : ((q11EdgeS000G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082E0AtanValue.hi)) = N3.frac (-371038741885412214560721602456293) (1374447951805328074973768581120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497791807221312299895074324480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-296818377786 : Int) * 5497791807221312299895074324480000 ≤ (-1484154968805154803389999192738717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1796897485941443636580699873476608 rfl
  have hInt80 : (-1484154968805154803389999192738717 : Int) * 1099511627776 < ((-296818377786 : Int)+1) * 5497791807221312299895074324480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3700894321279868663314374451003391 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082E0AtanValue.lo))) = N3.frac (-296818377786) 1099511627776 := root129_rdn_cert (-296818377786 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374447951805328074973768581120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-296818377532 : Int)-1) * 1374447951805328074973768581120000 < (-371038741885412214560721602456293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23762178076193872764019652165631 rfl
  have hInt84 : (-371038741885412214560721602456293 : Int) * 1099511627776 ≤ (-296818377532 : Int) * 1374447951805328074973768581120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1350685773729134202209748928954368 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082E0AtanValue.hi))) = N3.frac (-296818377532) 1099511627776 := root129_rup_cert (-296818377532 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082E0.g.lo = N3.frac (-148409188893) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-296818377786 : Int) * 549755813888 = (-148409188893 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082E0AtanValue.lo))) = q11EdgeS000G008082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082E0.g.hi = N3.frac (-74204594383) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-296818377532 : Int) * 274877906944 = (-74204594383 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082E0AtanValue.hi))) = q11EdgeS000G008082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082E0.l.lo = N3.frac (965487696003) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (965487696003 : Int) * 1099511627776 = (965487696003 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E0LogValue.lo) = q11EdgeS000G008082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082E0.l.hi = N3.frac (241371924027) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (241371924027 : Int) * 274877906944 = (241371924027 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082E0LogValue.hi) = q11EdgeS000G008082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082E0.a.lo = N3.frac (860143677155) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (860143677155 : Int) * 549755813888 = (860143677155 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G008082E0AtanValue.lo = q11EdgeS000G008082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082E0.a.hi = N3.frac (215035919289) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (215035919289 : Int) * 137438953472 = (215035919289 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G008082E0AtanValue.hi = q11EdgeS000G008082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082E0_exact : edge (q11EdgeS000G008082X) q11EdgeS000G008082Y = q11EdgeS000G008082E0 := by
  rw [q11EdgeS000G008082E0U_exact]
  exact q11EdgeS000G008082E0AtU_exact

end Li2Lean.P0.Q11Data
end
