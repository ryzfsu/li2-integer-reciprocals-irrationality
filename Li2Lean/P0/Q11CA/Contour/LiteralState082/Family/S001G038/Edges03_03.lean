/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G038.Coordinates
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
def q11EdgeS001G038082P03U : Rat := ((555807194502685220079 : Rat) / 313635585006856011250)
def q11EdgeS001G038082P03LogArgument : Rat := ((310782612877962512213744389637872664766241 : Rat) / 98367280182592803198367667390260126562500)
def q11EdgeS001G038082P03AtanArgument : Rat := ((555807194502685220079 : Rat) / 43139024293750000000)
theorem q11EdgeS001G038082P03U_exact : q11EdgeS001G038082X - pinnedEdge 3 = q11EdgeS001G038082P03U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313635585006856011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007317740527880908441 : Int) * 32 - (20 : Int) * 1254542340027424045000) * (313635585006856011250 : Int) = (555807194502685220079 : Int) * 1254542340027424045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G038082X - pinnedEdge 3) = N3.frac (555807194502685220079) (313635585006856011250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G038082P03U = N3.frac (555807194502685220079) (313635585006856011250) := rfl
  have hInt9 : (313635585006856011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313635585006856011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (555807194502685220079 : Int) * 313635585006856011250 = (555807194502685220079 : Int) * 313635585006856011250 := rfl
  have hBridge12 : (q11EdgeS001G038082X - pinnedEdge 3) = q11EdgeS001G038082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G038082P03LogArgument_exact : q11EdgeS001G038082P03U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082P03LogArgument := by
  have hBridge1 : q11EdgeS001G038082P03U = N3.frac (555807194502685220079) (313635585006856011250) := rfl
  have hInt2 : (313635585006856011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313635585006856011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98367280182592803198367667390260126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555807194502685220079 : Int) * (555807194502685220079 : Int) * (98367280182592803198367667390260126562500 : Int) = (308921637460945759527455327137872664766241 : Int) * 313635585006856011250 * 313635585006856011250 := rfl
  have hBridge6 : (q11EdgeS001G038082P03U * q11EdgeS001G038082P03U) = N3.frac (308921637460945759527455327137872664766241) (98367280182592803198367667390260126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P03U ^ 2) = (q11EdgeS001G038082P03U * q11EdgeS001G038082P03U) := pow_two q11EdgeS001G038082P03U
  have hBridge8 : (q11EdgeS001G038082P03U ^ 2) = N3.frac (308921637460945759527455327137872664766241) (98367280182592803198367667390260126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt10 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34511219435000000 : Int) * (34511219435000000 : Int) * (62955059316859394046955307129766481 : Int) = (1191024266890721719225000000000000 : Int) * 250908468005484809 * 250908468005484809 := rfl
  have hBridge14 : (q11EdgeS001G038082Y * q11EdgeS001G038082Y) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G038082Y ^ 2) = (q11EdgeS001G038082Y * q11EdgeS001G038082Y) := pow_two q11EdgeS001G038082Y
  have hBridge16 : (q11EdgeS001G038082Y ^ 2) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := hBridge15.trans hBridge14
  have hInt17 : (98367280182592803198367667390260126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98367280182592803198367667390260126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((308921637460945759527455327137872664766241 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 98367280182592803198367667390260126562500) * (98367280182592803198367667390260126562500 : Int) = (310782612877962512213744389637872664766241 : Int) * 98367280182592803198367667390260126562500 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082P03U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (310782612877962512213744389637872664766241) (98367280182592803198367667390260126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082P03LogArgument = N3.frac (310782612877962512213744389637872664766241) (98367280182592803198367667390260126562500) := rfl
  have hInt23 : (98367280182592803198367667390260126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98367280182592803198367667390260126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310782612877962512213744389637872664766241 : Int) * 98367280182592803198367667390260126562500 = (310782612877962512213744389637872664766241 : Int) * 98367280182592803198367667390260126562500 := rfl
  have hBridge26 : ((q11EdgeS001G038082P03U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082P03AtanArgument_exact : q11EdgeS001G038082P03U / q11EdgeS001G038082Y = q11EdgeS001G038082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G038082P03U = N3.frac (555807194502685220079) (313635585006856011250) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (313635585006856011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43139024293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (555807194502685220079 : Int) * 250908468005484809 * (43139024293750000000 : Int) = (555807194502685220079 : Int) * 313635585006856011250 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082P03U / q11EdgeS001G038082Y) = N3.frac (555807194502685220079) (43139024293750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082P03AtanArgument = N3.frac (555807194502685220079) (43139024293750000000) := rfl
  have hInt10 : (43139024293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43139024293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (555807194502685220079 : Int) * 43139024293750000000 = (555807194502685220079 : Int) * 43139024293750000000 := rfl
  have hBridge13 : (q11EdgeS001G038082P03U / q11EdgeS001G038082Y) = q11EdgeS001G038082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082P03LogK : Int := 2
def q11EdgeS001G038082P03LogDown : Rat := ((108556516435 : Rat) / 137438953472)
def q11EdgeS001G038082P03LogUp : Rat := ((868452131481 : Rat) / 1099511627776)
def q11EdgeS001G038082P03LogY : Rat := ((-28882437037 : Rat) / 245995469907)
theorem q11EdgeS001G038082P03LogK_exact : logRed q11EdgeS001G038082P03LogArgument = q11EdgeS001G038082P03LogK := by
  have hBridge1 : q11EdgeS001G038082P03LogArgument = N3.frac (310782612877962512213744389637872664766241) (98367280182592803198367667390260126562500) := rfl
  have hInt2 : (98367280182592803198367667390260126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8172264066546919143752574183370896769861 : Int) * 310782612877962512213744389637872664766241 + (-25819536486275449499836793275822424779785 : Int) * 98367280182592803198367667390260126562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082P03LogArgument.num = (310782612877962512213744389637872664766241 : Int) ∧ q11EdgeS001G038082P03LogArgument.den = (98367280182592803198367667390260126562500 : Nat) := N3.canonical hInt2 (8172264066546919143752574183370896769861) (-25819536486275449499836793275822424779785) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 310782612877962512213744389637872664766241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (310782612877962512213744389637872664766241 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 310782612877962512213744389637872664766241 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98367280182592803198367667390260126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98367280182592803198367667390260126562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98367280182592803198367667390260126562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98367280182592803198367667390260126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196734560365185606396735334780520253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310782612877962512213744389637872664766241 : Int) * 1 * (196734560365185606396735334780520253125000 : Int) = (310782612877962512213744389637872664766241 : Int) * 98367280182592803198367667390260126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G038082P03LogArgument / pow2z (1 : Int)) = N3.frac (310782612877962512213744389637872664766241) (196734560365185606396735334780520253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (196734560365185606396735334780520253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196734560365185606396735334780520253124999 rfl
  have hInt41 : (4 : Int) * 196734560365185606396735334780520253125000 < (310782612877962512213744389637872664766241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145409597173145111054291829791536981798722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G038082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G038082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 310782612877962512213744389637872664766241 : Int) - (Nat.log2 98367280182592803198367667390260126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G038082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G038082P03LogDown_exact : rdn (q11EdgeS001G038082P03LogArgument / pow2z q11EdgeS001G038082P03LogK) = q11EdgeS001G038082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G038082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P03LogArgument = N3.frac (310782612877962512213744389637872664766241) (98367280182592803198367667390260126562500) := rfl
  have hInt10 : (98367280182592803198367667390260126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310782612877962512213744389637872664766241 : Int) * 1 * (393469120730371212793470669561040506250000 : Int) = (310782612877962512213744389637872664766241 : Int) * 98367280182592803198367667390260126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P03LogArgument / pow2z q11EdgeS001G038082P03LogK) = N3.frac (310782612877962512213744389637872664766241) (393469120730371212793470669561040506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (393469120730371212793470669561040506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (868452131480 : Int) * 393469120730371212793470669561040506250000 ≤ (310782612877962512213744389637872664766241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74687720318127083576577195513642692710016 rfl
  have hInt18 : (310782612877962512213744389637872664766241 : Int) * 1099511627776 < ((868452131480 : Int)+1) * 393469120730371212793470669561040506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318781400412244129216893474047397813539983 rfl
  have hBridge19 : (rdn (q11EdgeS001G038082P03LogArgument / pow2z q11EdgeS001G038082P03LogK)) = N3.frac (868452131480) 1099511627776 := root129_rdn_cert (868452131480 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P03LogDown = N3.frac (108556516435) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868452131480 : Int) * 137438953472 = (108556516435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G038082P03LogArgument / pow2z q11EdgeS001G038082P03LogK)) = q11EdgeS001G038082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P03LogUp_exact : rup (q11EdgeS001G038082P03LogArgument / pow2z q11EdgeS001G038082P03LogK) = q11EdgeS001G038082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G038082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P03LogArgument = N3.frac (310782612877962512213744389637872664766241) (98367280182592803198367667390260126562500) := rfl
  have hInt10 : (98367280182592803198367667390260126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310782612877962512213744389637872664766241 : Int) * 1 * (393469120730371212793470669561040506250000 : Int) = (310782612877962512213744389637872664766241 : Int) * 98367280182592803198367667390260126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P03LogArgument / pow2z q11EdgeS001G038082P03LogK) = N3.frac (310782612877962512213744389637872664766241) (393469120730371212793470669561040506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (393469120730371212793470669561040506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((868452131481 : Int)-1) * 393469120730371212793470669561040506250000 < (310782612877962512213744389637872664766241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74687720318127083576577195513642692710015 rfl
  have hInt18 : (310782612877962512213744389637872664766241 : Int) * 1099511627776 ≤ (868452131481 : Int) * 393469120730371212793470669561040506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318781400412244129216893474047397813539984 rfl
  have hBridge19 : (rup (q11EdgeS001G038082P03LogArgument / pow2z q11EdgeS001G038082P03LogK)) = N3.frac (868452131481) 1099511627776 := root129_rup_cert (868452131481 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P03LogUp = N3.frac (868452131481) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868452131481 : Int) * 1099511627776 = (868452131481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G038082P03LogArgument / pow2z q11EdgeS001G038082P03LogK)) = q11EdgeS001G038082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P03LogY_exact : logCoordinate q11EdgeS001G038082P03LogDown = q11EdgeS001G038082P03LogY := by
  have hBridge1 : q11EdgeS001G038082P03LogDown = N3.frac (108556516435) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((108556516435 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-28882437037 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082P03LogDown - (1 : Rat)) = N3.frac (-28882437037) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((108556516435 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (245995469907 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082P03LogDown + (1 : Rat)) = N3.frac (245995469907) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-28882437037 : Int) * 137438953472 * (245995469907 : Int) = (-28882437037 : Int) * 137438953472 * (245995469907 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082P03LogDown - (1 : Rat)) / (q11EdgeS001G038082P03LogDown + (1 : Rat))) = N3.frac (-28882437037) (245995469907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082P03LogDown = ((q11EdgeS001G038082P03LogDown - (1 : Rat)) / (q11EdgeS001G038082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082P03LogDown = N3.frac (-28882437037) (245995469907) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082P03LogY = N3.frac (-28882437037) (245995469907) := rfl
  have hInt23 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-28882437037 : Int) * 245995469907 = (-28882437037 : Int) * 245995469907 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082P03LogDown = q11EdgeS001G038082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082P03LogH0 : Rat := ((104620840866728981030339876795905566719653630303658065578881460286835249047402101856688465675053805111358329400497956 : Rat) / 104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955)
def q11EdgeS001G038082P03LogH1 : Rat := ((578426106003806932972294407806384773122530380102508016323609287279336849669477981045851124729 : Rat) / 1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795)
def q11EdgeS001G038082P03LogH2 : Rat := ((5744251402696686078812777789415113863038728745702356449075006125972256 : Rat) / 28438201803545408897272333094236256958572875591785085724072712460175955)
def q11EdgeS001G038082P03LogH3 : Rat := ((13572613239213055233709876108635374969401224077 : Rat) / 93989190336913948420786230517237300371673560159)
def q11EdgeS001G038082P03LogH4 : Rat := ((24931823699451466389980 : Rat) / 221883827787474389491713)
def q11EdgeS001G038082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P03LogP1 : Rat := ((834195169196269339369 : Rat) / 60513771214765742588649)
def q11EdgeS001G038082P03LogP2 : Rat := ((695881580310392430487404270298343693318161 : Rat) / 3661916506633010977433229760411842871623645201)
def q11EdgeS001G038082P03LogP3 : Rat := ((580501052627595104053337397929749588474712911386671998999980409 : Rat) / 221596377689964225173550647487555249027840589026896771875891265923449)
def q11EdgeS001G038082P03LogP4 : Rat := ((484251173815289149991573568331795053316677009342218392033153239237660904518372421921 : Rat) / 13409632501551314729884578042636078455949371945239616639004802546415973821519357478730330401)
def q11EdgeS001G038082P03LogP5 : Rat := ((403959989874337165234476654111034518748112782839012779350952365054026408420514661023987842022543203907849 : Rat) / 811467433272963086349713233548578730136825887269920828690037770658800765955471343111421534986769057973052802218249)
def q11EdgeS001G038082P03LogP6 : Rat := ((336981472101745940659899261850043912016741874279297506067144616960553239192956135894057442196097796609362048417735182383807281 : Rat) / 49104954605313274592192671437830892557922829647514298336124498405419664396779208045234544294641116091474633510993732287340051398728055601)
theorem q11EdgeS001G038082P03LogH6_exact : hsum (q11EdgeS001G038082P03LogY ^ 2) 6 0 = q11EdgeS001G038082P03LogH6 := by
  have hBridge1 : q11EdgeS001G038082P03LogY = N3.frac (-28882437037) (245995469907) := rfl
  have hInt2 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28882437037 : Int) * (-28882437037 : Int) * (60513771214765742588649 : Int) = (834195169196269339369 : Int) * 245995469907 * 245995469907 := rfl
  have hBridge6 : (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) = N3.frac (834195169196269339369) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P03LogY ^ 2) = (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) := pow_two q11EdgeS001G038082P03LogY
  have hBridge8 : (q11EdgeS001G038082P03LogY ^ 2) = N3.frac (834195169196269339369) (60513771214765742588649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082P03LogH5_exact : hsum (q11EdgeS001G038082P03LogY ^ 2) 5 1 = q11EdgeS001G038082P03LogH5 := by
  have hBridge1 : q11EdgeS001G038082P03LogY = N3.frac (-28882437037) (245995469907) := rfl
  have hInt2 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28882437037 : Int) * (-28882437037 : Int) * (60513771214765742588649 : Int) = (834195169196269339369 : Int) * 245995469907 * 245995469907 := rfl
  have hBridge6 : (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) = N3.frac (834195169196269339369) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P03LogY ^ 2) = (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) := pow_two q11EdgeS001G038082P03LogY
  have hBridge8 : (q11EdgeS001G038082P03LogY ^ 2) = N3.frac (834195169196269339369) (60513771214765742588649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (834195169196269339369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 60513771214765742588649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH6)) = q11EdgeS001G038082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P03LogY ^ 2) 5 0 q11EdgeS001G038082P03LogH6 q11EdgeS001G038082P03LogH5 q11EdgeS001G038082P03LogH6_exact hBridge32
theorem q11EdgeS001G038082P03LogH4_exact : hsum (q11EdgeS001G038082P03LogY ^ 2) 4 2 = q11EdgeS001G038082P03LogH4 := by
  have hBridge1 : q11EdgeS001G038082P03LogY = N3.frac (-28882437037) (245995469907) := rfl
  have hInt2 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28882437037 : Int) * (-28882437037 : Int) * (60513771214765742588649 : Int) = (834195169196269339369 : Int) * 245995469907 * 245995469907 := rfl
  have hBridge6 : (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) = N3.frac (834195169196269339369) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P03LogY ^ 2) = (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) := pow_two q11EdgeS001G038082P03LogY
  have hBridge8 : (q11EdgeS001G038082P03LogY ^ 2) = N3.frac (834195169196269339369) (60513771214765742588649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P03LogH4 = N3.frac (24931823699451466389980) (221883827787474389491713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (665651483362423168475139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (834195169196269339369 : Int) * (1 : Int) * (665651483362423168475139 : Int) = (834195169196269339369 : Int) * 60513771214765742588649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH5) = N3.frac (834195169196269339369) (665651483362423168475139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (665651483362423168475139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (221883827787474389491713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 665651483362423168475139 + (834195169196269339369 : Int) * 9) * (221883827787474389491713 : Int) = (24931823699451466389980 : Int) * 9 * 665651483362423168475139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH5)) = N3.frac (24931823699451466389980) (221883827787474389491713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (221883827787474389491713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (221883827787474389491713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24931823699451466389980 : Int) * 221883827787474389491713 = (24931823699451466389980 : Int) * 221883827787474389491713 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH5)) = q11EdgeS001G038082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P03LogY ^ 2) 4 1 q11EdgeS001G038082P03LogH5 q11EdgeS001G038082P03LogH4 q11EdgeS001G038082P03LogH5_exact hBridge32
theorem q11EdgeS001G038082P03LogH3_exact : hsum (q11EdgeS001G038082P03LogY ^ 2) 3 3 = q11EdgeS001G038082P03LogH3 := by
  have hBridge1 : q11EdgeS001G038082P03LogY = N3.frac (-28882437037) (245995469907) := rfl
  have hInt2 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28882437037 : Int) * (-28882437037 : Int) * (60513771214765742588649 : Int) = (834195169196269339369 : Int) * 245995469907 * 245995469907 := rfl
  have hBridge6 : (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) = N3.frac (834195169196269339369) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P03LogY ^ 2) = (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) := pow_two q11EdgeS001G038082P03LogY
  have hBridge8 : (q11EdgeS001G038082P03LogY ^ 2) = N3.frac (834195169196269339369) (60513771214765742588649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P03LogH3 = N3.frac (13572613239213055233709876108635374969401224077) (93989190336913948420786230517237300371673560159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P03LogH4 = N3.frac (24931823699451466389980) (221883827787474389491713) := rfl
  have hInt19 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (221883827787474389491713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13427027190987706917255175788176757195953365737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (834195169196269339369 : Int) * (24931823699451466389980 : Int) * (13427027190987706917255175788176757195953365737 : Int) = (20798006889335473779242902922659681921122620 : Int) * 60513771214765742588649 * 221883827787474389491713 := rfl
  have hBridge23 : ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH4) = N3.frac (20798006889335473779242902922659681921122620) (13427027190987706917255175788176757195953365737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13427027190987706917255175788176757195953365737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93989190336913948420786230517237300371673560159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13427027190987706917255175788176757195953365737 + (20798006889335473779242902922659681921122620 : Int) * 7) * (93989190336913948420786230517237300371673560159 : Int) = (13572613239213055233709876108635374969401224077 : Int) * 7 * 13427027190987706917255175788176757195953365737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH4)) = N3.frac (13572613239213055233709876108635374969401224077) (93989190336913948420786230517237300371673560159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93989190336913948420786230517237300371673560159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93989190336913948420786230517237300371673560159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13572613239213055233709876108635374969401224077 : Int) * 93989190336913948420786230517237300371673560159 = (13572613239213055233709876108635374969401224077 : Int) * 93989190336913948420786230517237300371673560159 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH4)) = q11EdgeS001G038082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P03LogY ^ 2) 3 2 q11EdgeS001G038082P03LogH4 q11EdgeS001G038082P03LogH3 q11EdgeS001G038082P03LogH4_exact hBridge32
theorem q11EdgeS001G038082P03LogH2_exact : hsum (q11EdgeS001G038082P03LogY ^ 2) 2 4 = q11EdgeS001G038082P03LogH2 := by
  have hBridge1 : q11EdgeS001G038082P03LogY = N3.frac (-28882437037) (245995469907) := rfl
  have hInt2 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28882437037 : Int) * (-28882437037 : Int) * (60513771214765742588649 : Int) = (834195169196269339369 : Int) * 245995469907 * 245995469907 := rfl
  have hBridge6 : (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) = N3.frac (834195169196269339369) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P03LogY ^ 2) = (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) := pow_two q11EdgeS001G038082P03LogY
  have hBridge8 : (q11EdgeS001G038082P03LogY ^ 2) = N3.frac (834195169196269339369) (60513771214765742588649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P03LogH2 = N3.frac (5744251402696686078812777789415113863038728745702356449075006125972256) (28438201803545408897272333094236256958572875591785085724072712460175955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P03LogH3 = N3.frac (13572613239213055233709876108635374969401224077) (93989190336913948420786230517237300371673560159) := rfl
  have hInt19 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93989190336913948420786230517237300371673560159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5687640360709081779454466618847251391714575118357017144814542492035191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (834195169196269339369 : Int) * (13572613239213055233709876108635374969401224077 : Int) * (5687640360709081779454466618847251391714575118357017144814542492035191 : Int) = (11322208397520859871662234113572494264830725469067860852092726787413 : Int) * 60513771214765742588649 * 93989190336913948420786230517237300371673560159 := rfl
  have hBridge23 : ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH3) = N3.frac (11322208397520859871662234113572494264830725469067860852092726787413) (5687640360709081779454466618847251391714575118357017144814542492035191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5687640360709081779454466618847251391714575118357017144814542492035191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28438201803545408897272333094236256958572875591785085724072712460175955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5687640360709081779454466618847251391714575118357017144814542492035191 + (11322208397520859871662234113572494264830725469067860852092726787413 : Int) * 5) * (28438201803545408897272333094236256958572875591785085724072712460175955 : Int) = (5744251402696686078812777789415113863038728745702356449075006125972256 : Int) * 5 * 5687640360709081779454466618847251391714575118357017144814542492035191 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH3)) = N3.frac (5744251402696686078812777789415113863038728745702356449075006125972256) (28438201803545408897272333094236256958572875591785085724072712460175955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28438201803545408897272333094236256958572875591785085724072712460175955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28438201803545408897272333094236256958572875591785085724072712460175955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5744251402696686078812777789415113863038728745702356449075006125972256 : Int) * 28438201803545408897272333094236256958572875591785085724072712460175955 = (5744251402696686078812777789415113863038728745702356449075006125972256 : Int) * 28438201803545408897272333094236256958572875591785085724072712460175955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH3)) = q11EdgeS001G038082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P03LogY ^ 2) 2 3 q11EdgeS001G038082P03LogH3 q11EdgeS001G038082P03LogH2 q11EdgeS001G038082P03LogH3_exact hBridge32
theorem q11EdgeS001G038082P03LogH1_exact : hsum (q11EdgeS001G038082P03LogY ^ 2) 1 5 = q11EdgeS001G038082P03LogH1 := by
  have hBridge1 : q11EdgeS001G038082P03LogY = N3.frac (-28882437037) (245995469907) := rfl
  have hInt2 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28882437037 : Int) * (-28882437037 : Int) * (60513771214765742588649 : Int) = (834195169196269339369 : Int) * 245995469907 * 245995469907 := rfl
  have hBridge6 : (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) = N3.frac (834195169196269339369) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P03LogY ^ 2) = (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) := pow_two q11EdgeS001G038082P03LogY
  have hBridge8 : (q11EdgeS001G038082P03LogY ^ 2) = N3.frac (834195169196269339369) (60513771214765742588649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P03LogH1 = N3.frac (578426106003806932972294407806384773122530380102508016323609287279336849669477981045851124729) (1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P03LogH2 = N3.frac (5744251402696686078812777789415113863038728745702356449075006125972256) (28438201803545408897272333094236256958572875591785085724072712460175955) := rfl
  have hInt19 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28438201803545408897272333094236256958572875591785085724072712460175955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (834195169196269339369 : Int) * (5744251402696686078812777789415113863038728745702356449075006125972256 : Int) * (1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795 : Int) = (4791826770778469527231902649174750284696135778368860099514956127097969526705466677942546464 : Int) * 60513771214765742588649 * 28438201803545408897272333094236256958572875591785085724072712460175955 := rfl
  have hBridge23 : ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH2) = N3.frac (4791826770778469527231902649174750284696135778368860099514956127097969526705466677942546464) (1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795 + (4791826770778469527231902649174750284696135778368860099514956127097969526705466677942546464 : Int) * 3) * (1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795 : Int) = (578426106003806932972294407806384773122530380102508016323609287279336849669477981045851124729 : Int) * 3 * 1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH2)) = N3.frac (578426106003806932972294407806384773122530380102508016323609287279336849669477981045851124729) (1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (578426106003806932972294407806384773122530380102508016323609287279336849669477981045851124729 : Int) * 1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795 = (578426106003806932972294407806384773122530380102508016323609287279336849669477981045851124729 : Int) * 1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH2)) = q11EdgeS001G038082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P03LogY ^ 2) 1 4 q11EdgeS001G038082P03LogH2 q11EdgeS001G038082P03LogH1 q11EdgeS001G038082P03LogH2_exact hBridge32
theorem q11EdgeS001G038082P03LogH0_exact : hsum (q11EdgeS001G038082P03LogY ^ 2) 0 6 = q11EdgeS001G038082P03LogH0 := by
  have hBridge1 : q11EdgeS001G038082P03LogY = N3.frac (-28882437037) (245995469907) := rfl
  have hInt2 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28882437037 : Int) * (-28882437037 : Int) * (60513771214765742588649 : Int) = (834195169196269339369 : Int) * 245995469907 * 245995469907 := rfl
  have hBridge6 : (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) = N3.frac (834195169196269339369) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P03LogY ^ 2) = (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) := pow_two q11EdgeS001G038082P03LogY
  have hBridge8 : (q11EdgeS001G038082P03LogY ^ 2) = N3.frac (834195169196269339369) (60513771214765742588649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P03LogH0 = N3.frac (104620840866728981030339876795905566719653630303658065578881460286835249047402101856688465675053805111358329400497956) (104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P03LogH1 = N3.frac (578426106003806932972294407806384773122530380102508016323609287279336849669477981045851124729) (1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795) := rfl
  have hInt19 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (834195169196269339369 : Int) * (578426106003806932972294407806384773122530380102508016323609287279336849669477981045851124729 : Int) * (104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955 : Int) = (482520263365384948793345157171296352094308104018225896993279718955817416449946157389368685085109338149886449156001 : Int) * 60513771214765742588649 * 1720902837699085390335187515471630068513502732972417468672282993456716640428317543103725734795 := rfl
  have hBridge23 : ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH1) = N3.frac (482520263365384948793345157171296352094308104018225896993279718955817416449946157389368685085109338149886449156001) (104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955 + (482520263365384948793345157171296352094308104018225896993279718955817416449946157389368685085109338149886449156001 : Int) * 1) * (104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955 : Int) = (104620840866728981030339876795905566719653630303658065578881460286835249047402101856688465675053805111358329400497956 : Int) * 1 * 104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH1)) = N3.frac (104620840866728981030339876795905566719653630303658065578881460286835249047402101856688465675053805111358329400497956) (104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104620840866728981030339876795905566719653630303658065578881460286835249047402101856688465675053805111358329400497956 : Int) * 104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955 = (104620840866728981030339876795905566719653630303658065578881460286835249047402101856688465675053805111358329400497956 : Int) * 104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P03LogY ^ 2) * q11EdgeS001G038082P03LogH1)) = q11EdgeS001G038082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P03LogY ^ 2) 0 5 q11EdgeS001G038082P03LogH1 q11EdgeS001G038082P03LogH0 q11EdgeS001G038082P03LogH1_exact hBridge32
theorem q11EdgeS001G038082P03LogP0_exact : (q11EdgeS001G038082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P03LogP0 := by
  have hBridge1 : q11EdgeS001G038082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082P03LogP1_exact : (q11EdgeS001G038082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P03LogP1 := by
  have hBridge1 : q11EdgeS001G038082P03LogP1 = N3.frac (834195169196269339369) (60513771214765742588649) := rfl
  have hBridge2 : q11EdgeS001G038082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P03LogY = N3.frac (-28882437037) (245995469907) := rfl
  have hInt4 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28882437037 : Int) * (-28882437037 : Int) * (60513771214765742588649 : Int) = (834195169196269339369 : Int) * 245995469907 * 245995469907 := rfl
  have hBridge8 : (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) = N3.frac (834195169196269339369) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P03LogY ^ 2) = (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) := pow_two q11EdgeS001G038082P03LogY
  have hBridge10 : (q11EdgeS001G038082P03LogY ^ 2) = N3.frac (834195169196269339369) (60513771214765742588649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (834195169196269339369 : Int) * (60513771214765742588649 : Int) = (834195169196269339369 : Int) * 1 * 60513771214765742588649 := rfl
  have hBridge15 : (q11EdgeS001G038082P03LogP0 * (q11EdgeS001G038082P03LogY ^ 2)) = N3.frac (834195169196269339369) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (834195169196269339369 : Int) * 60513771214765742588649 = (834195169196269339369 : Int) * 60513771214765742588649 := rfl
  have hBridge19 : (q11EdgeS001G038082P03LogP0 * (q11EdgeS001G038082P03LogY ^ 2)) = q11EdgeS001G038082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P03LogY ^ 2) 0 q11EdgeS001G038082P03LogP0 q11EdgeS001G038082P03LogP1 q11EdgeS001G038082P03LogP0_exact hBridge19
theorem q11EdgeS001G038082P03LogP2_exact : (q11EdgeS001G038082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P03LogP2 := by
  have hBridge1 : q11EdgeS001G038082P03LogP2 = N3.frac (695881580310392430487404270298343693318161) (3661916506633010977433229760411842871623645201) := rfl
  have hBridge2 : q11EdgeS001G038082P03LogP1 = N3.frac (834195169196269339369) (60513771214765742588649) := rfl
  have hBridge3 : q11EdgeS001G038082P03LogY = N3.frac (-28882437037) (245995469907) := rfl
  have hInt4 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28882437037 : Int) * (-28882437037 : Int) * (60513771214765742588649 : Int) = (834195169196269339369 : Int) * 245995469907 * 245995469907 := rfl
  have hBridge8 : (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) = N3.frac (834195169196269339369) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P03LogY ^ 2) = (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) := pow_two q11EdgeS001G038082P03LogY
  have hBridge10 : (q11EdgeS001G038082P03LogY ^ 2) = N3.frac (834195169196269339369) (60513771214765742588649) := hBridge9.trans hBridge8
  have hInt11 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3661916506633010977433229760411842871623645201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (834195169196269339369 : Int) * (834195169196269339369 : Int) * (3661916506633010977433229760411842871623645201 : Int) = (695881580310392430487404270298343693318161 : Int) * 60513771214765742588649 * 60513771214765742588649 := rfl
  have hBridge15 : (q11EdgeS001G038082P03LogP1 * (q11EdgeS001G038082P03LogY ^ 2)) = N3.frac (695881580310392430487404270298343693318161) (3661916506633010977433229760411842871623645201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3661916506633010977433229760411842871623645201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3661916506633010977433229760411842871623645201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (695881580310392430487404270298343693318161 : Int) * 3661916506633010977433229760411842871623645201 = (695881580310392430487404270298343693318161 : Int) * 3661916506633010977433229760411842871623645201 := rfl
  have hBridge19 : (q11EdgeS001G038082P03LogP1 * (q11EdgeS001G038082P03LogY ^ 2)) = q11EdgeS001G038082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P03LogY ^ 2) 1 q11EdgeS001G038082P03LogP1 q11EdgeS001G038082P03LogP2 q11EdgeS001G038082P03LogP1_exact hBridge19
theorem q11EdgeS001G038082P03LogP3_exact : (q11EdgeS001G038082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P03LogP3 := by
  have hBridge1 : q11EdgeS001G038082P03LogP3 = N3.frac (580501052627595104053337397929749588474712911386671998999980409) (221596377689964225173550647487555249027840589026896771875891265923449) := rfl
  have hBridge2 : q11EdgeS001G038082P03LogP2 = N3.frac (695881580310392430487404270298343693318161) (3661916506633010977433229760411842871623645201) := rfl
  have hBridge3 : q11EdgeS001G038082P03LogY = N3.frac (-28882437037) (245995469907) := rfl
  have hInt4 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28882437037 : Int) * (-28882437037 : Int) * (60513771214765742588649 : Int) = (834195169196269339369 : Int) * 245995469907 * 245995469907 := rfl
  have hBridge8 : (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) = N3.frac (834195169196269339369) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P03LogY ^ 2) = (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) := pow_two q11EdgeS001G038082P03LogY
  have hBridge10 : (q11EdgeS001G038082P03LogY ^ 2) = N3.frac (834195169196269339369) (60513771214765742588649) := hBridge9.trans hBridge8
  have hInt11 : (3661916506633010977433229760411842871623645201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (221596377689964225173550647487555249027840589026896771875891265923449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (695881580310392430487404270298343693318161 : Int) * (834195169196269339369 : Int) * (221596377689964225173550647487555249027840589026896771875891265923449 : Int) = (580501052627595104053337397929749588474712911386671998999980409 : Int) * 3661916506633010977433229760411842871623645201 * 60513771214765742588649 := rfl
  have hBridge15 : (q11EdgeS001G038082P03LogP2 * (q11EdgeS001G038082P03LogY ^ 2)) = N3.frac (580501052627595104053337397929749588474712911386671998999980409) (221596377689964225173550647487555249027840589026896771875891265923449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (221596377689964225173550647487555249027840589026896771875891265923449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (221596377689964225173550647487555249027840589026896771875891265923449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (580501052627595104053337397929749588474712911386671998999980409 : Int) * 221596377689964225173550647487555249027840589026896771875891265923449 = (580501052627595104053337397929749588474712911386671998999980409 : Int) * 221596377689964225173550647487555249027840589026896771875891265923449 := rfl
  have hBridge19 : (q11EdgeS001G038082P03LogP2 * (q11EdgeS001G038082P03LogY ^ 2)) = q11EdgeS001G038082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P03LogY ^ 2) 2 q11EdgeS001G038082P03LogP2 q11EdgeS001G038082P03LogP3 q11EdgeS001G038082P03LogP2_exact hBridge19
theorem q11EdgeS001G038082P03LogP4_exact : (q11EdgeS001G038082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P03LogP4 := by
  have hBridge1 : q11EdgeS001G038082P03LogP4 = N3.frac (484251173815289149991573568331795053316677009342218392033153239237660904518372421921) (13409632501551314729884578042636078455949371945239616639004802546415973821519357478730330401) := rfl
  have hBridge2 : q11EdgeS001G038082P03LogP3 = N3.frac (580501052627595104053337397929749588474712911386671998999980409) (221596377689964225173550647487555249027840589026896771875891265923449) := rfl
  have hBridge3 : q11EdgeS001G038082P03LogY = N3.frac (-28882437037) (245995469907) := rfl
  have hInt4 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28882437037 : Int) * (-28882437037 : Int) * (60513771214765742588649 : Int) = (834195169196269339369 : Int) * 245995469907 * 245995469907 := rfl
  have hBridge8 : (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) = N3.frac (834195169196269339369) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P03LogY ^ 2) = (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) := pow_two q11EdgeS001G038082P03LogY
  have hBridge10 : (q11EdgeS001G038082P03LogY ^ 2) = N3.frac (834195169196269339369) (60513771214765742588649) := hBridge9.trans hBridge8
  have hInt11 : (221596377689964225173550647487555249027840589026896771875891265923449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13409632501551314729884578042636078455949371945239616639004802546415973821519357478730330401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (580501052627595104053337397929749588474712911386671998999980409 : Int) * (834195169196269339369 : Int) * (13409632501551314729884578042636078455949371945239616639004802546415973821519357478730330401 : Int) = (484251173815289149991573568331795053316677009342218392033153239237660904518372421921 : Int) * 221596377689964225173550647487555249027840589026896771875891265923449 * 60513771214765742588649 := rfl
  have hBridge15 : (q11EdgeS001G038082P03LogP3 * (q11EdgeS001G038082P03LogY ^ 2)) = N3.frac (484251173815289149991573568331795053316677009342218392033153239237660904518372421921) (13409632501551314729884578042636078455949371945239616639004802546415973821519357478730330401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13409632501551314729884578042636078455949371945239616639004802546415973821519357478730330401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13409632501551314729884578042636078455949371945239616639004802546415973821519357478730330401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (484251173815289149991573568331795053316677009342218392033153239237660904518372421921 : Int) * 13409632501551314729884578042636078455949371945239616639004802546415973821519357478730330401 = (484251173815289149991573568331795053316677009342218392033153239237660904518372421921 : Int) * 13409632501551314729884578042636078455949371945239616639004802546415973821519357478730330401 := rfl
  have hBridge19 : (q11EdgeS001G038082P03LogP3 * (q11EdgeS001G038082P03LogY ^ 2)) = q11EdgeS001G038082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P03LogY ^ 2) 3 q11EdgeS001G038082P03LogP3 q11EdgeS001G038082P03LogP4 q11EdgeS001G038082P03LogP3_exact hBridge19
theorem q11EdgeS001G038082P03LogP5_exact : (q11EdgeS001G038082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P03LogP5 := by
  have hBridge1 : q11EdgeS001G038082P03LogP5 = N3.frac (403959989874337165234476654111034518748112782839012779350952365054026408420514661023987842022543203907849) (811467433272963086349713233548578730136825887269920828690037770658800765955471343111421534986769057973052802218249) := rfl
  have hBridge2 : q11EdgeS001G038082P03LogP4 = N3.frac (484251173815289149991573568331795053316677009342218392033153239237660904518372421921) (13409632501551314729884578042636078455949371945239616639004802546415973821519357478730330401) := rfl
  have hBridge3 : q11EdgeS001G038082P03LogY = N3.frac (-28882437037) (245995469907) := rfl
  have hInt4 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28882437037 : Int) * (-28882437037 : Int) * (60513771214765742588649 : Int) = (834195169196269339369 : Int) * 245995469907 * 245995469907 := rfl
  have hBridge8 : (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) = N3.frac (834195169196269339369) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P03LogY ^ 2) = (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) := pow_two q11EdgeS001G038082P03LogY
  have hBridge10 : (q11EdgeS001G038082P03LogY ^ 2) = N3.frac (834195169196269339369) (60513771214765742588649) := hBridge9.trans hBridge8
  have hInt11 : (13409632501551314729884578042636078455949371945239616639004802546415973821519357478730330401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (811467433272963086349713233548578730136825887269920828690037770658800765955471343111421534986769057973052802218249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (484251173815289149991573568331795053316677009342218392033153239237660904518372421921 : Int) * (834195169196269339369 : Int) * (811467433272963086349713233548578730136825887269920828690037770658800765955471343111421534986769057973052802218249 : Int) = (403959989874337165234476654111034518748112782839012779350952365054026408420514661023987842022543203907849 : Int) * 13409632501551314729884578042636078455949371945239616639004802546415973821519357478730330401 * 60513771214765742588649 := rfl
  have hBridge15 : (q11EdgeS001G038082P03LogP4 * (q11EdgeS001G038082P03LogY ^ 2)) = N3.frac (403959989874337165234476654111034518748112782839012779350952365054026408420514661023987842022543203907849) (811467433272963086349713233548578730136825887269920828690037770658800765955471343111421534986769057973052802218249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (811467433272963086349713233548578730136825887269920828690037770658800765955471343111421534986769057973052802218249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (811467433272963086349713233548578730136825887269920828690037770658800765955471343111421534986769057973052802218249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (403959989874337165234476654111034518748112782839012779350952365054026408420514661023987842022543203907849 : Int) * 811467433272963086349713233548578730136825887269920828690037770658800765955471343111421534986769057973052802218249 = (403959989874337165234476654111034518748112782839012779350952365054026408420514661023987842022543203907849 : Int) * 811467433272963086349713233548578730136825887269920828690037770658800765955471343111421534986769057973052802218249 := rfl
  have hBridge19 : (q11EdgeS001G038082P03LogP4 * (q11EdgeS001G038082P03LogY ^ 2)) = q11EdgeS001G038082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P03LogY ^ 2) 4 q11EdgeS001G038082P03LogP4 q11EdgeS001G038082P03LogP5 q11EdgeS001G038082P03LogP4_exact hBridge19
theorem q11EdgeS001G038082P03LogP6_exact : (q11EdgeS001G038082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P03LogP6 := by
  have hBridge1 : q11EdgeS001G038082P03LogP6 = N3.frac (336981472101745940659899261850043912016741874279297506067144616960553239192956135894057442196097796609362048417735182383807281) (49104954605313274592192671437830892557922829647514298336124498405419664396779208045234544294641116091474633510993732287340051398728055601) := rfl
  have hBridge2 : q11EdgeS001G038082P03LogP5 = N3.frac (403959989874337165234476654111034518748112782839012779350952365054026408420514661023987842022543203907849) (811467433272963086349713233548578730136825887269920828690037770658800765955471343111421534986769057973052802218249) := rfl
  have hBridge3 : q11EdgeS001G038082P03LogY = N3.frac (-28882437037) (245995469907) := rfl
  have hInt4 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28882437037 : Int) * (-28882437037 : Int) * (60513771214765742588649 : Int) = (834195169196269339369 : Int) * 245995469907 * 245995469907 := rfl
  have hBridge8 : (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) = N3.frac (834195169196269339369) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P03LogY ^ 2) = (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) := pow_two q11EdgeS001G038082P03LogY
  have hBridge10 : (q11EdgeS001G038082P03LogY ^ 2) = N3.frac (834195169196269339369) (60513771214765742588649) := hBridge9.trans hBridge8
  have hInt11 : (811467433272963086349713233548578730136825887269920828690037770658800765955471343111421534986769057973052802218249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49104954605313274592192671437830892557922829647514298336124498405419664396779208045234544294641116091474633510993732287340051398728055601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (403959989874337165234476654111034518748112782839012779350952365054026408420514661023987842022543203907849 : Int) * (834195169196269339369 : Int) * (49104954605313274592192671437830892557922829647514298336124498405419664396779208045234544294641116091474633510993732287340051398728055601 : Int) = (336981472101745940659899261850043912016741874279297506067144616960553239192956135894057442196097796609362048417735182383807281 : Int) * 811467433272963086349713233548578730136825887269920828690037770658800765955471343111421534986769057973052802218249 * 60513771214765742588649 := rfl
  have hBridge15 : (q11EdgeS001G038082P03LogP5 * (q11EdgeS001G038082P03LogY ^ 2)) = N3.frac (336981472101745940659899261850043912016741874279297506067144616960553239192956135894057442196097796609362048417735182383807281) (49104954605313274592192671437830892557922829647514298336124498405419664396779208045234544294641116091474633510993732287340051398728055601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49104954605313274592192671437830892557922829647514298336124498405419664396779208045234544294641116091474633510993732287340051398728055601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49104954605313274592192671437830892557922829647514298336124498405419664396779208045234544294641116091474633510993732287340051398728055601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (336981472101745940659899261850043912016741874279297506067144616960553239192956135894057442196097796609362048417735182383807281 : Int) * 49104954605313274592192671437830892557922829647514298336124498405419664396779208045234544294641116091474633510993732287340051398728055601 = (336981472101745940659899261850043912016741874279297506067144616960553239192956135894057442196097796609362048417735182383807281 : Int) * 49104954605313274592192671437830892557922829647514298336124498405419664396779208045234544294641116091474633510993732287340051398728055601 := rfl
  have hBridge19 : (q11EdgeS001G038082P03LogP5 * (q11EdgeS001G038082P03LogY ^ 2)) = q11EdgeS001G038082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P03LogY ^ 2) 5 q11EdgeS001G038082P03LogP5 q11EdgeS001G038082P03LogP6 q11EdgeS001G038082P03LogP5_exact hBridge19
def q11EdgeS001G038082P03LogPositive : QI := ⟨((1264862171567 : Rat) / 1099511627776), ((1264862171573 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082P03LogPositive_exact : logPos q11EdgeS001G038082P03LogArgument q11EdgeS001G038082P03LogK = q11EdgeS001G038082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082P03LogArgument q11EdgeS001G038082P03LogK q11EdgeS001G038082P03LogDown q11EdgeS001G038082P03LogUp q11EdgeS001G038082P03LogY q11EdgeS001G038082P03LogH0 q11EdgeS001G038082P03LogP6 q11EdgeS001G038082P03LogPositive
    q11EdgeS001G038082P03LogDown_exact q11EdgeS001G038082P03LogUp_exact q11EdgeS001G038082P03LogY_exact q11EdgeS001G038082P03LogH0_exact q11EdgeS001G038082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P03LogDown = N3.frac (108556516435) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G038082P03LogUp = N3.frac (868452131481) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G038082P03LogY = N3.frac (-28882437037) (245995469907) := rfl
  have hBridge7 : q11EdgeS001G038082P03LogH0 = N3.frac (104620840866728981030339876795905566719653630303658065578881460286835249047402101856688465675053805111358329400497956) (104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955) := rfl
  have hBridge8 : q11EdgeS001G038082P03LogP6 = N3.frac (336981472101745940659899261850043912016741874279297506067144616960553239192956135894057442196097796609362048417735182383807281) (49104954605313274592192671437830892557922829647514298336124498405419664396779208045234544294641116091474633510993732287340051398728055601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (108556516435 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108556516434 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (245995469907 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245995469906 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-28882437037 : Int) * 1 < (0 : Int) * 245995469907 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28882437036 rfl
  have hBridge16 : q11EdgeS001G038082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G038082P03LogY) = N3.frac (28882437037) (245995469907) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-28882437037) (245995469907))
  have hInt18 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25617555112150247582857382941756479601772541073198819228704228375824766894576154947083709554588118581950335624875166156469048185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-28882437037 : Int) * (104620840866728981030339876795905566719653630303658065578881460286835249047402101856688465675053805111358329400497956 : Int) * (25617555112150247582857382941756479601772541073198819228704228375824766894576154947083709554588118581950335624875166156469048185 : Int) = (-3021704849091296302751958878268079830178198607693879269859260733621135040603805435297265407183877227716075722455388170617196372 : Int) * 245995469907 * 104138320603363596081546531638734270367559322199639839681888180567879431630952155699299096989968695773208442951341955 := rfl
  have hBridge22 : (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogH0) = N3.frac (-3021704849091296302751958878268079830178198607693879269859260733621135040603805435297265407183877227716075722455388170617196372) (25617555112150247582857382941756479601772541073198819228704228375824766894576154947083709554588118581950335624875166156469048185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25617555112150247582857382941756479601772541073198819228704228375824766894576154947083709554588118581950335624875166156469048185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25617555112150247582857382941756479601772541073198819228704228375824766894576154947083709554588118581950335624875166156469048185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3021704849091296302751958878268079830178198607693879269859260733621135040603805435297265407183877227716075722455388170617196372 : Int) * (25617555112150247582857382941756479601772541073198819228704228375824766894576154947083709554588118581950335624875166156469048185 : Int) = (-6043409698182592605503917756536159660356397215387758539718521467242270081207610870594530814367754455432151444910776341234392744 : Int) * 1 * 25617555112150247582857382941756479601772541073198819228704228375824766894576154947083709554588118581950335624875166156469048185 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogH0)) = N3.frac (-6043409698182592605503917756536159660356397215387758539718521467242270081207610870594530814367754455432151444910776341234392744) (25617555112150247582857382941756479601772541073198819228704228375824766894576154947083709554588118581950335624875166156469048185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49104954605313274592192671437830892557922829647514298336124498405419664396779208045234544294641116091474633510993732287340051398728055601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12079596382895942702251360003830867751587455694983390993696334218495882538823938980414786635789247214845241667107512424555973890931640659672418299107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28882437037 : Int) * (336981472101745940659899261850043912016741874279297506067144616960553239192956135894057442196097796609362048417735182383807281 : Int) * (12079596382895942702251360003830867751587455694983390993696334218495882538823938980414786635789247214845241667107512424555973890931640659672418299107 : Int) = (9732846150614249188879878661146669424508714873753179971575429893736661243676956288862929776690061617664331448162581879340025361824666397 : Int) * 245995469907 * 49104954605313274592192671437830892557922829647514298336124498405419664396779208045234544294641116091474633510993732287340051398728055601 := rfl
  have hBridge32 : ((-q11EdgeS001G038082P03LogY) * q11EdgeS001G038082P03LogP6) = N3.frac (9732846150614249188879878661146669424508714873753179971575429893736661243676956288862929776690061617664331448162581879340025361824666397) (12079596382895942702251360003830867751587455694983390993696334218495882538823938980414786635789247214845241667107512424555973890931640659672418299107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (245995469907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-28882437037 : Int) * (-28882437037 : Int) * (60513771214765742588649 : Int) = (834195169196269339369 : Int) * 245995469907 * 245995469907 := rfl
  have hBridge37 : (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) = N3.frac (834195169196269339369) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G038082P03LogY ^ 2) = (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogY) := pow_two q11EdgeS001G038082P03LogY
  have hBridge39 : (q11EdgeS001G038082P03LogY ^ 2) = N3.frac (834195169196269339369) (60513771214765742588649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 60513771214765742588649 - (834195169196269339369 : Int) * 1) * (60513771214765742588649 : Int) = (59679576045569473249280 : Int) * 1 * 60513771214765742588649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G038082P03LogY ^ 2)) = N3.frac (59679576045569473249280) (60513771214765742588649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12079596382895942702251360003830867751587455694983390993696334218495882538823938980414786635789247214845241667107512424555973890931640659672418299107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (60513771214765742588649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (11913076585068605582610703636058243299918090824936391893320252213592549785894900604245751066310591231988491143576274876791343869436215943532422103040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (59679576045569473249280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9732846150614249188879878661146669424508714873753179971575429893736661243676956288862929776690061617664331448162581879340025361824666397 : Int) * 60513771214765742588649 * (11913076585068605582610703636058243299918090824936391893320252213592549785894900604245751066310591231988491143576274876791343869436215943532422103040 : Int) = (9732846150614249188879878661146669424508714873753179971575429893736661243676956288862929776690061617664331448162581879340025361824666397 : Int) * 12079596382895942702251360003830867751587455694983390993696334218495882538823938980414786635789247214845241667107512424555973890931640659672418299107 * (59679576045569473249280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G038082P03LogY) * q11EdgeS001G038082P03LogP6) / ((1 : Rat) - (q11EdgeS001G038082P03LogY ^ 2))) = N3.frac (9732846150614249188879878661146669424508714873753179971575429893736661243676956288862929776690061617664331448162581879340025361824666397) (11913076585068605582610703636058243299918090824936391893320252213592549785894900604245751066310591231988491143576274876791343869436215943532422103040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11913076585068605582610703636058243299918090824936391893320252213592549785894900604245751066310591231988491143576274876791343869436215943532422103040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5956538292534302791305351818029121649959045412468195946660126106796274892947450302122875533155295615994245571788137438395671934718107971766211051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9732846150614249188879878661146669424508714873753179971575429893736661243676956288862929776690061617664331448162581879340025361824666397 : Int) * (5956538292534302791305351818029121649959045412468195946660126106796274892947450302122875533155295615994245571788137438395671934718107971766211051520 : Int) = (9732846150614249188879878661146669424508714873753179971575429893736661243676956288862929776690061617664331448162581879340025361824666397 : Int) * 1 * 11913076585068605582610703636058243299918090824936391893320252213592549785894900604245751066310591231988491143576274876791343869436215943532422103040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G038082P03LogY) * q11EdgeS001G038082P03LogP6) / ((1 : Rat) - (q11EdgeS001G038082P03LogY ^ 2)))) = N3.frac (9732846150614249188879878661146669424508714873753179971575429893736661243676956288862929776690061617664331448162581879340025361824666397) (5956538292534302791305351818029121649959045412468195946660126106796274892947450302122875533155295615994245571788137438395671934718107971766211051520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G038082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G038082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G038082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G038082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((868452131481 : Int) * 137438953472 - (108556516435 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G038082P03LogUp - q11EdgeS001G038082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (868452131480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (108556516435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (868452131480 : Int) = (1 : Int) * 1099511627776 * (108556516435 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G038082P03LogUp - q11EdgeS001G038082P03LogDown) / q11EdgeS001G038082P03LogDown) = N3.frac (1) (868452131480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (25617555112150247582857382941756479601772541073198819228704228375824766894576154947083709554588118581950335624875166156469048185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5956538292534302791305351818029121649959045412468195946660126106796274892947450302122875533155295615994245571788137438395671934718107971766211051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (91730689705028262986102417997648473409369299352010217578565942044662633351390734652692283210591552486311381805537316551293347794658862765199650193408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6043409698182592605503917756536159660356397215387758539718521467242270081207610870594530814367754455432151444910776341234392744 : Int) * 5956538292534302791305351818029121649959045412468195946660126106796274892947450302122875533155295615994245571788137438395671934718107971766211051520 - (9732846150614249188879878661146669424508714873753179971575429893736661243676956288862929776690061617664331448162581879340025361824666397 : Int) * 25617555112150247582857382941756479601772541073198819228704228375824766894576154947083709554588118581950335624875166156469048185) * (91730689705028262986102417997648473409369299352010217578565942044662633351390734652692283210591552486311381805537316551293347794658862765199650193408 : Int) = (-21640087719583091461898262462613731341326789562190794128554450911762238106747894203664040150402458979787371056898117651897655620402295420292899975973 : Int) * 25617555112150247582857382941756479601772541073198819228704228375824766894576154947083709554588118581950335624875166156469048185 * 5956538292534302791305351818029121649959045412468195946660126106796274892947450302122875533155295615994245571788137438395671934718107971766211051520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P03LogY) * q11EdgeS001G038082P03LogP6) / ((1 : Rat) - (q11EdgeS001G038082P03LogY ^ 2))))) = N3.frac (-21640087719583091461898262462613731341326789562190794128554450911762238106747894203664040150402458979787371056898117651897655620402295420292899975973) (91730689705028262986102417997648473409369299352010217578565942044662633351390734652692283210591552486311381805537316551293347794658862765199650193408) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G038082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (91730689705028262986102417997648473409369299352010217578565942044662633351390734652692283210591552486311381805537316551293347794658862765199650193408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (43740601398958331578303536413978802399334573436741932668002100965815846133895270658823148350997711413531962301987322116514848611192160971259904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-21640087719583091461898262462613731341326789562190794128554450911762238106747894203664040150402458979787371056898117651897655620402295420292899975973 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 91730689705028262986102417997648473409369299352010217578565942044662633351390734652692283210591552486311381805537316551293347794658862765199650193408) * (43740601398958331578303536413978802399334573436741932668002100965815846133895270658823148350997711413531962301987322116514848611192160971259904000000000000000000000 : Int) = (50318551139896389015276914761951052781001152672704030813192410087009256583073804441578315775251746942766111755863631123025797278098765430424443408567207466857916311 : Int) * 91730689705028262986102417997648473409369299352010217578565942044662633351390734652692283210591552486311381805537316551293347794658862765199650193408 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P03LogY) * q11EdgeS001G038082P03LogP6) / ((1 : Rat) - (q11EdgeS001G038082P03LogY ^ 2))))) + ((q11EdgeS001G038082P03LogK : Rat) * L2.lo)) = N3.frac (50318551139896389015276914761951052781001152672704030813192410087009256583073804441578315775251746942766111755863631123025797278098765430424443408567207466857916311) (43740601398958331578303536413978802399334573436741932668002100965815846133895270658823148350997711413531962301987322116514848611192160971259904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (25617555112150247582857382941756479601772541073198819228704228375824766894576154947083709554588118581950335624875166156469048185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5956538292534302791305351818029121649959045412468195946660126106796274892947450302122875533155295615994245571788137438395671934718107971766211051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (458653448525141314930512089988242367046846496760051087892829710223313166756953673263461416052957762431556909027686582756466738973294313825998250967040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6043409698182592605503917756536159660356397215387758539718521467242270081207610870594530814367754455432151444910776341234392744 : Int) * 5956538292534302791305351818029121649959045412468195946660126106796274892947450302122875533155295615994245571788137438395671934718107971766211051520 + (9732846150614249188879878661146669424508714873753179971575429893736661243676956288862929776690061617664331448162581879340025361824666397 : Int) * 25617555112150247582857382941756479601772541073198819228704228375824766894576154947083709554588118581950335624875166156469048185) * (458653448525141314930512089988242367046846496760051087892829710223313166756953673263461416052957762431556909027686582756466738973294313825998250967040 : Int) = (-108200438596416599002296717937981155392817360719579628552214264843188574330104025186793949483527403713326585795370281216471240492593113195743501254727 : Int) * 25617555112150247582857382941756479601772541073198819228704228375824766894576154947083709554588118581950335624875166156469048185 * 5956538292534302791305351818029121649959045412468195946660126106796274892947450302122875533155295615994245571788137438395671934718107971766211051520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P03LogY) * q11EdgeS001G038082P03LogP6) / ((1 : Rat) - (q11EdgeS001G038082P03LogY ^ 2))))) = N3.frac (-108200438596416599002296717937981155392817360719579628552214264843188574330104025186793949483527403713326585795370281216471240492593113195743501254727) (458653448525141314930512089988242367046846496760051087892829710223313166756953673263461416052957762431556909027686582756466738973294313825998250967040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (458653448525141314930512089988242367046846496760051087892829710223313166756953673263461416052957762431556909027686582756466738973294313825998250967040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (868452131480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (458653448525141314930512089988242367046846496760051087892829710223313166756953673263461416052957762431556909027686582756466738973294313825998250967040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-108200438596416599002296717937981155392817360719579628552214264843188574330104025186793949483527403713326585795370281216471240492593113195743501254727 : Int) * 868452131480 + (1 : Int) * 458653448525141314930512089988242367046846496760051087892829710223313166756953673263461416052957762431556909027686582756466738973294313825998250967040) * (458653448525141314930512089988242367046846496760051087892829710223313166756953673263461416052957762431556909027686582756466738973294313825998250967040 : Int) = (-108200438595888471507527935895069112944975797426688248548021277623861691424514828846766614770187468626392256054283977596926940191515030407947550097479 : Int) * 458653448525141314930512089988242367046846496760051087892829710223313166756953673263461416052957762431556909027686582756466738973294313825998250967040 * 868452131480 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P03LogY) * q11EdgeS001G038082P03LogP6) / ((1 : Rat) - (q11EdgeS001G038082P03LogY ^ 2))))) + ((q11EdgeS001G038082P03LogUp - q11EdgeS001G038082P03LogDown) / q11EdgeS001G038082P03LogDown)) = N3.frac (-108200438595888471507527935895069112944975797426688248548021277623861691424514828846766614770187468626392256054283977596926940191515030407947550097479) (458653448525141314930512089988242367046846496760051087892829710223313166756953673263461416052957762431556909027686582756466738973294313825998250967040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G038082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (458653448525141314930512089988242367046846496760051087892829710223313166756953673263461416052957762431556909027686582756466738973294313825998250967040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (43740601398958331578303536413978802399334573436741932668002100965815846133895270658823148350997711413531962301987322116514848611192160971259904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-108200438595888471507527935895069112944975797426688248548021277623861691424514828846766614770187468626392256054283977596926940191515030407947550097479 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 458653448525141314930512089988242367046846496760051087892829710223313166756953673263461416052957762431556909027686582756466738973294313825998250967040) * (43740601398958331578303536413978802399334573436741932668002100965815846133895270658823148350997711413531962301987322116514848611192160971259904000000000000000000000 : Int) = (50318551140089697445269655709202356109660131570203325745447646705858972892145374036152310632595299877324171644923892485809653834853051229358415124526049613507467369 : Int) * 458653448525141314930512089988242367046846496760051087892829710223313166756953673263461416052957762431556909027686582756466738973294313825998250967040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P03LogY) * q11EdgeS001G038082P03LogP6) / ((1 : Rat) - (q11EdgeS001G038082P03LogY ^ 2))))) + ((q11EdgeS001G038082P03LogUp - q11EdgeS001G038082P03LogDown) / q11EdgeS001G038082P03LogDown)) + ((q11EdgeS001G038082P03LogK : Rat) * L2.hi)) = N3.frac (50318551140089697445269655709202356109660131570203325745447646705858972892145374036152310632595299877324171644923892485809653834853051229358415124526049613507467369) (43740601398958331578303536413978802399334573436741932668002100965815846133895270658823148350997711413531962301987322116514848611192160971259904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (43740601398958331578303536413978802399334573436741932668002100965815846133895270658823148350997711413531962301987322116514848611192160971259904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1264862171567 : Int) * 43740601398958331578303536413978802399334573436741932668002100965815846133895270658823148350997711413531962301987322116514848611192160971259904000000000000000000000 ≤ (50318551139896389015276914761951052781001152672704030813192410087009256583073804441578315775251746942766111755863631123025797278098765430424443408567207466857916311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24385570291404710847117695347150549118066623072012306915850322496809001034606480780827267661180058085486076758011271529792946066750997336574537779649135219191054336 rfl
  have hInt115 : (50318551139896389015276914761951052781001152672704030813192410087009256583073804441578315775251746942766111755863631123025797278098765430424443408567207466857916311 : Int) * 1099511627776 < ((1264862171567 : Int)+1) * 43740601398958331578303536413978802399334573436741932668002100965815846133895270658823148350997711413531962301987322116514848611192160971259904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19355031107553620731185841066828253281267950364729625752151778469006845099288789877995880689817653328045885543976050586721902544441163634685366220350864780808945663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P03LogY) * q11EdgeS001G038082P03LogP6) / ((1 : Rat) - (q11EdgeS001G038082P03LogY ^ 2))))) + ((q11EdgeS001G038082P03LogK : Rat) * L2.lo))) = N3.frac (1264862171567) 1099511627776 := root129_rdn_cert (1264862171567 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (43740601398958331578303536413978802399334573436741932668002100965815846133895270658823148350997711413531962301987322116514848611192160971259904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1264862171573 : Int)-1) * 43740601398958331578303536413978802399334573436741932668002100965815846133895270658823148350997711413531962301987322116514848611192160971259904000000000000000000000 < (50318551140089697445269655709202356109660131570203325745447646705858972892145374036152310632595299877324171644923892485809653834853051229358415124526049613507467369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18227429820754591731768689108617535908877382664565505067333881370825970578451590363574320241345532818968211198552850519014009061002079438925463062531123620394041343 rfl
  have hInt119 : (50318551140089697445269655709202356109660131570203325745447646705858972892145374036152310632595299877324171644923892485809653834853051229358415124526049613507467369 : Int) * 1099511627776 ≤ (1264862171573 : Int) * 43740601398958331578303536413978802399334573436741932668002100965815846133895270658823148350997711413531962301987322116514848611192160971259904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25513171578203739846534847305361266490457190772176427600668219594989875555443680295248828109652178594563751103434471597500839550190081532334440937468876379605958656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P03LogY) * q11EdgeS001G038082P03LogP6) / ((1 : Rat) - (q11EdgeS001G038082P03LogY ^ 2))))) + ((q11EdgeS001G038082P03LogUp - q11EdgeS001G038082P03LogDown) / q11EdgeS001G038082P03LogDown)) + ((q11EdgeS001G038082P03LogK : Rat) * L2.hi))) = N3.frac (1264862171573) 1099511627776 := root129_rup_cert (1264862171573 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G038082P03LogPositive.lo = N3.frac (1264862171567) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G038082P03LogPositive.hi = N3.frac (1264862171573) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1264862171567 : Int) * 1099511627776 = (1264862171567 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P03LogY) * q11EdgeS001G038082P03LogP6) / ((1 : Rat) - (q11EdgeS001G038082P03LogY ^ 2))))) + ((q11EdgeS001G038082P03LogK : Rat) * L2.lo))) = q11EdgeS001G038082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1264862171573 : Int) * 1099511627776 = (1264862171573 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G038082P03LogY * q11EdgeS001G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P03LogY) * q11EdgeS001G038082P03LogP6) / ((1 : Rat) - (q11EdgeS001G038082P03LogY ^ 2))))) + ((q11EdgeS001G038082P03LogUp - q11EdgeS001G038082P03LogDown) / q11EdgeS001G038082P03LogDown)) + ((q11EdgeS001G038082P03LogK : Rat) * L2.hi))) = q11EdgeS001G038082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G038082P03LogValue : QI := ⟨((1264862171567 : Rat) / 1099511627776), ((1264862171573 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082P03LogValue_exact : logI q11EdgeS001G038082P03LogArgument = q11EdgeS001G038082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082P03LogArgument q11EdgeS001G038082P03LogK q11EdgeS001G038082P03LogPositive q11EdgeS001G038082P03LogValue q11EdgeS001G038082P03LogK_exact q11EdgeS001G038082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P03LogArgument = N3.frac (310782612877962512213744389637872664766241) (98367280182592803198367667390260126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98367280182592803198367667390260126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98367280182592803198367667390260126562499 rfl
  have hInt7 : (0 : Int) * 98367280182592803198367667390260126562500 < (310782612877962512213744389637872664766241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310782612877962512213744389637872664766240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P03LogPositive.lo = N3.frac (1264862171567) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G038082P03LogPositive.hi = N3.frac (1264862171573) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G038082P03LogValue.lo = N3.frac (1264862171567) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G038082P03LogValue.hi = N3.frac (1264862171573) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1264862171567 : Int) * 1099511627776 = (1264862171567 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G038082P03LogPositive.lo = q11EdgeS001G038082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1264862171573 : Int) * 1099511627776 = (1264862171573 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G038082P03LogPositive.hi = q11EdgeS001G038082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082P03AtanMagnitude : Rat := ((555807194502685220079 : Rat) / 43139024293750000000)
def q11EdgeS001G038082P03AtanReduced : Rat := ((43139024293750000000 : Rat) / 555807194502685220079)
def q11EdgeS001G038082P03AtanRatio : Rat := ((43139024293750000000 : Rat) / 555807194502685220079)
def q11EdgeS001G038082P03AtanDown : Rat := ((42669345855 : Rat) / 549755813888)
def q11EdgeS001G038082P03AtanUp : Rat := ((85338691711 : Rat) / 1099511627776)
def q11EdgeS001G038082P03AtanIndex : Nat := 0
theorem q11EdgeS001G038082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082P03AtanArgument = q11EdgeS001G038082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082P03AtanArgument = N3.frac (555807194502685220079) (43139024293750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (43139024293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43139024293749999999 rfl
  have hInt5 : (0 : Int) * 43139024293750000000 ≤ (555807194502685220079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555807194502685220079 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082P03AtanMagnitude = N3.frac (555807194502685220079) (43139024293750000000) := rfl
  have hInt8 : (43139024293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43139024293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (555807194502685220079 : Int) * 43139024293750000000 = (555807194502685220079 : Int) * 43139024293750000000 := rfl
  have hBridge11 : q11EdgeS001G038082P03AtanArgument = q11EdgeS001G038082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082P03AtanMagnitude = q11EdgeS001G038082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G038082P03AtanMagnitude = N3.frac (555807194502685220079) (43139024293750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (43139024293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43139024293749999999 rfl
  have hInt5 : (1 : Int) * 43139024293750000000 < (555807194502685220079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512668170208935220078 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (43139024293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (555807194502685220079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (555807194502685220079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 43139024293750000000 * (555807194502685220079 : Int) = (43139024293750000000 : Int) * 1 * (555807194502685220079 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082P03AtanMagnitude) = N3.frac (43139024293750000000) (555807194502685220079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082P03AtanReduced = N3.frac (43139024293750000000) (555807194502685220079) := rfl
  have hInt14 : (555807194502685220079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (555807194502685220079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (43139024293750000000 : Int) * 555807194502685220079 = (43139024293750000000 : Int) * 555807194502685220079 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082P03AtanMagnitude) = q11EdgeS001G038082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082P03AtanIndex_exact : atIdx q11EdgeS001G038082P03AtanReduced = q11EdgeS001G038082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G038082P03AtanReduced = N3.frac (43139024293750000000) (555807194502685220079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (555807194502685220079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555807194502685220078 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (43139024293750000000 : Int) * 8 < (1 : Int) * 555807194502685220079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210695000152685220078 rfl
  have hBridge13 : q11EdgeS001G038082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G038082P03AtanIndex]
theorem q11EdgeS001G038082P03AtanRatio_exact : (q11EdgeS001G038082P03AtanReduced - (q11EdgeS001G038082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082P03AtanReduced * ((q11EdgeS001G038082P03AtanIndex : Rat) / 4)) = q11EdgeS001G038082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G038082P03AtanReduced = N3.frac (43139024293750000000) (555807194502685220079) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G038082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G038082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G038082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (555807194502685220079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (555807194502685220079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((43139024293750000000 : Int) * 1 - (0 : Int) * 555807194502685220079) * (555807194502685220079 : Int) = (43139024293750000000 : Int) * 555807194502685220079 * 1 := rfl
  have hBridge16 : (q11EdgeS001G038082P03AtanReduced - ((q11EdgeS001G038082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (43139024293750000000) (555807194502685220079) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (555807194502685220079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43139024293750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 555807194502685220079 * 1 := rfl
  have hBridge22 : (q11EdgeS001G038082P03AtanReduced * ((q11EdgeS001G038082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082P03AtanReduced * ((q11EdgeS001G038082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (555807194502685220079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (555807194502685220079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (43139024293750000000 : Int) * 1 * (555807194502685220079 : Int) = (43139024293750000000 : Int) * 555807194502685220079 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P03AtanReduced - ((q11EdgeS001G038082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P03AtanReduced * ((q11EdgeS001G038082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (43139024293750000000) (555807194502685220079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082P03AtanRatio = N3.frac (43139024293750000000) (555807194502685220079) := rfl
  have hInt35 : (555807194502685220079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (555807194502685220079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (43139024293750000000 : Int) * 555807194502685220079 = (43139024293750000000 : Int) * 555807194502685220079 := rfl
  have hBridge38 : ((q11EdgeS001G038082P03AtanReduced - ((q11EdgeS001G038082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P03AtanReduced * ((q11EdgeS001G038082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082P03AtanDown_exact : rdn q11EdgeS001G038082P03AtanRatio = q11EdgeS001G038082P03AtanDown := by
  have hBridge1 : q11EdgeS001G038082P03AtanRatio = N3.frac (43139024293750000000) (555807194502685220079) := rfl
  have hInt2 : 0 < (555807194502685220079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (85338691710 : Int) * 555807194502685220079 ≤ (43139024293750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24810519704717154910 rfl
  have hInt4 : (43139024293750000000 : Int) * 1099511627776 < ((85338691710 : Int)+1) * 555807194502685220079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530996674797968065168 rfl
  have hBridge5 : (rdn q11EdgeS001G038082P03AtanRatio) = N3.frac (85338691710) 1099511627776 := root129_rdn_cert (85338691710 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P03AtanDown = N3.frac (42669345855) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85338691710 : Int) * 549755813888 = (42669345855 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082P03AtanRatio) = q11EdgeS001G038082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082P03AtanUp_exact : rup q11EdgeS001G038082P03AtanRatio = q11EdgeS001G038082P03AtanUp := by
  have hBridge1 : q11EdgeS001G038082P03AtanRatio = N3.frac (43139024293750000000) (555807194502685220079) := rfl
  have hInt2 : 0 < (555807194502685220079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((85338691711 : Int)-1) * 555807194502685220079 < (43139024293750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24810519704717154909 rfl
  have hInt4 : (43139024293750000000 : Int) * 1099511627776 ≤ (85338691711 : Int) * 555807194502685220079 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 530996674797968065169 rfl
  have hBridge5 : (rup q11EdgeS001G038082P03AtanRatio) = N3.frac (85338691711) 1099511627776 := root129_rup_cert (85338691711 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P03AtanUp = N3.frac (85338691711) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85338691711 : Int) * 1099511627776 = (85338691711 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082P03AtanRatio) = q11EdgeS001G038082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082P03AtanH0 : Rat := ((193784583648727765215894278451744938281825561383145435287542168119326343296745381836081989001336375177641000918981585273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS001G038082P03AtanH1 : Rat := ((640152631942816820318963554604228919466368365497681326773358232188203297901479290284137810802197 : Rat) / (231 * 2 ^ 312))
def q11EdgeS001G038082P03AtanH2 : Rat := ((2116633619491287985660164574185242064725205853995064495373721756528819293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G038082P03AtanH3 : Rat := ((1000097759641696621608022919765252450981379524871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G038082P03AtanH4 : Rat := ((3308159946258987779312759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G038082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P03AtanP1 : Rat := ((1820673075693605681025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G038082P03AtanP2 : Rat := ((3314850448555614001699600644500154045050625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G038082P03AtanP3 : Rat := ((6035258961636078155853910508929954315675068216556622283726890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G038082P03AtanP4 : Rat := ((10988233496289355349206694834569492572485412457818854927884648593985502622058812890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G038082P03AtanP5 : Rat := ((20005980876128642870863347022486990607357598900647786079214112359247120514998504961573883524480001962890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G038082P03AtanP6 : Rat := ((36424350734008592301431931432177666277836872324478069933977550509637778592664380129867266116936137887633089127885963730712890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G038082P03AtanH6_exact : hsum (-q11EdgeS001G038082P03AtanDown ^ 2) 6 0 = q11EdgeS001G038082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G038082P03AtanDown = N3.frac (42669345855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42669345855 : Int) * (42669345855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1820673075693605681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P03AtanDown ^ 2) = (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) := pow_two q11EdgeS001G038082P03AtanDown
  have hBridge8 : (q11EdgeS001G038082P03AtanDown ^ 2) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P03AtanDown ^ 2)) = N3.frac (-1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082P03AtanH5_exact : hsum (-q11EdgeS001G038082P03AtanDown ^ 2) 5 1 = q11EdgeS001G038082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G038082P03AtanDown = N3.frac (42669345855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42669345855 : Int) * (42669345855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1820673075693605681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P03AtanDown ^ 2) = (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) := pow_two q11EdgeS001G038082P03AtanDown
  have hBridge8 : (q11EdgeS001G038082P03AtanDown ^ 2) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P03AtanDown ^ 2)) = N3.frac (-1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1820673075693605681025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH6)) = q11EdgeS001G038082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P03AtanDown ^ 2) 5 0 q11EdgeS001G038082P03AtanH6 q11EdgeS001G038082P03AtanH5 q11EdgeS001G038082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5624f4f3801e1bbe : q11EdgeS001G038082P03AtanH4 = N3.frac (3308159946258987779312759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P03AtanH4_exact : hsum (-q11EdgeS001G038082P03AtanDown ^ 2) 4 2 = q11EdgeS001G038082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G038082P03AtanDown = N3.frac (42669345855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42669345855 : Int) * (42669345855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1820673075693605681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P03AtanDown ^ 2) = (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) := pow_two q11EdgeS001G038082P03AtanDown
  have hBridge8 : (q11EdgeS001G038082P03AtanDown ^ 2) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P03AtanDown ^ 2)) = N3.frac (-1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P03AtanH4 = N3.frac (3308159946258987779312759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5624f4f3801e1bbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1820673075693605681025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1820673075693605681025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH5) = N3.frac (-1820673075693605681025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1820673075693605681025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308159946258987779312759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH5)) = N3.frac (3308159946258987779312759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308159946258987779312759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308159946258987779312759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH5)) = q11EdgeS001G038082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P03AtanDown ^ 2) 4 1 q11EdgeS001G038082P03AtanH5 q11EdgeS001G038082P03AtanH4 q11EdgeS001G038082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_92f145214d7598e4 : q11EdgeS001G038082P03AtanH3 = N3.frac (1000097759641696621608022919765252450981379524871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P03AtanH3_exact : hsum (-q11EdgeS001G038082P03AtanDown ^ 2) 3 3 = q11EdgeS001G038082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G038082P03AtanDown = N3.frac (42669345855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42669345855 : Int) * (42669345855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1820673075693605681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P03AtanDown ^ 2) = (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) := pow_two q11EdgeS001G038082P03AtanDown
  have hBridge8 : (q11EdgeS001G038082P03AtanDown ^ 2) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P03AtanDown ^ 2)) = N3.frac (-1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P03AtanH3 = N3.frac (1000097759641696621608022919765252450981379524871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_92f145214d7598e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P03AtanH4 = N3.frac (3308159946258987779312759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5624f4f3801e1bbe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1820673075693605681025 : Int) * (3308159946258987779312759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-669230860471304951001486103884589290296299775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH4) = N3.frac (-669230860471304951001486103884589290296299775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-669230860471304951001486103884589290296299775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1000097759641696621608022919765252450981379524871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH4)) = N3.frac (1000097759641696621608022919765252450981379524871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1000097759641696621608022919765252450981379524871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1000097759641696621608022919765252450981379524871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH4)) = q11EdgeS001G038082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P03AtanDown ^ 2) 3 2 q11EdgeS001G038082P03AtanH4 q11EdgeS001G038082P03AtanH3 q11EdgeS001G038082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ead41e5cde44e951 : q11EdgeS001G038082P03AtanH2 = N3.frac (2116633619491287985660164574185242064725205853995064495373721756528819293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P03AtanH2_exact : hsum (-q11EdgeS001G038082P03AtanDown ^ 2) 2 4 = q11EdgeS001G038082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G038082P03AtanDown = N3.frac (42669345855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42669345855 : Int) * (42669345855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1820673075693605681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P03AtanDown ^ 2) = (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) := pow_two q11EdgeS001G038082P03AtanDown
  have hBridge8 : (q11EdgeS001G038082P03AtanDown ^ 2) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P03AtanDown ^ 2)) = N3.frac (-1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P03AtanH2 = N3.frac (2116633619491287985660164574185242064725205853995064495373721756528819293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ead41e5cde44e951
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P03AtanH3 = N3.frac (1000097759641696621608022919765252450981379524871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_92f145214d7598e4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1820673075693605681025 : Int) * (1000097759641696621608022919765252450981379524871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1820851064041132173948046279216354925947141886682912723267140880272775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH3) = N3.frac (-1820851064041132173948046279216354925947141886682912723267140880272775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1820851064041132173948046279216354925947141886682912723267140880272775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2116633619491287985660164574185242064725205853995064495373721756528819293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH3)) = N3.frac (2116633619491287985660164574185242064725205853995064495373721756528819293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2116633619491287985660164574185242064725205853995064495373721756528819293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2116633619491287985660164574185242064725205853995064495373721756528819293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH3)) = q11EdgeS001G038082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P03AtanDown ^ 2) 2 3 q11EdgeS001G038082P03AtanH3 q11EdgeS001G038082P03AtanH2 q11EdgeS001G038082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7d7d0effa9fb45d7 : q11EdgeS001G038082P03AtanH1 = N3.frac (640152631942816820318963554604228919466368365497681326773358232188203297901479290284137810802197) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P03AtanH1_exact : hsum (-q11EdgeS001G038082P03AtanDown ^ 2) 1 5 = q11EdgeS001G038082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G038082P03AtanDown = N3.frac (42669345855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42669345855 : Int) * (42669345855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1820673075693605681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P03AtanDown ^ 2) = (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) := pow_two q11EdgeS001G038082P03AtanDown
  have hBridge8 : (q11EdgeS001G038082P03AtanDown ^ 2) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P03AtanDown ^ 2)) = N3.frac (-1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P03AtanH1 = N3.frac (640152631942816820318963554604228919466368365497681326773358232188203297901479290284137810802197) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7d7d0effa9fb45d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P03AtanH2 = N3.frac (2116633619491287985660164574185242064725205853995064495373721756528819293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ead41e5cde44e951
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1820673075693605681025 : Int) * (2116633619491287985660164574185242064725205853995064495373721756528819293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-770739568423138467138022651527225834658784705801879729091792138191242997826333384152084803065 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH2) = N3.frac (-770739568423138467138022651527225834658784705801879729091792138191242997826333384152084803065) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-770739568423138467138022651527225834658784705801879729091792138191242997826333384152084803065 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (640152631942816820318963554604228919466368365497681326773358232188203297901479290284137810802197 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH2)) = N3.frac (640152631942816820318963554604228919466368365497681326773358232188203297901479290284137810802197) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (640152631942816820318963554604228919466368365497681326773358232188203297901479290284137810802197 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (640152631942816820318963554604228919466368365497681326773358232188203297901479290284137810802197 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH2)) = q11EdgeS001G038082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P03AtanDown ^ 2) 1 4 q11EdgeS001G038082P03AtanH2 q11EdgeS001G038082P03AtanH1 q11EdgeS001G038082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1cbe35fe04271667 : q11EdgeS001G038082P03AtanH0 = N3.frac (193784583648727765215894278451744938281825561383145435287542168119326343296745381836081989001336375177641000918981585273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P03AtanH0_exact : hsum (-q11EdgeS001G038082P03AtanDown ^ 2) 0 6 = q11EdgeS001G038082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G038082P03AtanDown = N3.frac (42669345855) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42669345855 : Int) * (42669345855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1820673075693605681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P03AtanDown ^ 2) = (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) := pow_two q11EdgeS001G038082P03AtanDown
  have hBridge8 : (q11EdgeS001G038082P03AtanDown ^ 2) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P03AtanDown ^ 2)) = N3.frac (-1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P03AtanH0 = N3.frac (193784583648727765215894278451744938281825561383145435287542168119326343296745381836081989001336375177641000918981585273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1cbe35fe04271667
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P03AtanH1 = N3.frac (640152631942816820318963554604228919466368365497681326773358232188203297901479290284137810802197) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7d7d0effa9fb45d7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1820673075693605681025 : Int) * (640152631942816820318963554604228919466368365497681326773358232188203297901479290284137810802197 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-388502887104228342216831161762790549607393741708285892107021776796573593192872056967515102736489100254061817250403975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH1) = N3.frac (-388502887104228342216831161762790549607393741708285892107021776796573593192872056967515102736489100254061817250403975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-388502887104228342216831161762790549607393741708285892107021776796573593192872056967515102736489100254061817250403975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193784583648727765215894278451744938281825561383145435287542168119326343296745381836081989001336375177641000918981585273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH1)) = N3.frac (193784583648727765215894278451744938281825561383145435287542168119326343296745381836081989001336375177641000918981585273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193784583648727765215894278451744938281825561383145435287542168119326343296745381836081989001336375177641000918981585273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193784583648727765215894278451744938281825561383145435287542168119326343296745381836081989001336375177641000918981585273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P03AtanDown ^ 2)) * q11EdgeS001G038082P03AtanH1)) = q11EdgeS001G038082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P03AtanDown ^ 2) 0 5 q11EdgeS001G038082P03AtanH1 q11EdgeS001G038082P03AtanH0 q11EdgeS001G038082P03AtanH1_exact hBridge33
theorem q11EdgeS001G038082P03AtanP0_exact : (q11EdgeS001G038082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G038082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fba7531c327e7aed : q11EdgeS001G038082P03AtanP1 = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P03AtanP1_exact : (q11EdgeS001G038082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G038082P03AtanP1 = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fba7531c327e7aed
  have hBridge2 : q11EdgeS001G038082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P03AtanDown = N3.frac (42669345855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42669345855 : Int) * (42669345855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1820673075693605681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P03AtanDown ^ 2) = (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) := pow_two q11EdgeS001G038082P03AtanDown
  have hBridge10 : (q11EdgeS001G038082P03AtanDown ^ 2) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1820673075693605681025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1820673075693605681025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P03AtanP0 * (q11EdgeS001G038082P03AtanDown ^ 2)) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1820673075693605681025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1820673075693605681025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P03AtanP0 * (q11EdgeS001G038082P03AtanDown ^ 2)) = q11EdgeS001G038082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P03AtanDown ^ 2) 0 q11EdgeS001G038082P03AtanP0 q11EdgeS001G038082P03AtanP1 q11EdgeS001G038082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0111c58aeeec7498 : q11EdgeS001G038082P03AtanP2 = N3.frac (3314850448555614001699600644500154045050625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P03AtanP2_exact : (q11EdgeS001G038082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G038082P03AtanP2 = N3.frac (3314850448555614001699600644500154045050625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0111c58aeeec7498
  have hBridge2 : q11EdgeS001G038082P03AtanP1 = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fba7531c327e7aed
  have hBridge3 : q11EdgeS001G038082P03AtanDown = N3.frac (42669345855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42669345855 : Int) * (42669345855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1820673075693605681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P03AtanDown ^ 2) = (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) := pow_two q11EdgeS001G038082P03AtanDown
  have hBridge10 : (q11EdgeS001G038082P03AtanDown ^ 2) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1820673075693605681025 : Int) * (1820673075693605681025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3314850448555614001699600644500154045050625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P03AtanP1 * (q11EdgeS001G038082P03AtanDown ^ 2)) = N3.frac (3314850448555614001699600644500154045050625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3314850448555614001699600644500154045050625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3314850448555614001699600644500154045050625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P03AtanP1 * (q11EdgeS001G038082P03AtanDown ^ 2)) = q11EdgeS001G038082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P03AtanDown ^ 2) 1 q11EdgeS001G038082P03AtanP1 q11EdgeS001G038082P03AtanP2 q11EdgeS001G038082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_38804148d364f56b : q11EdgeS001G038082P03AtanP3 = N3.frac (6035258961636078155853910508929954315675068216556622283726890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P03AtanP3_exact : (q11EdgeS001G038082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G038082P03AtanP3 = N3.frac (6035258961636078155853910508929954315675068216556622283726890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_38804148d364f56b
  have hBridge2 : q11EdgeS001G038082P03AtanP2 = N3.frac (3314850448555614001699600644500154045050625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0111c58aeeec7498
  have hBridge3 : q11EdgeS001G038082P03AtanDown = N3.frac (42669345855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42669345855 : Int) * (42669345855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1820673075693605681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P03AtanDown ^ 2) = (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) := pow_two q11EdgeS001G038082P03AtanDown
  have hBridge10 : (q11EdgeS001G038082P03AtanDown ^ 2) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3314850448555614001699600644500154045050625 : Int) * (1820673075693605681025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6035258961636078155853910508929954315675068216556622283726890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P03AtanP2 * (q11EdgeS001G038082P03AtanDown ^ 2)) = N3.frac (6035258961636078155853910508929954315675068216556622283726890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6035258961636078155853910508929954315675068216556622283726890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6035258961636078155853910508929954315675068216556622283726890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P03AtanP2 * (q11EdgeS001G038082P03AtanDown ^ 2)) = q11EdgeS001G038082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P03AtanDown ^ 2) 2 q11EdgeS001G038082P03AtanP2 q11EdgeS001G038082P03AtanP3 q11EdgeS001G038082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6a95b8044f0c77c5 : q11EdgeS001G038082P03AtanP4 = N3.frac (10988233496289355349206694834569492572485412457818854927884648593985502622058812890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P03AtanP4_exact : (q11EdgeS001G038082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G038082P03AtanP4 = N3.frac (10988233496289355349206694834569492572485412457818854927884648593985502622058812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6a95b8044f0c77c5
  have hBridge2 : q11EdgeS001G038082P03AtanP3 = N3.frac (6035258961636078155853910508929954315675068216556622283726890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_38804148d364f56b
  have hBridge3 : q11EdgeS001G038082P03AtanDown = N3.frac (42669345855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42669345855 : Int) * (42669345855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1820673075693605681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P03AtanDown ^ 2) = (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) := pow_two q11EdgeS001G038082P03AtanDown
  have hBridge10 : (q11EdgeS001G038082P03AtanDown ^ 2) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6035258961636078155853910508929954315675068216556622283726890625 : Int) * (1820673075693605681025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10988233496289355349206694834569492572485412457818854927884648593985502622058812890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P03AtanP3 * (q11EdgeS001G038082P03AtanDown ^ 2)) = N3.frac (10988233496289355349206694834569492572485412457818854927884648593985502622058812890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10988233496289355349206694834569492572485412457818854927884648593985502622058812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10988233496289355349206694834569492572485412457818854927884648593985502622058812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P03AtanP3 * (q11EdgeS001G038082P03AtanDown ^ 2)) = q11EdgeS001G038082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P03AtanDown ^ 2) 3 q11EdgeS001G038082P03AtanP3 q11EdgeS001G038082P03AtanP4 q11EdgeS001G038082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_156e80024c12d2b6 : q11EdgeS001G038082P03AtanP5 = N3.frac (20005980876128642870863347022486990607357598900647786079214112359247120514998504961573883524480001962890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P03AtanP5_exact : (q11EdgeS001G038082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G038082P03AtanP5 = N3.frac (20005980876128642870863347022486990607357598900647786079214112359247120514998504961573883524480001962890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_156e80024c12d2b6
  have hBridge2 : q11EdgeS001G038082P03AtanP4 = N3.frac (10988233496289355349206694834569492572485412457818854927884648593985502622058812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6a95b8044f0c77c5
  have hBridge3 : q11EdgeS001G038082P03AtanDown = N3.frac (42669345855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42669345855 : Int) * (42669345855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1820673075693605681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P03AtanDown ^ 2) = (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) := pow_two q11EdgeS001G038082P03AtanDown
  have hBridge10 : (q11EdgeS001G038082P03AtanDown ^ 2) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10988233496289355349206694834569492572485412457818854927884648593985502622058812890625 : Int) * (1820673075693605681025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (20005980876128642870863347022486990607357598900647786079214112359247120514998504961573883524480001962890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P03AtanP4 * (q11EdgeS001G038082P03AtanDown ^ 2)) = N3.frac (20005980876128642870863347022486990607357598900647786079214112359247120514998504961573883524480001962890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20005980876128642870863347022486990607357598900647786079214112359247120514998504961573883524480001962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (20005980876128642870863347022486990607357598900647786079214112359247120514998504961573883524480001962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P03AtanP4 * (q11EdgeS001G038082P03AtanDown ^ 2)) = q11EdgeS001G038082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P03AtanDown ^ 2) 4 q11EdgeS001G038082P03AtanP4 q11EdgeS001G038082P03AtanP5 q11EdgeS001G038082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_40956e1fd8add013 : q11EdgeS001G038082P03AtanP6 = N3.frac (36424350734008592301431931432177666277836872324478069933977550509637778592664380129867266116936137887633089127885963730712890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P03AtanP6_exact : (q11EdgeS001G038082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G038082P03AtanP6 = N3.frac (36424350734008592301431931432177666277836872324478069933977550509637778592664380129867266116936137887633089127885963730712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_40956e1fd8add013
  have hBridge2 : q11EdgeS001G038082P03AtanP5 = N3.frac (20005980876128642870863347022486990607357598900647786079214112359247120514998504961573883524480001962890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_156e80024c12d2b6
  have hBridge3 : q11EdgeS001G038082P03AtanDown = N3.frac (42669345855) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42669345855 : Int) * (42669345855 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1820673075693605681025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P03AtanDown ^ 2) = (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanDown) := pow_two q11EdgeS001G038082P03AtanDown
  have hBridge10 : (q11EdgeS001G038082P03AtanDown ^ 2) = N3.frac (1820673075693605681025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20005980876128642870863347022486990607357598900647786079214112359247120514998504961573883524480001962890625 : Int) * (1820673075693605681025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (36424350734008592301431931432177666277836872324478069933977550509637778592664380129867266116936137887633089127885963730712890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P03AtanP5 * (q11EdgeS001G038082P03AtanDown ^ 2)) = N3.frac (36424350734008592301431931432177666277836872324478069933977550509637778592664380129867266116936137887633089127885963730712890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36424350734008592301431931432177666277836872324478069933977550509637778592664380129867266116936137887633089127885963730712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (36424350734008592301431931432177666277836872324478069933977550509637778592664380129867266116936137887633089127885963730712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P03AtanP5 * (q11EdgeS001G038082P03AtanDown ^ 2)) = q11EdgeS001G038082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P03AtanDown ^ 2) 5 q11EdgeS001G038082P03AtanP5 q11EdgeS001G038082P03AtanP6 q11EdgeS001G038082P03AtanP5_exact hBridge19
def q11EdgeS001G038082P03AtanSeries : QI := ⟨((32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005 : Rat) / (1001 * 2 ^ 507)), ((32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G038082P03AtanShifted : QI := ⟨((32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005 : Rat) / (1001 * 2 ^ 507)), ((32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G038082P03AtanPositive : QI := ⟨((59730982066567580974587699668774294315167041961780509237810201573860504977871658406582660984996463551022016555005342187159775970585351000506209022290659316950184922233469 : Rat) / (95462799072265625 * 2 ^ 507)), ((59730982066603982078875550204922708932844530772404550554460772713919931255990210808878819255537713730208301881009893333722229084475097958224033729663715032149243873412483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G038082P03AtanValue : QI := ⟨((820970440363 : Rat) / 549755813888), ((205242610091 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_602ad6bd8d452d27 : q11EdgeS001G038082P03AtanSeries.lo = N3.frac (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f49ea45a76e9a5e : q11EdgeS001G038082P03AtanSeries.hi = N3.frac (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P03AtanSeries_exact : atser q11EdgeS001G038082P03AtanRatio = q11EdgeS001G038082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082P03AtanRatio q11EdgeS001G038082P03AtanDown q11EdgeS001G038082P03AtanUp q11EdgeS001G038082P03AtanH0 q11EdgeS001G038082P03AtanP6 q11EdgeS001G038082P03AtanSeries
    q11EdgeS001G038082P03AtanDown_exact q11EdgeS001G038082P03AtanUp_exact q11EdgeS001G038082P03AtanH0_exact q11EdgeS001G038082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P03AtanDown = N3.frac (42669345855) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G038082P03AtanUp = N3.frac (85338691711) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G038082P03AtanH0 = N3.frac (193784583648727765215894278451744938281825561383145435287542168119326343296745381836081989001336375177641000918981585273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1cbe35fe04271667
  have hBridge7 : q11EdgeS001G038082P03AtanP6 = N3.frac (36424350734008592301431931432177666277836872324478069933977550509637778592664380129867266116936137887633089127885963730712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_40956e1fd8add013
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (42669345855 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42669345855 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (42669345855 : Int) * (193784583648727765215894278451744938281825561383145435287542168119326343296745381836081989001336375177641000918981585273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (8268661421074742844738231710373178699792844339436964746048658144380090651741289593437817306834327849646800931240398096389811593415 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanH0) = N3.frac (8268661421074742844738231710373178699792844339436964746048658144380090651741289593437817306834327849646800931240398096389811593415) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42669345855 : Int) * (36424350734008592301431931432177666277836872324478069933977550509637778592664380129867266116936137887633089127885963730712890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1554203219013235735451489494020234318215792026484632548375765118501465885544311601700496193186870940475385407339806511425774415784912109375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanP6) = N3.frac (1554203219013235735451489494020234318215792026484632548375765118501465885544311601700496193186870940475385407339806511425774415784912109375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1554203219013235735451489494020234318215792026484632548375765118501465885544311601700496193186870940475385407339806511425774415784912109375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1554203219013235735451489494020234318215792026484632548375765118501465885544311601700496193186870940475385407339806511425774415784912109375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanP6) / (13 : Rat)) = N3.frac (1554203219013235735451489494020234318215792026484632548375765118501465885544311601700496193186870940475385407339806511425774415784912109375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((8268661421074742844738231710373178699792844339436964746048658144380090651741289593437817306834327849646800931240398096389811593415 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1554203219013235735451489494020234318215792026484632548375765118501465885544311601700496193186870940475385407339806511425774415784912109375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanH0) - ((q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanP6) / (13 : Rat))) = N3.frac (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((8268661421074742844738231710373178699792844339436964746048658144380090651741289593437817306834327849646800931240398096389811593415 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1554203219013235735451489494020234318215792026484632548375765118501465885544311601700496193186870940475385407339806511425774415784912109375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (32487644428163225345233811317635722212205106456586698199713586726430864024560203568472437916942789012983972893304244899914082325995682756081750301487072755 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanH0) + ((q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanP6) / (13 : Rat))) = N3.frac (32487644428163225345233811317635722212205106456586698199713586726430864024560203568472437916942789012983972893304244899914082325995682756081750301487072755) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((85338691711 : Int) * 549755813888 - (42669345855 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G038082P03AtanUp - q11EdgeS001G038082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((32487644428163225345233811317635722212205106456586698199713586726430864024560203568472437916942789012983972893304244899914082325995682756081750301487072755 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanH0) + ((q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P03AtanUp - q11EdgeS001G038082P03AtanDown)) = N3.frac (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082P03AtanSeries.lo = N3.frac (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_602ad6bd8d452d27
  have hBridge52 : q11EdgeS001G038082P03AtanSeries.hi = N3.frac (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f49ea45a76e9a5e
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanH0) - ((q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanP6) / (13 : Rat))) = q11EdgeS001G038082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanH0) + ((q11EdgeS001G038082P03AtanDown * q11EdgeS001G038082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P03AtanUp - q11EdgeS001G038082P03AtanDown)) = q11EdgeS001G038082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_df65adbe36175a68 : q11EdgeS001G038082P03AtanShifted.lo = N3.frac (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2482dc1d41b539aa : q11EdgeS001G038082P03AtanShifted.hi = N3.frac (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P03AtanShifted_exact : atanS q11EdgeS001G038082P03AtanReduced = q11EdgeS001G038082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082P03AtanReduced q11EdgeS001G038082P03AtanRatio q11EdgeS001G038082P03AtanIndex q11EdgeS001G038082P03AtanSeries q11EdgeS001G038082P03AtanShifted
    q11EdgeS001G038082P03AtanIndex_exact q11EdgeS001G038082P03AtanRatio_exact q11EdgeS001G038082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P03AtanSeries.lo = N3.frac (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_602ad6bd8d452d27
  have hBridge5 : q11EdgeS001G038082P03AtanSeries.hi = N3.frac (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f49ea45a76e9a5e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G038082P03AtanSeries.lo) = N3.frac (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G038082P03AtanSeries.hi) = N3.frac (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G038082P03AtanShifted.lo = N3.frac (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df65adbe36175a68
  have hBridge17 : q11EdgeS001G038082P03AtanShifted.hi = N3.frac (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2482dc1d41b539aa
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G038082P03AtanSeries.lo) = q11EdgeS001G038082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G038082P03AtanSeries.hi) = q11EdgeS001G038082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G038082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a215f88e348b35ed : q11EdgeS001G038082P03AtanPositive.lo = N3.frac (59730982066567580974587699668774294315167041961780509237810201573860504977871658406582660984996463551022016555005342187159775970585351000506209022290659316950184922233469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e23cae0a40b892e9 : q11EdgeS001G038082P03AtanPositive.hi = N3.frac (59730982066603982078875550204922708932844530772404550554460772713919931255990210808878819255537713730208301881009893333722229084475097958224033729663715032149243873412483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G038082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P03AtanPositive_exact : atanP q11EdgeS001G038082P03AtanMagnitude = q11EdgeS001G038082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082P03AtanMagnitude q11EdgeS001G038082P03AtanReduced q11EdgeS001G038082P03AtanShifted q11EdgeS001G038082P03AtanPositive
    q11EdgeS001G038082P03AtanReduced_exact q11EdgeS001G038082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P03AtanMagnitude = N3.frac (555807194502685220079) (43139024293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (43139024293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43139024293749999999 rfl
  have hInt7 : (1 : Int) * 43139024293750000000 < (555807194502685220079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512668170208935220078 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082P03AtanShifted.lo = N3.frac (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df65adbe36175a68
  have hBridge24 : q11EdgeS001G038082P03AtanShifted.hi = N3.frac (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2482dc1d41b539aa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (32487644428544679239138389958213478416675682564015207323347331370230914820041770598569921484538055908634187183237226681902916313973996162289632085372765683 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59730982066567580974587699668774294315167041961780509237810201573860504977871658406582660984996463551022016555005342187159775970585351000506209022290659316950184922233469 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P03AtanShifted.hi) = N3.frac (59730982066567580974587699668774294315167041961780509237810201573860504977871658406582660984996463551022016555005342187159775970585351000506209022290659316950184922233469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (32487644428162985997938083279332462682823027340501692967741508093018414156731954342726064092956127136570222115179411690561351995792923186821719425022229005 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59730982066603982078875550204922708932844530772404550554460772713919931255990210808878819255537713730208301881009893333722229084475097958224033729663715032149243873412483 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P03AtanShifted.lo) = N3.frac (59730982066603982078875550204922708932844530772404550554460772713919931255990210808878819255537713730208301881009893333722229084475097958224033729663715032149243873412483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082P03AtanPositive.lo = N3.frac (59730982066567580974587699668774294315167041961780509237810201573860504977871658406582660984996463551022016555005342187159775970585351000506209022290659316950184922233469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a215f88e348b35ed
  have hBridge46 : q11EdgeS001G038082P03AtanPositive.hi = N3.frac (59730982066603982078875550204922708932844530772404550554460772713919931255990210808878819255537713730208301881009893333722229084475097958224033729663715032149243873412483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e23cae0a40b892e9
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (59730982066567580974587699668774294315167041961780509237810201573860504977871658406582660984996463551022016555005342187159775970585351000506209022290659316950184922233469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59730982066567580974587699668774294315167041961780509237810201573860504977871658406582660984996463551022016555005342187159775970585351000506209022290659316950184922233469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P03AtanShifted.hi) = q11EdgeS001G038082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (59730982066603982078875550204922708932844530772404550554460772713919931255990210808878819255537713730208301881009893333722229084475097958224033729663715032149243873412483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59730982066603982078875550204922708932844530772404550554460772713919931255990210808878819255537713730208301881009893333722229084475097958224033729663715032149243873412483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P03AtanShifted.lo) = q11EdgeS001G038082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082P03AtanValue_exact : atanI q11EdgeS001G038082P03AtanArgument = q11EdgeS001G038082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082P03AtanArgument q11EdgeS001G038082P03AtanMagnitude q11EdgeS001G038082P03AtanPositive q11EdgeS001G038082P03AtanValue
    q11EdgeS001G038082P03AtanMagnitude_exact q11EdgeS001G038082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P03AtanArgument = N3.frac (555807194502685220079) (43139024293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (43139024293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43139024293749999999 rfl
  have hInt7 : (0 : Int) * 43139024293750000000 ≤ (555807194502685220079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555807194502685220079 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P03AtanPositive.lo = N3.frac (59730982066567580974587699668774294315167041961780509237810201573860504977871658406582660984996463551022016555005342187159775970585351000506209022290659316950184922233469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a215f88e348b35ed
  have hBridge10 : q11EdgeS001G038082P03AtanPositive.hi = N3.frac (59730982066603982078875550204922708932844530772404550554460772713919931255990210808878819255537713730208301881009893333722229084475097958224033729663715032149243873412483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e23cae0a40b892e9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1641940880726 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (59730982066567580974587699668774294315167041961780509237810201573860504977871658406582660984996463551022016555005342187159775970585351000506209022290659316950184922233469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29953807186541289198643783865666149374229547688409503218527945873288303971991310522565578097824647374838407995607703020124297589040937064443214435825331749133473697234944 rfl
  have hInt13 : (59730982066567580974587699668774294315167041961780509237810201573860504977871658406582660984996463551022016555005342187159775970585351000506209022290659316950184922233469 : Int) * 1099511627776 < ((1641940880726 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10044532638947456063602345120227731868066090593928239143200260418999659043158582414911879939507262553238222507464655757710498233742647877529220331227468250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G038082P03AtanPositive.lo) = N3.frac (1641940880726) 1099511627776 := root129_rdn_cert (1641940880726 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1641940880728 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (59730982066603982078875550204922708932844530772404550554460772713919931255990210808878819255537713730208301881009893333722229084475097958224033729663715032149243873412483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29978904789431020197135340684100694893199779836019487263627608007799183510245597659223093131656991376808631033665314338885094243326642216050137970429703023354471207927807 rfl
  have hInt17 : (59730982066603982078875550204922708932844530772404550554460772713919931255990210808878819255537713730208301881009893333722229084475097958224033729663715032149243873412483 : Int) * 1099511627776 ≤ (1641940880728 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10019435036057725065110788301793186349095858446318255098100598284488779504904295278254364905674918551267999469407044438949701579456942725922296796623096976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G038082P03AtanPositive.hi) = N3.frac (1641940880728) 1099511627776 := root129_rup_cert (1641940880728 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082P03AtanValue.lo = N3.frac (820970440363) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G038082P03AtanValue.hi = N3.frac (205242610091) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1641940880726 : Int) * 549755813888 = (820970440363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082P03AtanPositive.lo) = q11EdgeS001G038082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1641940880728 : Int) * 137438953472 = (205242610091 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082P03AtanPositive.hi) = q11EdgeS001G038082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082P03 : EV := ⟨⟨((-601892792571 : Rat) / 1099511627776), ((-150473198141 : Rat) / 274877906944)⟩, ⟨((1264862171567 : Rat) / 2199023255552), ((1264862171573 : Rat) / 2199023255552)⟩, ⟨((820970440363 : Rat) / 549755813888), ((205242610091 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G038082P03AtU_exact : edge q11EdgeS001G038082P03U q11EdgeS001G038082Y = q11EdgeS001G038082P03 := by
  refine q11Edge082_exact q11EdgeS001G038082P03U q11EdgeS001G038082Y q11EdgeS001G038082P03LogArgument q11EdgeS001G038082P03AtanArgument q11EdgeS001G038082P03LogValue q11EdgeS001G038082P03AtanValue q11EdgeS001G038082P03
    q11EdgeS001G038082P03LogArgument_exact q11EdgeS001G038082P03AtanArgument_exact q11EdgeS001G038082P03LogValue_exact q11EdgeS001G038082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P03U = N3.frac (555807194502685220079) (313635585006856011250) := rfl
  have hBridge5 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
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
  have hInt17 : 0 < (313635585006856011250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313635585006856011249 rfl
  have hInt18 : (0 : Int) * 313635585006856011250 ≤ (555807194502685220079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555807194502685220079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082P03LogValue.lo = N3.frac (1264862171567) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G038082P03LogValue.hi = N3.frac (1264862171573) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1264862171567 : Int) * (2199023255552 : Int) = (1264862171567 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P03LogValue.lo) = N3.frac (1264862171567) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1264862171573 : Int) * (2199023255552 : Int) = (1264862171573 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P03LogValue.hi) = N3.frac (1264862171573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082P03AtanValue.lo = N3.frac (820970440363) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G038082P03AtanValue.hi = N3.frac (205242610091) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1264862171567 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-934161083985 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P03LogValue.lo) - (1 : Rat)) = N3.frac (-934161083985) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313635585006856011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137938389039746509219815227392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (555807194502685220079 : Int) * (-934161083985 : Int) * (137938389039746509219815227392000 : Int) = (-103842690260658031636447385466963 : Int) * 313635585006856011250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P03LogValue.lo) - (1 : Rat))) = N3.frac (-103842690260658031636447385466963) (137938389039746509219815227392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (820970440363 : Int) * (2155287328746039206559612928 : Int) = (442698297140876157107890625 : Int) * 250908468005484809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082P03AtanValue.lo) = N3.frac (442698297140876157107890625) (2155287328746039206559612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137938389039746509219815227392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137938389039746509219815227392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-103842690260658031636447385466963 : Int) * 2155287328746039206559612928 + (442698297140876157107890625 : Int) * 137938389039746509219815227392000) * (137938389039746509219815227392000 : Int) = (-75509999243641957581542385466963 : Int) * 137938389039746509219815227392000 * 2155287328746039206559612928 := rfl
  have hBridge57 : ((q11EdgeS001G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P03AtanValue.lo)) = N3.frac (-75509999243641957581542385466963) (137938389039746509219815227392000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1264862171573 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-934161083979 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P03LogValue.hi) - (1 : Rat)) = N3.frac (-934161083979) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313635585006856011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (689691945198732546099076136960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (555807194502685220079 : Int) * (-934161083979 : Int) * (689691945198732546099076136960000 : Int) = (-519213451299955315015220816014341 : Int) * 313635585006856011250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P03LogValue.hi) - (1 : Rat))) = N3.frac (-519213451299955315015220816014341) (689691945198732546099076136960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538821832186509801639903232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (205242610091 : Int) * (538821832186509801639903232 : Int) = (110674574285353848727890625 : Int) * 250908468005484809 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082P03AtanValue.hi) = N3.frac (110674574285353848727890625) (538821832186509801639903232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (689691945198732546099076136960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538821832186509801639903232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (689691945198732546099076136960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-519213451299955315015220816014341 : Int) * 538821832186509801639903232 + (110674574285353848727890625 : Int) * 689691945198732546099076136960000) * (689691945198732546099076136960000 : Int) = (-377549996214702388643520816014341 : Int) * 689691945198732546099076136960000 * 538821832186509801639903232 := rfl
  have hBridge77 : ((q11EdgeS001G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P03AtanValue.hi)) = N3.frac (-377549996214702388643520816014341) (689691945198732546099076136960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137938389039746509219815227392000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-601892792571 : Int) * 137938389039746509219815227392000 ≤ (-75509999243641957581542385466963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136747949250773206081719303667712 rfl
  have hInt80 : (-75509999243641957581542385466963 : Int) * 1099511627776 < ((-601892792571 : Int)+1) * 137938389039746509219815227392000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190439788973303138095923724287 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P03AtanValue.lo))) = N3.frac (-601892792571) 1099511627776 := root129_rdn_cert (-601892792571 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (689691945198732546099076136960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-601892792564 : Int)-1) * 689691945198732546099076136960000 < (-377549996214702388643520816014341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402014349292584229738928232464383 rfl
  have hInt84 : (-377549996214702388643520816014341 : Int) * 1099511627776 ≤ (-601892792564 : Int) * 689691945198732546099076136960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287677595906148316360147904495616 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P03AtanValue.hi))) = N3.frac (-601892792564) 1099511627776 := root129_rup_cert (-601892792564 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082P03.g.lo = N3.frac (-601892792571) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-601892792571 : Int) * 1099511627776 = (-601892792571 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P03AtanValue.lo))) = q11EdgeS001G038082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082P03.g.hi = N3.frac (-150473198141) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-601892792564 : Int) * 274877906944 = (-150473198141 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P03AtanValue.hi))) = q11EdgeS001G038082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082P03.l.lo = N3.frac (1264862171567) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1264862171567 : Int) * 2199023255552 = (1264862171567 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P03LogValue.lo) = q11EdgeS001G038082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082P03.l.hi = N3.frac (1264862171573) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1264862171573 : Int) * 2199023255552 = (1264862171573 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P03LogValue.hi) = q11EdgeS001G038082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082P03.a.lo = N3.frac (820970440363) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (820970440363 : Int) * 549755813888 = (820970440363 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G038082P03AtanValue.lo = q11EdgeS001G038082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082P03.a.hi = N3.frac (205242610091) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (205242610091 : Int) * 137438953472 = (205242610091 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G038082P03AtanValue.hi = q11EdgeS001G038082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082P03_exact : edge (q11EdgeS001G038082X - pinnedEdge 3) q11EdgeS001G038082Y = q11EdgeS001G038082P03 := by
  rw [q11EdgeS001G038082P03U_exact]
  exact q11EdgeS001G038082P03AtU_exact

end Li2Lean.P0.Q11Data
end
