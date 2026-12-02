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
def q11EdgeS001G038082P05U : Rat := ((954796596501942434533 : Rat) / 627271170013712022500)
def q11EdgeS001G038082P05LogArgument : Rat := ((919080442359760082757224956920914990928089 : Rat) / 393469120730371212793470669561040506250000)
def q11EdgeS001G038082P05AtanArgument : Rat := ((954796596501942434533 : Rat) / 86278048587500000000)
theorem q11EdgeS001G038082P05U_exact : q11EdgeS001G038082X - pinnedEdge 5 = q11EdgeS001G038082P05U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007317740527880908441 : Int) * 32 - (28 : Int) * 1254542340027424045000) * (627271170013712022500 : Int) = (954796596501942434533 : Int) * 1254542340027424045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G038082X - pinnedEdge 5) = N3.frac (954796596501942434533) (627271170013712022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G038082P05U = N3.frac (954796596501942434533) (627271170013712022500) := rfl
  have hInt9 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (954796596501942434533 : Int) * 627271170013712022500 = (954796596501942434533 : Int) * 627271170013712022500 := rfl
  have hBridge12 : (q11EdgeS001G038082X - pinnedEdge 5) = q11EdgeS001G038082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G038082P05LogArgument_exact : q11EdgeS001G038082P05U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082P05LogArgument := by
  have hBridge1 : q11EdgeS001G038082P05U = N3.frac (954796596501942434533) (627271170013712022500) := rfl
  have hInt2 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954796596501942434533 : Int) * (954796596501942434533 : Int) * (393469120730371212793470669561040506250000 : Int) = (911636540691693072012068706920914990928089 : Int) * 627271170013712022500 * 627271170013712022500 := rfl
  have hBridge6 : (q11EdgeS001G038082P05U * q11EdgeS001G038082P05U) = N3.frac (911636540691693072012068706920914990928089) (393469120730371212793470669561040506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P05U ^ 2) = (q11EdgeS001G038082P05U * q11EdgeS001G038082P05U) := pow_two q11EdgeS001G038082P05U
  have hBridge8 : (q11EdgeS001G038082P05U ^ 2) = N3.frac (911636540691693072012068706920914990928089) (393469120730371212793470669561040506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt10 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34511219435000000 : Int) * (34511219435000000 : Int) * (62955059316859394046955307129766481 : Int) = (1191024266890721719225000000000000 : Int) * 250908468005484809 * 250908468005484809 := rfl
  have hBridge14 : (q11EdgeS001G038082Y * q11EdgeS001G038082Y) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G038082Y ^ 2) = (q11EdgeS001G038082Y * q11EdgeS001G038082Y) := pow_two q11EdgeS001G038082Y
  have hBridge16 : (q11EdgeS001G038082Y ^ 2) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := hBridge15.trans hBridge14
  have hInt17 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((911636540691693072012068706920914990928089 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 393469120730371212793470669561040506250000) * (393469120730371212793470669561040506250000 : Int) = (919080442359760082757224956920914990928089 : Int) * 393469120730371212793470669561040506250000 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082P05U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (919080442359760082757224956920914990928089) (393469120730371212793470669561040506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082P05LogArgument = N3.frac (919080442359760082757224956920914990928089) (393469120730371212793470669561040506250000) := rfl
  have hInt23 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (919080442359760082757224956920914990928089 : Int) * 393469120730371212793470669561040506250000 = (919080442359760082757224956920914990928089 : Int) * 393469120730371212793470669561040506250000 := rfl
  have hBridge26 : ((q11EdgeS001G038082P05U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082P05AtanArgument_exact : q11EdgeS001G038082P05U / q11EdgeS001G038082Y = q11EdgeS001G038082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G038082P05U = N3.frac (954796596501942434533) (627271170013712022500) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86278048587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (954796596501942434533 : Int) * 250908468005484809 * (86278048587500000000 : Int) = (954796596501942434533 : Int) * 627271170013712022500 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082P05U / q11EdgeS001G038082Y) = N3.frac (954796596501942434533) (86278048587500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082P05AtanArgument = N3.frac (954796596501942434533) (86278048587500000000) := rfl
  have hInt10 : (86278048587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (86278048587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (954796596501942434533 : Int) * 86278048587500000000 = (954796596501942434533 : Int) * 86278048587500000000 := rfl
  have hBridge13 : (q11EdgeS001G038082P05U / q11EdgeS001G038082Y) = q11EdgeS001G038082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082P05LogK : Int := 1
def q11EdgeS001G038082P05LogDown : Rat := ((1284140965573 : Rat) / 1099511627776)
def q11EdgeS001G038082P05LogUp : Rat := ((642070482787 : Rat) / 549755813888)
def q11EdgeS001G038082P05LogY : Rat := ((184629337797 : Rat) / 2383652593349)
theorem q11EdgeS001G038082P05LogK_exact : logRed q11EdgeS001G038082P05LogArgument = q11EdgeS001G038082P05LogK := by
  have hBridge1 : q11EdgeS001G038082P05LogArgument = N3.frac (919080442359760082757224956920914990928089) (393469120730371212793470669561040506250000) := rfl
  have hInt2 : (393469120730371212793470669561040506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-167483299183290050187764857458898416365191 : Int) * 919080442359760082757224956920914990928089 + (391213990097923891729579961773948728501687 : Int) * 393469120730371212793470669561040506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082P05LogArgument.num = (919080442359760082757224956920914990928089 : Int) ∧ q11EdgeS001G038082P05LogArgument.den = (393469120730371212793470669561040506250000 : Nat) := N3.canonical hInt2 (-167483299183290050187764857458898416365191) (391213990097923891729579961773948728501687) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 919080442359760082757224956920914990928089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (919080442359760082757224956920914990928089 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 919080442359760082757224956920914990928089 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 393469120730371212793470669561040506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (393469120730371212793470669561040506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 393469120730371212793470669561040506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (786938241460742425586941339122081012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (919080442359760082757224956920914990928089 : Int) * 1 * (786938241460742425586941339122081012500000 : Int) = (919080442359760082757224956920914990928089 : Int) * 393469120730371212793470669561040506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G038082P05LogArgument / pow2z (1 : Int)) = N3.frac (919080442359760082757224956920914990928089) (786938241460742425586941339122081012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (786938241460742425586941339122081012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786938241460742425586941339122081012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (919080442359760082757224956920914990928089 : Int) * 3 ≤ (4 : Int) * 786938241460742425586941339122081012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 390511638763689454076090485725579077215733 rfl
  have hBridge42 : (q11EdgeS001G038082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (786938241460742425586941339122081012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786938241460742425586941339122081012499999 rfl
  have hInt45 : (2 : Int) * 786938241460742425586941339122081012500000 ≤ (919080442359760082757224956920914990928089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1183364844157795397097792192518582947784267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G038082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G038082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 919080442359760082757224956920914990928089 : Int) - (Nat.log2 393469120730371212793470669561040506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G038082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G038082P05LogDown_exact : rdn (q11EdgeS001G038082P05LogArgument / pow2z q11EdgeS001G038082P05LogK) = q11EdgeS001G038082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G038082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P05LogArgument = N3.frac (919080442359760082757224956920914990928089) (393469120730371212793470669561040506250000) := rfl
  have hInt10 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (786938241460742425586941339122081012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (919080442359760082757224956920914990928089 : Int) * 1 * (786938241460742425586941339122081012500000 : Int) = (919080442359760082757224956920914990928089 : Int) * 393469120730371212793470669561040506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P05LogArgument / pow2z q11EdgeS001G038082P05LogK) = N3.frac (919080442359760082757224956920914990928089) (786938241460742425586941339122081012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (786938241460742425586941339122081012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1284140965573 : Int) * 786938241460742425586941339122081012500000 ≤ (919080442359760082757224956920914990928089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 349550826563930128787967057783926688500064 rfl
  have hInt18 : (919080442359760082757224956920914990928089 : Int) * 1099511627776 < ((1284140965573 : Int)+1) * 786938241460742425586941339122081012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437387414896812296798974281338154323999935 rfl
  have hBridge19 : (rdn (q11EdgeS001G038082P05LogArgument / pow2z q11EdgeS001G038082P05LogK)) = N3.frac (1284140965573) 1099511627776 := root129_rdn_cert (1284140965573 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P05LogDown = N3.frac (1284140965573) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284140965573 : Int) * 1099511627776 = (1284140965573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G038082P05LogArgument / pow2z q11EdgeS001G038082P05LogK)) = q11EdgeS001G038082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P05LogUp_exact : rup (q11EdgeS001G038082P05LogArgument / pow2z q11EdgeS001G038082P05LogK) = q11EdgeS001G038082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G038082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P05LogArgument = N3.frac (919080442359760082757224956920914990928089) (393469120730371212793470669561040506250000) := rfl
  have hInt10 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (786938241460742425586941339122081012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (919080442359760082757224956920914990928089 : Int) * 1 * (786938241460742425586941339122081012500000 : Int) = (919080442359760082757224956920914990928089 : Int) * 393469120730371212793470669561040506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P05LogArgument / pow2z q11EdgeS001G038082P05LogK) = N3.frac (919080442359760082757224956920914990928089) (786938241460742425586941339122081012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (786938241460742425586941339122081012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1284140965574 : Int)-1) * 786938241460742425586941339122081012500000 < (919080442359760082757224956920914990928089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349550826563930128787967057783926688500063 rfl
  have hInt18 : (919080442359760082757224956920914990928089 : Int) * 1099511627776 ≤ (1284140965574 : Int) * 786938241460742425586941339122081012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 437387414896812296798974281338154323999936 rfl
  have hBridge19 : (rup (q11EdgeS001G038082P05LogArgument / pow2z q11EdgeS001G038082P05LogK)) = N3.frac (1284140965574) 1099511627776 := root129_rup_cert (1284140965574 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P05LogUp = N3.frac (642070482787) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284140965574 : Int) * 549755813888 = (642070482787 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G038082P05LogArgument / pow2z q11EdgeS001G038082P05LogK)) = q11EdgeS001G038082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P05LogY_exact : logCoordinate q11EdgeS001G038082P05LogDown = q11EdgeS001G038082P05LogY := by
  have hBridge1 : q11EdgeS001G038082P05LogDown = N3.frac (1284140965573) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1284140965573 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (184629337797 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082P05LogDown - (1 : Rat)) = N3.frac (184629337797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1284140965573 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2383652593349 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082P05LogDown + (1 : Rat)) = N3.frac (2383652593349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184629337797 : Int) * 1099511627776 * (2383652593349 : Int) = (184629337797 : Int) * 1099511627776 * (2383652593349 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082P05LogDown - (1 : Rat)) / (q11EdgeS001G038082P05LogDown + (1 : Rat))) = N3.frac (184629337797) (2383652593349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082P05LogDown = ((q11EdgeS001G038082P05LogDown - (1 : Rat)) / (q11EdgeS001G038082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082P05LogDown = N3.frac (184629337797) (2383652593349) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082P05LogY = N3.frac (184629337797) (2383652593349) := rfl
  have hInt23 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184629337797 : Int) * 2383652593349 = (184629337797 : Int) * 2383652593349 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082P05LogDown = q11EdgeS001G038082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082P05LogH0 : Rat := ((2284341898018708464778925761883192542402650567022956213118774314206956154878317154728912589598311478418446694792105707231854252 : Rat) / 2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385)
def q11EdgeS001G038082P05LogH1 : Rat := ((402690731940532435229139764356519591571275815344294122340585736655826572799773785441083470600943849089 : Rat) / 1203720502955026880281116991905371459721259780257577559677142830171567880769605020718376495785950597155)
def q11EdgeS001G038082P05LogH2 : Rat := ((14184508852696776264492325090460849745496838234602018964132405770008846784352 : Rat) / 70618499391295354873714635030162645579762569171841111204151712244305100549385)
def q11EdgeS001G038082P05LogH3 : Rat := ((356776508091819546748679854079537786082481891587655 : Rat) / 2485779270537873934361924565111312335294923977793277)
def q11EdgeS001G038082P05LogH4 : Rat := ((62806588474951773344712692 : Rat) / 562498168892161902744544299)
def q11EdgeS001G038082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P05LogP1 : Rat := ((34087992375358732813209 : Rat) / 5681799685779413159035801)
def q11EdgeS001G038082P05LogP2 : Rat := ((1161991224182515103427790071794022843284877681 : Rat) / 32282847669323038108596422923523536822011999711601)
def q11EdgeS001G038082P05LogP3 : Rat := ((39609947990167334834744007764737135983915280238898475480112586088329 : Rat) / 183424673743624298373284766312110767739643036809976912218575875959234027401)
def q11EdgeS001G038082P05LogP4 : Rat := ((1350223605077180072894400525257225866319841688049462923219623954420812123430889459131937761 : Rat) / 1042182253640715913663304754896425506252172969919980571149041411403954875125199152137122507173983201)
def q11EdgeS001G038082P05LogP5 : Rat := ((46026411954900295123636803908282394232372664666817259722085251039052107673744181847614184436506076843103026685049 : Rat) / 5921470801260700344027812960581991540868165606223087399009821658040950067952452804059424718223221500969227217183677731579001)
def q11EdgeS001G038082P05LogP6 : Rat := ((1568947979783761288302278785997707029077051000619083706979635606771589121223236811428628758113853526796620054364122116973125225390012241 : Rat) / 33644610937955017080925477524520715770062300205147302460257581813826979135685240206085816040475043690083359798851903222517191082025021073942418814801)
theorem q11EdgeS001G038082P05LogH6_exact : hsum (q11EdgeS001G038082P05LogY ^ 2) 6 0 = q11EdgeS001G038082P05LogH6 := by
  have hBridge1 : q11EdgeS001G038082P05LogY = N3.frac (184629337797) (2383652593349) := rfl
  have hInt2 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184629337797 : Int) * (184629337797 : Int) * (5681799685779413159035801 : Int) = (34087992375358732813209 : Int) * 2383652593349 * 2383652593349 := rfl
  have hBridge6 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) = N3.frac (34087992375358732813209) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P05LogY ^ 2) = (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) := pow_two q11EdgeS001G038082P05LogY
  have hBridge8 : (q11EdgeS001G038082P05LogY ^ 2) = N3.frac (34087992375358732813209) (5681799685779413159035801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082P05LogH5_exact : hsum (q11EdgeS001G038082P05LogY ^ 2) 5 1 = q11EdgeS001G038082P05LogH5 := by
  have hBridge1 : q11EdgeS001G038082P05LogY = N3.frac (184629337797) (2383652593349) := rfl
  have hInt2 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184629337797 : Int) * (184629337797 : Int) * (5681799685779413159035801 : Int) = (34087992375358732813209 : Int) * 2383652593349 * 2383652593349 := rfl
  have hBridge6 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) = N3.frac (34087992375358732813209) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P05LogY ^ 2) = (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) := pow_two q11EdgeS001G038082P05LogY
  have hBridge8 : (q11EdgeS001G038082P05LogY ^ 2) = N3.frac (34087992375358732813209) (5681799685779413159035801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34087992375358732813209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5681799685779413159035801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH6)) = q11EdgeS001G038082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P05LogY ^ 2) 5 0 q11EdgeS001G038082P05LogH6 q11EdgeS001G038082P05LogH5 q11EdgeS001G038082P05LogH6_exact hBridge32
theorem q11EdgeS001G038082P05LogH4_exact : hsum (q11EdgeS001G038082P05LogY ^ 2) 4 2 = q11EdgeS001G038082P05LogH4 := by
  have hBridge1 : q11EdgeS001G038082P05LogY = N3.frac (184629337797) (2383652593349) := rfl
  have hInt2 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184629337797 : Int) * (184629337797 : Int) * (5681799685779413159035801 : Int) = (34087992375358732813209 : Int) * 2383652593349 * 2383652593349 := rfl
  have hBridge6 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) = N3.frac (34087992375358732813209) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P05LogY ^ 2) = (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) := pow_two q11EdgeS001G038082P05LogY
  have hBridge8 : (q11EdgeS001G038082P05LogY ^ 2) = N3.frac (34087992375358732813209) (5681799685779413159035801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P05LogH4 = N3.frac (62806588474951773344712692) (562498168892161902744544299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62499796543573544749393811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34087992375358732813209 : Int) * (1 : Int) * (62499796543573544749393811 : Int) = (34087992375358732813209 : Int) * 5681799685779413159035801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH5) = N3.frac (34087992375358732813209) (62499796543573544749393811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62499796543573544749393811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (562498168892161902744544299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62499796543573544749393811 + (34087992375358732813209 : Int) * 9) * (562498168892161902744544299 : Int) = (62806588474951773344712692 : Int) * 9 * 62499796543573544749393811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH5)) = N3.frac (62806588474951773344712692) (562498168892161902744544299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (562498168892161902744544299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (562498168892161902744544299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62806588474951773344712692 : Int) * 562498168892161902744544299 = (62806588474951773344712692 : Int) * 562498168892161902744544299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH5)) = q11EdgeS001G038082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P05LogY ^ 2) 4 1 q11EdgeS001G038082P05LogH5 q11EdgeS001G038082P05LogH4 q11EdgeS001G038082P05LogH5_exact hBridge32
theorem q11EdgeS001G038082P05LogH3_exact : hsum (q11EdgeS001G038082P05LogY ^ 2) 3 3 = q11EdgeS001G038082P05LogH3 := by
  have hBridge1 : q11EdgeS001G038082P05LogY = N3.frac (184629337797) (2383652593349) := rfl
  have hInt2 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184629337797 : Int) * (184629337797 : Int) * (5681799685779413159035801 : Int) = (34087992375358732813209 : Int) * 2383652593349 * 2383652593349 := rfl
  have hBridge6 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) = N3.frac (34087992375358732813209) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P05LogY ^ 2) = (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) := pow_two q11EdgeS001G038082P05LogY
  have hBridge8 : (q11EdgeS001G038082P05LogY ^ 2) = N3.frac (34087992375358732813209) (5681799685779413159035801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P05LogH3 = N3.frac (356776508091819546748679854079537786082481891587655) (2485779270537873934361924565111312335294923977793277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P05LogH4 = N3.frac (62806588474951773344712692) (562498168892161902744544299) := rfl
  have hInt19 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (562498168892161902744544299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (355111324362553419194560652158758905042131996827611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34087992375358732813209 : Int) * (62806588474951773344712692 : Int) * (355111324362553419194560652158758905042131996827611 : Int) = (237883389895161079159885988682697291478556394292 : Int) * 5681799685779413159035801 * 562498168892161902744544299 := rfl
  have hBridge23 : ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH4) = N3.frac (237883389895161079159885988682697291478556394292) (355111324362553419194560652158758905042131996827611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355111324362553419194560652158758905042131996827611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2485779270537873934361924565111312335294923977793277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 355111324362553419194560652158758905042131996827611 + (237883389895161079159885988682697291478556394292 : Int) * 7) * (2485779270537873934361924565111312335294923977793277 : Int) = (356776508091819546748679854079537786082481891587655 : Int) * 7 * 355111324362553419194560652158758905042131996827611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH4)) = N3.frac (356776508091819546748679854079537786082481891587655) (2485779270537873934361924565111312335294923977793277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2485779270537873934361924565111312335294923977793277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2485779270537873934361924565111312335294923977793277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (356776508091819546748679854079537786082481891587655 : Int) * 2485779270537873934361924565111312335294923977793277 = (356776508091819546748679854079537786082481891587655 : Int) * 2485779270537873934361924565111312335294923977793277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH4)) = q11EdgeS001G038082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P05LogY ^ 2) 3 2 q11EdgeS001G038082P05LogH4 q11EdgeS001G038082P05LogH3 q11EdgeS001G038082P05LogH4_exact hBridge32
theorem q11EdgeS001G038082P05LogH2_exact : hsum (q11EdgeS001G038082P05LogY ^ 2) 2 4 = q11EdgeS001G038082P05LogH2 := by
  have hBridge1 : q11EdgeS001G038082P05LogY = N3.frac (184629337797) (2383652593349) := rfl
  have hInt2 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184629337797 : Int) * (184629337797 : Int) * (5681799685779413159035801 : Int) = (34087992375358732813209 : Int) * 2383652593349 * 2383652593349 := rfl
  have hBridge6 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) = N3.frac (34087992375358732813209) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P05LogY ^ 2) = (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) := pow_two q11EdgeS001G038082P05LogY
  have hBridge8 : (q11EdgeS001G038082P05LogY ^ 2) = N3.frac (34087992375358732813209) (5681799685779413159035801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P05LogH2 = N3.frac (14184508852696776264492325090460849745496838234602018964132405770008846784352) (70618499391295354873714635030162645579762569171841111204151712244305100549385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P05LogH3 = N3.frac (356776508091819546748679854079537786082481891587655) (2485779270537873934361924565111312335294923977793277) := rfl
  have hInt19 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2485779270537873934361924565111312335294923977793277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14123699878259070974742927006032529115952513834368222240830342448861020109877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34087992375358732813209 : Int) * (356776508091819546748679854079537786082481891587655 : Int) * (14123699878259070974742927006032529115952513834368222240830342448861020109877 : Int) = (12161794887541057949879616885664125908864880046759344660412664229565334895 : Int) * 5681799685779413159035801 * 2485779270537873934361924565111312335294923977793277 := rfl
  have hBridge23 : ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH3) = N3.frac (12161794887541057949879616885664125908864880046759344660412664229565334895) (14123699878259070974742927006032529115952513834368222240830342448861020109877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14123699878259070974742927006032529115952513834368222240830342448861020109877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70618499391295354873714635030162645579762569171841111204151712244305100549385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14123699878259070974742927006032529115952513834368222240830342448861020109877 + (12161794887541057949879616885664125908864880046759344660412664229565334895 : Int) * 5) * (70618499391295354873714635030162645579762569171841111204151712244305100549385 : Int) = (14184508852696776264492325090460849745496838234602018964132405770008846784352 : Int) * 5 * 14123699878259070974742927006032529115952513834368222240830342448861020109877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH3)) = N3.frac (14184508852696776264492325090460849745496838234602018964132405770008846784352) (70618499391295354873714635030162645579762569171841111204151712244305100549385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70618499391295354873714635030162645579762569171841111204151712244305100549385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70618499391295354873714635030162645579762569171841111204151712244305100549385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14184508852696776264492325090460849745496838234602018964132405770008846784352 : Int) * 70618499391295354873714635030162645579762569171841111204151712244305100549385 = (14184508852696776264492325090460849745496838234602018964132405770008846784352 : Int) * 70618499391295354873714635030162645579762569171841111204151712244305100549385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH3)) = q11EdgeS001G038082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P05LogY ^ 2) 2 3 q11EdgeS001G038082P05LogH3 q11EdgeS001G038082P05LogH2 q11EdgeS001G038082P05LogH3_exact hBridge32
theorem q11EdgeS001G038082P05LogH1_exact : hsum (q11EdgeS001G038082P05LogY ^ 2) 1 5 = q11EdgeS001G038082P05LogH1 := by
  have hBridge1 : q11EdgeS001G038082P05LogY = N3.frac (184629337797) (2383652593349) := rfl
  have hInt2 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184629337797 : Int) * (184629337797 : Int) * (5681799685779413159035801 : Int) = (34087992375358732813209 : Int) * 2383652593349 * 2383652593349 := rfl
  have hBridge6 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) = N3.frac (34087992375358732813209) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P05LogY ^ 2) = (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) := pow_two q11EdgeS001G038082P05LogY
  have hBridge8 : (q11EdgeS001G038082P05LogY ^ 2) = N3.frac (34087992375358732813209) (5681799685779413159035801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P05LogH1 = N3.frac (402690731940532435229139764356519591571275815344294122340585736655826572799773785441083470600943849089) (1203720502955026880281116991905371459721259780257577559677142830171567880769605020718376495785950597155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P05LogH2 = N3.frac (14184508852696776264492325090460849745496838234602018964132405770008846784352) (70618499391295354873714635030162645579762569171841111204151712244305100549385) := rfl
  have hInt19 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70618499391295354873714635030162645579762569171841111204151712244305100549385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (401240167651675626760372330635123819907086593419192519892380943390522626923201673572792165261983532385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34087992375358732813209 : Int) * (14184508852696776264492325090460849745496838234602018964132405770008846784352 : Int) * (401240167651675626760372330635123819907086593419192519892380943390522626923201673572792165261983532385 : Int) = (483521429618936156255811240465257221396407308367200816068264421767981958857370622763768446320105568 : Int) * 5681799685779413159035801 * 70618499391295354873714635030162645579762569171841111204151712244305100549385 := rfl
  have hBridge23 : ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH2) = N3.frac (483521429618936156255811240465257221396407308367200816068264421767981958857370622763768446320105568) (401240167651675626760372330635123819907086593419192519892380943390522626923201673572792165261983532385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (401240167651675626760372330635123819907086593419192519892380943390522626923201673572792165261983532385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1203720502955026880281116991905371459721259780257577559677142830171567880769605020718376495785950597155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 401240167651675626760372330635123819907086593419192519892380943390522626923201673572792165261983532385 + (483521429618936156255811240465257221396407308367200816068264421767981958857370622763768446320105568 : Int) * 3) * (1203720502955026880281116991905371459721259780257577559677142830171567880769605020718376495785950597155 : Int) = (402690731940532435229139764356519591571275815344294122340585736655826572799773785441083470600943849089 : Int) * 3 * 401240167651675626760372330635123819907086593419192519892380943390522626923201673572792165261983532385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH2)) = N3.frac (402690731940532435229139764356519591571275815344294122340585736655826572799773785441083470600943849089) (1203720502955026880281116991905371459721259780257577559677142830171567880769605020718376495785950597155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1203720502955026880281116991905371459721259780257577559677142830171567880769605020718376495785950597155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1203720502955026880281116991905371459721259780257577559677142830171567880769605020718376495785950597155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (402690731940532435229139764356519591571275815344294122340585736655826572799773785441083470600943849089 : Int) * 1203720502955026880281116991905371459721259780257577559677142830171567880769605020718376495785950597155 = (402690731940532435229139764356519591571275815344294122340585736655826572799773785441083470600943849089 : Int) * 1203720502955026880281116991905371459721259780257577559677142830171567880769605020718376495785950597155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH2)) = q11EdgeS001G038082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P05LogY ^ 2) 1 4 q11EdgeS001G038082P05LogH2 q11EdgeS001G038082P05LogH1 q11EdgeS001G038082P05LogH2_exact hBridge32
theorem q11EdgeS001G038082P05LogH0_exact : hsum (q11EdgeS001G038082P05LogY ^ 2) 0 6 = q11EdgeS001G038082P05LogH0 := by
  have hBridge1 : q11EdgeS001G038082P05LogY = N3.frac (184629337797) (2383652593349) := rfl
  have hInt2 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184629337797 : Int) * (184629337797 : Int) * (5681799685779413159035801 : Int) = (34087992375358732813209 : Int) * 2383652593349 * 2383652593349 := rfl
  have hBridge6 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) = N3.frac (34087992375358732813209) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P05LogY ^ 2) = (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) := pow_two q11EdgeS001G038082P05LogY
  have hBridge8 : (q11EdgeS001G038082P05LogY ^ 2) = N3.frac (34087992375358732813209) (5681799685779413159035801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P05LogH0 = N3.frac (2284341898018708464778925761883192542402650567022956213118774314206956154878317154728912589598311478418446694792105707231854252) (2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P05LogH1 = N3.frac (402690731940532435229139764356519591571275815344294122340585736655826572799773785441083470600943849089) (1203720502955026880281116991905371459721259780257577559677142830171567880769605020718376495785950597155) := rfl
  have hInt19 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1203720502955026880281116991905371459721259780257577559677142830171567880769605020718376495785950597155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34087992375358732813209 : Int) * (402690731940532435229139764356519591571275815344294122340585736655826572799773785441083470600943849089 : Int) * (2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385 : Int) = (4575639533338832328217772059125799168406808627067564499992975861190378716622825166034073082371200545294216176389780573938867 : Int) * 5681799685779413159035801 * 1203720502955026880281116991905371459721259780257577559677142830171567880769605020718376495785950597155 := rfl
  have hBridge23 : ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH1) = N3.frac (4575639533338832328217772059125799168406808627067564499992975861190378716622825166034073082371200545294216176389780573938867) (2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385 + (4575639533338832328217772059125799168406808627067564499992975861190378716622825166034073082371200545294216176389780573938867 : Int) * 1) * (2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385 : Int) = (2284341898018708464778925761883192542402650567022956213118774314206956154878317154728912589598311478418446694792105707231854252 : Int) * 1 * 2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH1)) = N3.frac (2284341898018708464778925761883192542402650567022956213118774314206956154878317154728912589598311478418446694792105707231854252) (2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2284341898018708464778925761883192542402650567022956213118774314206956154878317154728912589598311478418446694792105707231854252 : Int) * 2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385 = (2284341898018708464778925761883192542402650567022956213118774314206956154878317154728912589598311478418446694792105707231854252 : Int) * 2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P05LogY ^ 2) * q11EdgeS001G038082P05LogH1)) = q11EdgeS001G038082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P05LogY ^ 2) 0 5 q11EdgeS001G038082P05LogH1 q11EdgeS001G038082P05LogH0 q11EdgeS001G038082P05LogH1_exact hBridge32
theorem q11EdgeS001G038082P05LogP0_exact : (q11EdgeS001G038082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P05LogP0 := by
  have hBridge1 : q11EdgeS001G038082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082P05LogP1_exact : (q11EdgeS001G038082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P05LogP1 := by
  have hBridge1 : q11EdgeS001G038082P05LogP1 = N3.frac (34087992375358732813209) (5681799685779413159035801) := rfl
  have hBridge2 : q11EdgeS001G038082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P05LogY = N3.frac (184629337797) (2383652593349) := rfl
  have hInt4 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184629337797 : Int) * (184629337797 : Int) * (5681799685779413159035801 : Int) = (34087992375358732813209 : Int) * 2383652593349 * 2383652593349 := rfl
  have hBridge8 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) = N3.frac (34087992375358732813209) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P05LogY ^ 2) = (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) := pow_two q11EdgeS001G038082P05LogY
  have hBridge10 : (q11EdgeS001G038082P05LogY ^ 2) = N3.frac (34087992375358732813209) (5681799685779413159035801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34087992375358732813209 : Int) * (5681799685779413159035801 : Int) = (34087992375358732813209 : Int) * 1 * 5681799685779413159035801 := rfl
  have hBridge15 : (q11EdgeS001G038082P05LogP0 * (q11EdgeS001G038082P05LogY ^ 2)) = N3.frac (34087992375358732813209) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34087992375358732813209 : Int) * 5681799685779413159035801 = (34087992375358732813209 : Int) * 5681799685779413159035801 := rfl
  have hBridge19 : (q11EdgeS001G038082P05LogP0 * (q11EdgeS001G038082P05LogY ^ 2)) = q11EdgeS001G038082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P05LogY ^ 2) 0 q11EdgeS001G038082P05LogP0 q11EdgeS001G038082P05LogP1 q11EdgeS001G038082P05LogP0_exact hBridge19
theorem q11EdgeS001G038082P05LogP2_exact : (q11EdgeS001G038082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P05LogP2 := by
  have hBridge1 : q11EdgeS001G038082P05LogP2 = N3.frac (1161991224182515103427790071794022843284877681) (32282847669323038108596422923523536822011999711601) := rfl
  have hBridge2 : q11EdgeS001G038082P05LogP1 = N3.frac (34087992375358732813209) (5681799685779413159035801) := rfl
  have hBridge3 : q11EdgeS001G038082P05LogY = N3.frac (184629337797) (2383652593349) := rfl
  have hInt4 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184629337797 : Int) * (184629337797 : Int) * (5681799685779413159035801 : Int) = (34087992375358732813209 : Int) * 2383652593349 * 2383652593349 := rfl
  have hBridge8 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) = N3.frac (34087992375358732813209) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P05LogY ^ 2) = (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) := pow_two q11EdgeS001G038082P05LogY
  have hBridge10 : (q11EdgeS001G038082P05LogY ^ 2) = N3.frac (34087992375358732813209) (5681799685779413159035801) := hBridge9.trans hBridge8
  have hInt11 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32282847669323038108596422923523536822011999711601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34087992375358732813209 : Int) * (34087992375358732813209 : Int) * (32282847669323038108596422923523536822011999711601 : Int) = (1161991224182515103427790071794022843284877681 : Int) * 5681799685779413159035801 * 5681799685779413159035801 := rfl
  have hBridge15 : (q11EdgeS001G038082P05LogP1 * (q11EdgeS001G038082P05LogY ^ 2)) = N3.frac (1161991224182515103427790071794022843284877681) (32282847669323038108596422923523536822011999711601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32282847669323038108596422923523536822011999711601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32282847669323038108596422923523536822011999711601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1161991224182515103427790071794022843284877681 : Int) * 32282847669323038108596422923523536822011999711601 = (1161991224182515103427790071794022843284877681 : Int) * 32282847669323038108596422923523536822011999711601 := rfl
  have hBridge19 : (q11EdgeS001G038082P05LogP1 * (q11EdgeS001G038082P05LogY ^ 2)) = q11EdgeS001G038082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P05LogY ^ 2) 1 q11EdgeS001G038082P05LogP1 q11EdgeS001G038082P05LogP2 q11EdgeS001G038082P05LogP1_exact hBridge19
theorem q11EdgeS001G038082P05LogP3_exact : (q11EdgeS001G038082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P05LogP3 := by
  have hBridge1 : q11EdgeS001G038082P05LogP3 = N3.frac (39609947990167334834744007764737135983915280238898475480112586088329) (183424673743624298373284766312110767739643036809976912218575875959234027401) := rfl
  have hBridge2 : q11EdgeS001G038082P05LogP2 = N3.frac (1161991224182515103427790071794022843284877681) (32282847669323038108596422923523536822011999711601) := rfl
  have hBridge3 : q11EdgeS001G038082P05LogY = N3.frac (184629337797) (2383652593349) := rfl
  have hInt4 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184629337797 : Int) * (184629337797 : Int) * (5681799685779413159035801 : Int) = (34087992375358732813209 : Int) * 2383652593349 * 2383652593349 := rfl
  have hBridge8 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) = N3.frac (34087992375358732813209) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P05LogY ^ 2) = (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) := pow_two q11EdgeS001G038082P05LogY
  have hBridge10 : (q11EdgeS001G038082P05LogY ^ 2) = N3.frac (34087992375358732813209) (5681799685779413159035801) := hBridge9.trans hBridge8
  have hInt11 : (32282847669323038108596422923523536822011999711601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183424673743624298373284766312110767739643036809976912218575875959234027401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1161991224182515103427790071794022843284877681 : Int) * (34087992375358732813209 : Int) * (183424673743624298373284766312110767739643036809976912218575875959234027401 : Int) = (39609947990167334834744007764737135983915280238898475480112586088329 : Int) * 32282847669323038108596422923523536822011999711601 * 5681799685779413159035801 := rfl
  have hBridge15 : (q11EdgeS001G038082P05LogP2 * (q11EdgeS001G038082P05LogY ^ 2)) = N3.frac (39609947990167334834744007764737135983915280238898475480112586088329) (183424673743624298373284766312110767739643036809976912218575875959234027401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183424673743624298373284766312110767739643036809976912218575875959234027401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183424673743624298373284766312110767739643036809976912218575875959234027401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39609947990167334834744007764737135983915280238898475480112586088329 : Int) * 183424673743624298373284766312110767739643036809976912218575875959234027401 = (39609947990167334834744007764737135983915280238898475480112586088329 : Int) * 183424673743624298373284766312110767739643036809976912218575875959234027401 := rfl
  have hBridge19 : (q11EdgeS001G038082P05LogP2 * (q11EdgeS001G038082P05LogY ^ 2)) = q11EdgeS001G038082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P05LogY ^ 2) 2 q11EdgeS001G038082P05LogP2 q11EdgeS001G038082P05LogP3 q11EdgeS001G038082P05LogP2_exact hBridge19
theorem q11EdgeS001G038082P05LogP4_exact : (q11EdgeS001G038082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P05LogP4 := by
  have hBridge1 : q11EdgeS001G038082P05LogP4 = N3.frac (1350223605077180072894400525257225866319841688049462923219623954420812123430889459131937761) (1042182253640715913663304754896425506252172969919980571149041411403954875125199152137122507173983201) := rfl
  have hBridge2 : q11EdgeS001G038082P05LogP3 = N3.frac (39609947990167334834744007764737135983915280238898475480112586088329) (183424673743624298373284766312110767739643036809976912218575875959234027401) := rfl
  have hBridge3 : q11EdgeS001G038082P05LogY = N3.frac (184629337797) (2383652593349) := rfl
  have hInt4 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184629337797 : Int) * (184629337797 : Int) * (5681799685779413159035801 : Int) = (34087992375358732813209 : Int) * 2383652593349 * 2383652593349 := rfl
  have hBridge8 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) = N3.frac (34087992375358732813209) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P05LogY ^ 2) = (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) := pow_two q11EdgeS001G038082P05LogY
  have hBridge10 : (q11EdgeS001G038082P05LogY ^ 2) = N3.frac (34087992375358732813209) (5681799685779413159035801) := hBridge9.trans hBridge8
  have hInt11 : (183424673743624298373284766312110767739643036809976912218575875959234027401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1042182253640715913663304754896425506252172969919980571149041411403954875125199152137122507173983201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39609947990167334834744007764737135983915280238898475480112586088329 : Int) * (34087992375358732813209 : Int) * (1042182253640715913663304754896425506252172969919980571149041411403954875125199152137122507173983201 : Int) = (1350223605077180072894400525257225866319841688049462923219623954420812123430889459131937761 : Int) * 183424673743624298373284766312110767739643036809976912218575875959234027401 * 5681799685779413159035801 := rfl
  have hBridge15 : (q11EdgeS001G038082P05LogP3 * (q11EdgeS001G038082P05LogY ^ 2)) = N3.frac (1350223605077180072894400525257225866319841688049462923219623954420812123430889459131937761) (1042182253640715913663304754896425506252172969919980571149041411403954875125199152137122507173983201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1042182253640715913663304754896425506252172969919980571149041411403954875125199152137122507173983201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1042182253640715913663304754896425506252172969919980571149041411403954875125199152137122507173983201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1350223605077180072894400525257225866319841688049462923219623954420812123430889459131937761 : Int) * 1042182253640715913663304754896425506252172969919980571149041411403954875125199152137122507173983201 = (1350223605077180072894400525257225866319841688049462923219623954420812123430889459131937761 : Int) * 1042182253640715913663304754896425506252172969919980571149041411403954875125199152137122507173983201 := rfl
  have hBridge19 : (q11EdgeS001G038082P05LogP3 * (q11EdgeS001G038082P05LogY ^ 2)) = q11EdgeS001G038082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P05LogY ^ 2) 3 q11EdgeS001G038082P05LogP3 q11EdgeS001G038082P05LogP4 q11EdgeS001G038082P05LogP3_exact hBridge19
theorem q11EdgeS001G038082P05LogP5_exact : (q11EdgeS001G038082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P05LogP5 := by
  have hBridge1 : q11EdgeS001G038082P05LogP5 = N3.frac (46026411954900295123636803908282394232372664666817259722085251039052107673744181847614184436506076843103026685049) (5921470801260700344027812960581991540868165606223087399009821658040950067952452804059424718223221500969227217183677731579001) := rfl
  have hBridge2 : q11EdgeS001G038082P05LogP4 = N3.frac (1350223605077180072894400525257225866319841688049462923219623954420812123430889459131937761) (1042182253640715913663304754896425506252172969919980571149041411403954875125199152137122507173983201) := rfl
  have hBridge3 : q11EdgeS001G038082P05LogY = N3.frac (184629337797) (2383652593349) := rfl
  have hInt4 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184629337797 : Int) * (184629337797 : Int) * (5681799685779413159035801 : Int) = (34087992375358732813209 : Int) * 2383652593349 * 2383652593349 := rfl
  have hBridge8 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) = N3.frac (34087992375358732813209) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P05LogY ^ 2) = (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) := pow_two q11EdgeS001G038082P05LogY
  have hBridge10 : (q11EdgeS001G038082P05LogY ^ 2) = N3.frac (34087992375358732813209) (5681799685779413159035801) := hBridge9.trans hBridge8
  have hInt11 : (1042182253640715913663304754896425506252172969919980571149041411403954875125199152137122507173983201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5921470801260700344027812960581991540868165606223087399009821658040950067952452804059424718223221500969227217183677731579001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1350223605077180072894400525257225866319841688049462923219623954420812123430889459131937761 : Int) * (34087992375358732813209 : Int) * (5921470801260700344027812960581991540868165606223087399009821658040950067952452804059424718223221500969227217183677731579001 : Int) = (46026411954900295123636803908282394232372664666817259722085251039052107673744181847614184436506076843103026685049 : Int) * 1042182253640715913663304754896425506252172969919980571149041411403954875125199152137122507173983201 * 5681799685779413159035801 := rfl
  have hBridge15 : (q11EdgeS001G038082P05LogP4 * (q11EdgeS001G038082P05LogY ^ 2)) = N3.frac (46026411954900295123636803908282394232372664666817259722085251039052107673744181847614184436506076843103026685049) (5921470801260700344027812960581991540868165606223087399009821658040950067952452804059424718223221500969227217183677731579001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5921470801260700344027812960581991540868165606223087399009821658040950067952452804059424718223221500969227217183677731579001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5921470801260700344027812960581991540868165606223087399009821658040950067952452804059424718223221500969227217183677731579001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46026411954900295123636803908282394232372664666817259722085251039052107673744181847614184436506076843103026685049 : Int) * 5921470801260700344027812960581991540868165606223087399009821658040950067952452804059424718223221500969227217183677731579001 = (46026411954900295123636803908282394232372664666817259722085251039052107673744181847614184436506076843103026685049 : Int) * 5921470801260700344027812960581991540868165606223087399009821658040950067952452804059424718223221500969227217183677731579001 := rfl
  have hBridge19 : (q11EdgeS001G038082P05LogP4 * (q11EdgeS001G038082P05LogY ^ 2)) = q11EdgeS001G038082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P05LogY ^ 2) 4 q11EdgeS001G038082P05LogP4 q11EdgeS001G038082P05LogP5 q11EdgeS001G038082P05LogP4_exact hBridge19
theorem q11EdgeS001G038082P05LogP6_exact : (q11EdgeS001G038082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P05LogP6 := by
  have hBridge1 : q11EdgeS001G038082P05LogP6 = N3.frac (1568947979783761288302278785997707029077051000619083706979635606771589121223236811428628758113853526796620054364122116973125225390012241) (33644610937955017080925477524520715770062300205147302460257581813826979135685240206085816040475043690083359798851903222517191082025021073942418814801) := rfl
  have hBridge2 : q11EdgeS001G038082P05LogP5 = N3.frac (46026411954900295123636803908282394232372664666817259722085251039052107673744181847614184436506076843103026685049) (5921470801260700344027812960581991540868165606223087399009821658040950067952452804059424718223221500969227217183677731579001) := rfl
  have hBridge3 : q11EdgeS001G038082P05LogY = N3.frac (184629337797) (2383652593349) := rfl
  have hInt4 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184629337797 : Int) * (184629337797 : Int) * (5681799685779413159035801 : Int) = (34087992375358732813209 : Int) * 2383652593349 * 2383652593349 := rfl
  have hBridge8 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) = N3.frac (34087992375358732813209) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P05LogY ^ 2) = (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) := pow_two q11EdgeS001G038082P05LogY
  have hBridge10 : (q11EdgeS001G038082P05LogY ^ 2) = N3.frac (34087992375358732813209) (5681799685779413159035801) := hBridge9.trans hBridge8
  have hInt11 : (5921470801260700344027812960581991540868165606223087399009821658040950067952452804059424718223221500969227217183677731579001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33644610937955017080925477524520715770062300205147302460257581813826979135685240206085816040475043690083359798851903222517191082025021073942418814801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46026411954900295123636803908282394232372664666817259722085251039052107673744181847614184436506076843103026685049 : Int) * (34087992375358732813209 : Int) * (33644610937955017080925477524520715770062300205147302460257581813826979135685240206085816040475043690083359798851903222517191082025021073942418814801 : Int) = (1568947979783761288302278785997707029077051000619083706979635606771589121223236811428628758113853526796620054364122116973125225390012241 : Int) * 5921470801260700344027812960581991540868165606223087399009821658040950067952452804059424718223221500969227217183677731579001 * 5681799685779413159035801 := rfl
  have hBridge15 : (q11EdgeS001G038082P05LogP5 * (q11EdgeS001G038082P05LogY ^ 2)) = N3.frac (1568947979783761288302278785997707029077051000619083706979635606771589121223236811428628758113853526796620054364122116973125225390012241) (33644610937955017080925477524520715770062300205147302460257581813826979135685240206085816040475043690083359798851903222517191082025021073942418814801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33644610937955017080925477524520715770062300205147302460257581813826979135685240206085816040475043690083359798851903222517191082025021073942418814801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33644610937955017080925477524520715770062300205147302460257581813826979135685240206085816040475043690083359798851903222517191082025021073942418814801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1568947979783761288302278785997707029077051000619083706979635606771589121223236811428628758113853526796620054364122116973125225390012241 : Int) * 33644610937955017080925477524520715770062300205147302460257581813826979135685240206085816040475043690083359798851903222517191082025021073942418814801 = (1568947979783761288302278785997707029077051000619083706979635606771589121223236811428628758113853526796620054364122116973125225390012241 : Int) * 33644610937955017080925477524520715770062300205147302460257581813826979135685240206085816040475043690083359798851903222517191082025021073942418814801 := rfl
  have hBridge19 : (q11EdgeS001G038082P05LogP5 * (q11EdgeS001G038082P05LogY ^ 2)) = q11EdgeS001G038082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P05LogY ^ 2) 5 q11EdgeS001G038082P05LogP5 q11EdgeS001G038082P05LogP6 q11EdgeS001G038082P05LogP5_exact hBridge19
def q11EdgeS001G038082P05LogPositive : QI := ⟨((932793844703 : Rat) / 1099511627776), ((932793844705 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082P05LogPositive_exact : logPos q11EdgeS001G038082P05LogArgument q11EdgeS001G038082P05LogK = q11EdgeS001G038082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082P05LogArgument q11EdgeS001G038082P05LogK q11EdgeS001G038082P05LogDown q11EdgeS001G038082P05LogUp q11EdgeS001G038082P05LogY q11EdgeS001G038082P05LogH0 q11EdgeS001G038082P05LogP6 q11EdgeS001G038082P05LogPositive
    q11EdgeS001G038082P05LogDown_exact q11EdgeS001G038082P05LogUp_exact q11EdgeS001G038082P05LogY_exact q11EdgeS001G038082P05LogH0_exact q11EdgeS001G038082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P05LogDown = N3.frac (1284140965573) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082P05LogUp = N3.frac (642070482787) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G038082P05LogY = N3.frac (184629337797) (2383652593349) := rfl
  have hBridge7 : q11EdgeS001G038082P05LogH0 = N3.frac (2284341898018708464778925761883192542402650567022956213118774314206956154878317154728912589598311478418446694792105707231854252) (2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385) := rfl
  have hBridge8 : q11EdgeS001G038082P05LogP6 = N3.frac (1568947979783761288302278785997707029077051000619083706979635606771589121223236811428628758113853526796620054364122116973125225390012241) (33644610937955017080925477524520715770062300205147302460257581813826979135685240206085816040475043690083359798851903222517191082025021073942418814801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1284140965573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1284140965572 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2383652593349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2383652593348 rfl
  have hInt15 : (0 : Int) * 2383652593349 ≤ (184629337797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184629337797 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G038082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5434170754268198001165981046355251394763969634483176569499589144015849610001152531816383253454658971449543587714458534166422689833455774365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (184629337797 : Int) * (2284341898018708464778925761883192542402650567022956213118774314206956154878317154728912589598311478418446694792105707231854252 : Int) * (5434170754268198001165981046355251394763969634483176569499589144015849610001152531816383253454658971449543587714458534166422689833455774365 : Int) = (421756531933136250169331561417517542768050217527034971325446105740323124086197067391344318467432678489741870128809845309441604491178762844 : Int) * 2383652593349 * 2279766258485369632450707989824066743234243758395888648618781338345765776161694329562878516515940277873152478615715926657915385 := rfl
  have hBridge21 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogH0) = N3.frac (421756531933136250169331561417517542768050217527034971325446105740323124086197067391344318467432678489741870128809845309441604491178762844) (5434170754268198001165981046355251394763969634483176569499589144015849610001152531816383253454658971449543587714458534166422689833455774365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5434170754268198001165981046355251394763969634483176569499589144015849610001152531816383253454658971449543587714458534166422689833455774365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5434170754268198001165981046355251394763969634483176569499589144015849610001152531816383253454658971449543587714458534166422689833455774365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (421756531933136250169331561417517542768050217527034971325446105740323124086197067391344318467432678489741870128809845309441604491178762844 : Int) * (5434170754268198001165981046355251394763969634483176569499589144015849610001152531816383253454658971449543587714458534166422689833455774365 : Int) = (843513063866272500338663122835035085536100435054069942650892211480646248172394134782688636934865356979483740257619690618883208982357525688 : Int) * 1 * 5434170754268198001165981046355251394763969634483176569499589144015849610001152531816383253454658971449543587714458534166422689833455774365 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogH0)) = N3.frac (843513063866272500338663122835035085536100435054069942650892211480646248172394134782688636934865356979483740257619690618883208982357525688) (5434170754268198001165981046355251394763969634483176569499589144015849610001152531816383253454658971449543587714458534166422689833455774365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33644610937955017080925477524520715770062300205147302460257581813826979135685240206085816040475043690083359798851903222517191082025021073942418814801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80197064114474607799653606302330016883582723459295542227944672897068218123158637367418458617323280641781279218524390109137472734403916861409223695398294595358549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184629337797 : Int) * (1568947979783761288302278785997707029077051000619083706979635606771589121223236811428628758113853526796620054364122116973125225390012241 : Int) * (80197064114474607799653606302330016883582723459295542227944672897068218123158637367418458617323280641781279218524390109137472734403916861409223695398294595358549 : Int) = (289673826545416789913173334624837724738908150333897661860562109042600788484815371102981489138311267384312955335058006371989884409314331113553973077 : Int) * 2383652593349 * 33644610937955017080925477524520715770062300205147302460257581813826979135685240206085816040475043690083359798851903222517191082025021073942418814801 := rfl
  have hBridge31 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogP6) = N3.frac (289673826545416789913173334624837724738908150333897661860562109042600788484815371102981489138311267384312955335058006371989884409314331113553973077) (80197064114474607799653606302330016883582723459295542227944672897068218123158637367418458617323280641781279218524390109137472734403916861409223695398294595358549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2383652593349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (184629337797 : Int) * (184629337797 : Int) * (5681799685779413159035801 : Int) = (34087992375358732813209 : Int) * 2383652593349 * 2383652593349 := rfl
  have hBridge36 : (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) = N3.frac (34087992375358732813209) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G038082P05LogY ^ 2) = (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogY) := pow_two q11EdgeS001G038082P05LogY
  have hBridge38 : (q11EdgeS001G038082P05LogY ^ 2) = N3.frac (34087992375358732813209) (5681799685779413159035801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5681799685779413159035801 - (34087992375358732813209 : Int) * 1) * (5681799685779413159035801 : Int) = (5647711693404054426222592 : Int) * 1 * 5681799685779413159035801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G038082P05LogY ^ 2)) = N3.frac (5647711693404054426222592) (5681799685779413159035801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (80197064114474607799653606302330016883582723459295542227944672897068218123158637367418458617323280641781279218524390109137472734403916861409223695398294595358549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5681799685779413159035801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79715921332038525338534455894198604846884464486324508046629319510854180928603134787615734471366628923677006775937386443231658271565902498521520825526867992772608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5647711693404054426222592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (289673826545416789913173334624837724738908150333897661860562109042600788484815371102981489138311267384312955335058006371989884409314331113553973077 : Int) * 5681799685779413159035801 * (79715921332038525338534455894198604846884464486324508046629319510854180928603134787615734471366628923677006775937386443231658271565902498521520825526867992772608 : Int) = (289673826545416789913173334624837724738908150333897661860562109042600788484815371102981489138311267384312955335058006371989884409314331113553973077 : Int) * 80197064114474607799653606302330016883582723459295542227944672897068218123158637367418458617323280641781279218524390109137472734403916861409223695398294595358549 * (5647711693404054426222592 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogP6) / ((1 : Rat) - (q11EdgeS001G038082P05LogY ^ 2))) = N3.frac (289673826545416789913173334624837724738908150333897661860562109042600788484815371102981489138311267384312955335058006371989884409314331113553973077) (79715921332038525338534455894198604846884464486324508046629319510854180928603134787615734471366628923677006775937386443231658271565902498521520825526867992772608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79715921332038525338534455894198604846884464486324508046629319510854180928603134787615734471366628923677006775937386443231658271565902498521520825526867992772608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39857960666019262669267227947099302423442232243162254023314659755427090464301567393807867235683314461838503387968693221615829135782951249260760412763433996386304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (289673826545416789913173334624837724738908150333897661860562109042600788484815371102981489138311267384312955335058006371989884409314331113553973077 : Int) * (39857960666019262669267227947099302423442232243162254023314659755427090464301567393807867235683314461838503387968693221615829135782951249260760412763433996386304 : Int) = (289673826545416789913173334624837724738908150333897661860562109042600788484815371102981489138311267384312955335058006371989884409314331113553973077 : Int) * 1 * 79715921332038525338534455894198604846884464486324508046629319510854180928603134787615734471366628923677006775937386443231658271565902498521520825526867992772608 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogP6) / ((1 : Rat) - (q11EdgeS001G038082P05LogY ^ 2)))) = N3.frac (289673826545416789913173334624837724738908150333897661860562109042600788484815371102981489138311267384312955335058006371989884409314331113553973077) (39857960666019262669267227947099302423442232243162254023314659755427090464301567393807867235683314461838503387968693221615829135782951249260760412763433996386304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G038082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G038082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G038082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G038082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((642070482787 : Int) * 1099511627776 - (1284140965573 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G038082P05LogUp - q11EdgeS001G038082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1284140965573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1284140965573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1284140965573 : Int) = (1 : Int) * 1099511627776 * (1284140965573 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G038082P05LogUp - q11EdgeS001G038082P05LogDown) / q11EdgeS001G038082P05LogDown) = N3.frac (1) (1284140965573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5434170754268198001165981046355251394763969634483176569499589144015849610001152531816383253454658971449543587714458534166422689833455774365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39857960666019262669267227947099302423442232243162254023314659755427090464301567393807867235683314461838503387968693221615829135782951249260760412763433996386304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((843513063866272500338663122835035085536100435054069942650892211480646248172394134782688636934865356979483740257619690618883208982357525688 : Int) * 39857960666019262669267227947099302423442232243162254023314659755427090464301567393807867235683314461838503387968693221615829135782951249260760412763433996386304 - (289673826545416789913173334624837724738908150333897661860562109042600788484815371102981489138311267384312955335058006371989884409314331113553973077 : Int) * 5434170754268198001165981046355251394763969634483176569499589144015849610001152531816383253454658971449543587714458534166422689833455774365) * (15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040 : Int) = (2381959297168202563336160771845567240639844885821727518198650218071728366874038980630962795904048453715000315777341792033301986118425659132156631585744292443337003 : Int) * 5434170754268198001165981046355251394763969634483176569499589144015849610001152531816383253454658971449543587714458534166422689833455774365 * 39857960666019262669267227947099302423442232243162254023314659755427090464301567393807867235683314461838503387968693221615829135782951249260760412763433996386304 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogP6) / ((1 : Rat) - (q11EdgeS001G038082P05LogY ^ 2))))) = N3.frac (2381959297168202563336160771845567240639844885821727518198650218071728366874038980630962795904048453715000315777341792033301986118425659132156631585744292443337003) (15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G038082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1463443265573255169646061206782649176886106435167071132562269592842047675014124245320895088743026358395368938862604798347672864654201148125209117785827835904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2381959297168202563336160771845567240639844885821727518198650218071728366874038980630962795904048453715000315777341792033301986118425659132156631585744292443337003 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040) * (1463443265573255169646061206782649176886106435167071132562269592842047675014124245320895088743026358395368938862604798347672864654201148125209117785827835904000000000000000000000 : Int) = (1241542913884980824517594402787265589636304085668566524175119048401543006576111257812770789098225644565381899825934451530462167943603775249474316824945008841626516622618842454843 : Int) * 15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogP6) / ((1 : Rat) - (q11EdgeS001G038082P05LogY ^ 2))))) + ((q11EdgeS001G038082P05LogK : Rat) * L2.lo)) = N3.frac (1241542913884980824517594402787265589636304085668566524175119048401543006576111257812770789098225644565381899825934451530462167943603775249474316824945008841626516622618842454843) (1463443265573255169646061206782649176886106435167071132562269592842047675014124245320895088743026358395368938862604798347672864654201148125209117785827835904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5434170754268198001165981046355251394763969634483176569499589144015849610001152531816383253454658971449543587714458534166422689833455774365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39857960666019262669267227947099302423442232243162254023314659755427090464301567393807867235683314461838503387968693221615829135782951249260760412763433996386304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((843513063866272500338663122835035085536100435054069942650892211480646248172394134782688636934865356979483740257619690618883208982357525688 : Int) * 39857960666019262669267227947099302423442232243162254023314659755427090464301567393807867235683314461838503387968693221615829135782951249260760412763433996386304 + (289673826545416789913173334624837724738908150333897661860562109042600788484815371102981489138311267384312955335058006371989884409314331113553973077 : Int) * 5434170754268198001165981046355251394763969634483176569499589144015849610001152531816383253454658971449543587714458534166422689833455774365) * (15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040 : Int) = (2381959297168425612182600742773800384107506010869776477474407319271360999698001783238096103739797749461636815453227713008909980783332091343151803620701729002606293 : Int) * 5434170754268198001165981046355251394763969634483176569499589144015849610001152531816383253454658971449543587714458534166422689833455774365 * 39857960666019262669267227947099302423442232243162254023314659755427090464301567393807867235683314461838503387968693221615829135782951249260760412763433996386304 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogP6) / ((1 : Rat) - (q11EdgeS001G038082P05LogY ^ 2))))) = N3.frac (2381959297168425612182600742773800384107506010869776477474407319271360999698001783238096103739797749461636815453227713008909980783332091343151803620701729002606293) (15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1284140965573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2381959297168425612182600742773800384107506010869776477474407319271360999698001783238096103739797749461636815453227713008909980783332091343151803620701729002606293 : Int) * 1284140965573 + (1 : Int) * 15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040) * (15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040 : Int) = (2381959297180375480045877062941664938839974063215821730706659385692196433405001953826568067718784739823538813175446612169670355460115647989115090270332464448130773 : Int) * 15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040 * 1284140965573 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogP6) / ((1 : Rat) - (q11EdgeS001G038082P05LogY ^ 2))))) + ((q11EdgeS001G038082P05LogUp - q11EdgeS001G038082P05LogDown) / q11EdgeS001G038082P05LogDown)) = N3.frac (2381959297180375480045877062941664938839974063215821730706659385692196433405001953826568067718784739823538813175446612169670355460115647989115090270332464448130773) (15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G038082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1463443265573255169646061206782649176886106435167071132562269592842047675014124245320895088743026358395368938862604798347672864654201148125209117785827835904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2381959297180375480045877062941664938839974063215821730706659385692196433405001953826568067718784739823538813175446612169670355460115647989115090270332464448130773 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040) * (1463443265573255169646061206782649176886106435167071132562269592842047675014124245320895088743026358395368938862604798347672864654201148125209117785827835904000000000000000000000 : Int) = (1241542913886141724321238736240683855391747378301024967238953660965065873238130903236797726739702503615670531864417393749640958336103502093048893479557035841649324960680549196997 : Int) * 15345314856417416127667882759633231433025259413617467798976144005839429828756103446616028885738076067807823804367946890322094217276436230965392758913922088608727040 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogP6) / ((1 : Rat) - (q11EdgeS001G038082P05LogY ^ 2))))) + ((q11EdgeS001G038082P05LogUp - q11EdgeS001G038082P05LogDown) / q11EdgeS001G038082P05LogDown)) + ((q11EdgeS001G038082P05LogK : Rat) * L2.hi)) = N3.frac (1241542913886141724321238736240683855391747378301024967238953660965065873238130903236797726739702503615670531864417393749640958336103502093048893479557035841649324960680549196997) (1463443265573255169646061206782649176886106435167071132562269592842047675014124245320895088743026358395368938862604798347672864654201148125209117785827835904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1463443265573255169646061206782649176886106435167071132562269592842047675014124245320895088743026358395368938862604798347672864654201148125209117785827835904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (932793844703 : Int) * 1463443265573255169646061206782649176886106435167071132562269592842047675014124245320895088743026358395368938862604798347672864654201148125209117785827835904000000000000000000000 ≤ (1241542913884980824517594402787265589636304085668566524175119048401543006576111257812770789098225644565381899825934451530462167943603775249474316824945008841626516622618842454843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 643289418866894965125753325815597854403044345683571523840622654921936892392319952256141182144466504906078138554439611559629931297753165187705134613139862668365367533322704519168 rfl
  have hInt114 : (1241542913884980824517594402787265589636304085668566524175119048401543006576111257812770789098225644565381899825934451530462167943603775249474316824945008841626516622618842454843 : Int) * 1099511627776 < ((932793844703 : Int)+1) * 1463443265573255169646061206782649176886106435167071132562269592842047675014124245320895088743026358395368938862604798347672864654201148125209117785827835904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820153846706360204520307880967051322483062089483499608721646937920110782621804293064753906598559853489290800308165186788042933356447982937503983172687973235634632466677295480831 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogP6) / ((1 : Rat) - (q11EdgeS001G038082P05LogY ^ 2))))) + ((q11EdgeS001G038082P05LogK : Rat) * L2.lo))) = N3.frac (932793844703) 1099511627776 := root129_rdn_cert (932793844703 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1463443265573255169646061206782649176886106435167071132562269592842047675014124245320895088743026358395368938862604798347672864654201148125209117785827835904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((932793844705 : Int)-1) * 1463443265573255169646061206782649176886106435167071132562269592842047675014124245320895088743026358395368938862604798347672864654201148125209117785827835904000000000000000000000 < (1241542913886141724321238736240683855391747378301024967238953660965065873238130903236797726739702503615670531864417393749640958336103502093048893479557035841649324960680549196997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456268986083459647806140971171361692292428736307911927447680386634913193240403653987913680420011401771394072710860403644041670057597321025054361369252011673457844331821160988671 rfl
  have hInt118 : (1241542913886141724321238736240683855391747378301024967238953660965065873238130903236797726739702503615670531864417393749640958336103502093048893479557035841649324960680549196997 : Int) * 1099511627776 ≤ (932793844705 : Int) * 1463443265573255169646061206782649176886106435167071132562269592842047675014124245320895088743026358395368938862604798347672864654201148125209117785827835904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1007174279489795521839920235611287484593677698859159205114589206207134481773720591332981408323014956623974866151744394703631194596603827100154756416575824230542155668178839011328 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogP6) / ((1 : Rat) - (q11EdgeS001G038082P05LogY ^ 2))))) + ((q11EdgeS001G038082P05LogUp - q11EdgeS001G038082P05LogDown) / q11EdgeS001G038082P05LogDown)) + ((q11EdgeS001G038082P05LogK : Rat) * L2.hi))) = N3.frac (932793844705) 1099511627776 := root129_rup_cert (932793844705 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G038082P05LogPositive.lo = N3.frac (932793844703) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G038082P05LogPositive.hi = N3.frac (932793844705) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (932793844703 : Int) * 1099511627776 = (932793844703 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogP6) / ((1 : Rat) - (q11EdgeS001G038082P05LogY ^ 2))))) + ((q11EdgeS001G038082P05LogK : Rat) * L2.lo))) = q11EdgeS001G038082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (932793844705 : Int) * 1099511627776 = (932793844705 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082P05LogY * q11EdgeS001G038082P05LogP6) / ((1 : Rat) - (q11EdgeS001G038082P05LogY ^ 2))))) + ((q11EdgeS001G038082P05LogUp - q11EdgeS001G038082P05LogDown) / q11EdgeS001G038082P05LogDown)) + ((q11EdgeS001G038082P05LogK : Rat) * L2.hi))) = q11EdgeS001G038082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G038082P05LogValue : QI := ⟨((932793844703 : Rat) / 1099511627776), ((932793844705 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082P05LogValue_exact : logI q11EdgeS001G038082P05LogArgument = q11EdgeS001G038082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082P05LogArgument q11EdgeS001G038082P05LogK q11EdgeS001G038082P05LogPositive q11EdgeS001G038082P05LogValue q11EdgeS001G038082P05LogK_exact q11EdgeS001G038082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P05LogArgument = N3.frac (919080442359760082757224956920914990928089) (393469120730371212793470669561040506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393469120730371212793470669561040506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393469120730371212793470669561040506249999 rfl
  have hInt7 : (0 : Int) * 393469120730371212793470669561040506250000 < (919080442359760082757224956920914990928089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 919080442359760082757224956920914990928088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P05LogPositive.lo = N3.frac (932793844703) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G038082P05LogPositive.hi = N3.frac (932793844705) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G038082P05LogValue.lo = N3.frac (932793844703) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G038082P05LogValue.hi = N3.frac (932793844705) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (932793844703 : Int) * 1099511627776 = (932793844703 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G038082P05LogPositive.lo = q11EdgeS001G038082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (932793844705 : Int) * 1099511627776 = (932793844705 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G038082P05LogPositive.hi = q11EdgeS001G038082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082P05AtanMagnitude : Rat := ((954796596501942434533 : Rat) / 86278048587500000000)
def q11EdgeS001G038082P05AtanReduced : Rat := ((86278048587500000000 : Rat) / 954796596501942434533)
def q11EdgeS001G038082P05AtanRatio : Rat := ((86278048587500000000 : Rat) / 954796596501942434533)
def q11EdgeS001G038082P05AtanDown : Rat := ((99354897149 : Rat) / 1099511627776)
def q11EdgeS001G038082P05AtanUp : Rat := ((49677448575 : Rat) / 549755813888)
def q11EdgeS001G038082P05AtanIndex : Nat := 0
theorem q11EdgeS001G038082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082P05AtanArgument = q11EdgeS001G038082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082P05AtanArgument = N3.frac (954796596501942434533) (86278048587500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (86278048587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86278048587499999999 rfl
  have hInt5 : (0 : Int) * 86278048587500000000 ≤ (954796596501942434533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954796596501942434533 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082P05AtanMagnitude = N3.frac (954796596501942434533) (86278048587500000000) := rfl
  have hInt8 : (86278048587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86278048587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (954796596501942434533 : Int) * 86278048587500000000 = (954796596501942434533 : Int) * 86278048587500000000 := rfl
  have hBridge11 : q11EdgeS001G038082P05AtanArgument = q11EdgeS001G038082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082P05AtanMagnitude = q11EdgeS001G038082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G038082P05AtanMagnitude = N3.frac (954796596501942434533) (86278048587500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (86278048587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86278048587499999999 rfl
  have hInt5 : (1 : Int) * 86278048587500000000 < (954796596501942434533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868518547914442434532 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (86278048587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (954796596501942434533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (954796596501942434533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 86278048587500000000 * (954796596501942434533 : Int) = (86278048587500000000 : Int) * 1 * (954796596501942434533 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082P05AtanMagnitude) = N3.frac (86278048587500000000) (954796596501942434533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082P05AtanReduced = N3.frac (86278048587500000000) (954796596501942434533) := rfl
  have hInt14 : (954796596501942434533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (954796596501942434533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (86278048587500000000 : Int) * 954796596501942434533 = (86278048587500000000 : Int) * 954796596501942434533 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082P05AtanMagnitude) = q11EdgeS001G038082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082P05AtanIndex_exact : atIdx q11EdgeS001G038082P05AtanReduced = q11EdgeS001G038082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G038082P05AtanReduced = N3.frac (86278048587500000000) (954796596501942434533) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (954796596501942434533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954796596501942434532 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (86278048587500000000 : Int) * 8 < (1 : Int) * 954796596501942434533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264572207801942434532 rfl
  have hBridge13 : q11EdgeS001G038082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G038082P05AtanIndex]
theorem q11EdgeS001G038082P05AtanRatio_exact : (q11EdgeS001G038082P05AtanReduced - (q11EdgeS001G038082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082P05AtanReduced * ((q11EdgeS001G038082P05AtanIndex : Rat) / 4)) = q11EdgeS001G038082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G038082P05AtanReduced = N3.frac (86278048587500000000) (954796596501942434533) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G038082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G038082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G038082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (954796596501942434533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (954796596501942434533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((86278048587500000000 : Int) * 1 - (0 : Int) * 954796596501942434533) * (954796596501942434533 : Int) = (86278048587500000000 : Int) * 954796596501942434533 * 1 := rfl
  have hBridge16 : (q11EdgeS001G038082P05AtanReduced - ((q11EdgeS001G038082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (86278048587500000000) (954796596501942434533) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (954796596501942434533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86278048587500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 954796596501942434533 * 1 := rfl
  have hBridge22 : (q11EdgeS001G038082P05AtanReduced * ((q11EdgeS001G038082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082P05AtanReduced * ((q11EdgeS001G038082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (954796596501942434533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (954796596501942434533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (86278048587500000000 : Int) * 1 * (954796596501942434533 : Int) = (86278048587500000000 : Int) * 954796596501942434533 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P05AtanReduced - ((q11EdgeS001G038082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P05AtanReduced * ((q11EdgeS001G038082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (86278048587500000000) (954796596501942434533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082P05AtanRatio = N3.frac (86278048587500000000) (954796596501942434533) := rfl
  have hInt35 : (954796596501942434533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (954796596501942434533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (86278048587500000000 : Int) * 954796596501942434533 = (86278048587500000000 : Int) * 954796596501942434533 := rfl
  have hBridge38 : ((q11EdgeS001G038082P05AtanReduced - ((q11EdgeS001G038082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P05AtanReduced * ((q11EdgeS001G038082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082P05AtanDown_exact : rdn q11EdgeS001G038082P05AtanRatio = q11EdgeS001G038082P05AtanDown := by
  have hBridge1 : q11EdgeS001G038082P05AtanRatio = N3.frac (86278048587500000000) (954796596501942434533) := rfl
  have hInt2 : 0 < (954796596501942434533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (99354897149 : Int) * 954796596501942434533 ≤ (86278048587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113198804655119153583 rfl
  have hInt4 : (86278048587500000000 : Int) * 1099511627776 < ((99354897149 : Int)+1) * 954796596501942434533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 841597791846823280949 rfl
  have hBridge5 : (rdn q11EdgeS001G038082P05AtanRatio) = N3.frac (99354897149) 1099511627776 := root129_rdn_cert (99354897149 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P05AtanDown = N3.frac (99354897149) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99354897149 : Int) * 1099511627776 = (99354897149 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082P05AtanRatio) = q11EdgeS001G038082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082P05AtanUp_exact : rup q11EdgeS001G038082P05AtanRatio = q11EdgeS001G038082P05AtanUp := by
  have hBridge1 : q11EdgeS001G038082P05AtanRatio = N3.frac (86278048587500000000) (954796596501942434533) := rfl
  have hInt2 : 0 < (954796596501942434533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((99354897150 : Int)-1) * 954796596501942434533 < (86278048587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113198804655119153582 rfl
  have hInt4 : (86278048587500000000 : Int) * 1099511627776 ≤ (99354897150 : Int) * 954796596501942434533 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 841597791846823280950 rfl
  have hBridge5 : (rup q11EdgeS001G038082P05AtanRatio) = N3.frac (99354897150) 1099511627776 := root129_rup_cert (99354897150 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P05AtanUp = N3.frac (49677448575) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99354897150 : Int) * 549755813888 = (49677448575 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082P05AtanRatio) = q11EdgeS001G038082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082P05AtanH0 : Rat := ((8923261074678550327740586144328938820427669963571568518038241910499705605860785059241810118470803585608071337909260607011853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G038082P05AtanH1 : Rat := ((2455048293607501192969055866549572735270873750130855389024621677570539292669525129861461563856482587 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G038082P05AtanH2 : Rat := ((1217328671984407165749018183236447413698976410412184703098298067563032740093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G038082P05AtanH3 : Rat := ((143775899651059069110449022757662709848140146685935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G038082P05AtanH4 : Rat := ((13209341455473525606814127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G038082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P05AtanP1 : Rat := ((9871395587488368328201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G038082P05AtanP2 : Rat := ((97444450844684828488906341721963839651896401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G038082P05AtanP3 : Rat := ((961912722093449021902725192126383434894928044945953866155618704601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G038082P05AtanP4 : Rat := ((9495421000422197784384078620550761119616382917965962583278608012866660017455795636752801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G038082P05AtanP5 : Rat := ((93733056964912071225151026855095649566072462919156549972881262403932279948392577466470991193828462696674041001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G038082P05AtanP6 : Rat := ((925276084925228890062108737247100928438387692438914064969896111896421053736697878872892180548811970399535647390673056153693298569201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G038082P05AtanH6_exact : hsum (-q11EdgeS001G038082P05AtanDown ^ 2) 6 0 = q11EdgeS001G038082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G038082P05AtanDown = N3.frac (99354897149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99354897149 : Int) * (99354897149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871395587488368328201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P05AtanDown ^ 2) = (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) := pow_two q11EdgeS001G038082P05AtanDown
  have hBridge8 : (q11EdgeS001G038082P05AtanDown ^ 2) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P05AtanDown ^ 2)) = N3.frac (-9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082P05AtanH5_exact : hsum (-q11EdgeS001G038082P05AtanDown ^ 2) 5 1 = q11EdgeS001G038082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G038082P05AtanDown = N3.frac (99354897149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99354897149 : Int) * (99354897149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871395587488368328201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P05AtanDown ^ 2) = (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) := pow_two q11EdgeS001G038082P05AtanDown
  have hBridge8 : (q11EdgeS001G038082P05AtanDown ^ 2) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P05AtanDown ^ 2)) = N3.frac (-9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9871395587488368328201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH6)) = q11EdgeS001G038082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P05AtanDown ^ 2) 5 0 q11EdgeS001G038082P05AtanH6 q11EdgeS001G038082P05AtanH5 q11EdgeS001G038082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4e598c7f051190bb : q11EdgeS001G038082P05AtanH4 = N3.frac (13209341455473525606814127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P05AtanH4_exact : hsum (-q11EdgeS001G038082P05AtanDown ^ 2) 4 2 = q11EdgeS001G038082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G038082P05AtanDown = N3.frac (99354897149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99354897149 : Int) * (99354897149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871395587488368328201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P05AtanDown ^ 2) = (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) := pow_two q11EdgeS001G038082P05AtanDown
  have hBridge8 : (q11EdgeS001G038082P05AtanDown ^ 2) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P05AtanDown ^ 2)) = N3.frac (-9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P05AtanH4 = N3.frac (13209341455473525606814127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e598c7f051190bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9871395587488368328201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9871395587488368328201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH5) = N3.frac (-9871395587488368328201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9871395587488368328201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13209341455473525606814127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH5)) = N3.frac (13209341455473525606814127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13209341455473525606814127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13209341455473525606814127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH5)) = q11EdgeS001G038082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P05AtanDown ^ 2) 4 1 q11EdgeS001G038082P05AtanH5 q11EdgeS001G038082P05AtanH4 q11EdgeS001G038082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a275657ba95f7fc7 : q11EdgeS001G038082P05AtanH3 = N3.frac (143775899651059069110449022757662709848140146685935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P05AtanH3_exact : hsum (-q11EdgeS001G038082P05AtanDown ^ 2) 3 3 = q11EdgeS001G038082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G038082P05AtanDown = N3.frac (99354897149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99354897149 : Int) * (99354897149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871395587488368328201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P05AtanDown ^ 2) = (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) := pow_two q11EdgeS001G038082P05AtanDown
  have hBridge8 : (q11EdgeS001G038082P05AtanDown ^ 2) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P05AtanDown ^ 2)) = N3.frac (-9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P05AtanH3 = N3.frac (143775899651059069110449022757662709848140146685935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a275657ba95f7fc7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P05AtanH4 = N3.frac (13209341455473525606814127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e598c7f051190bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9871395587488368328201 : Int) * (13209341455473525606814127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-130394634957188541673682240178472728256739295527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH4) = N3.frac (-130394634957188541673682240178472728256739295527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-130394634957188541673682240178472728256739295527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143775899651059069110449022757662709848140146685935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH4)) = N3.frac (143775899651059069110449022757662709848140146685935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143775899651059069110449022757662709848140146685935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143775899651059069110449022757662709848140146685935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH4)) = q11EdgeS001G038082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P05AtanDown ^ 2) 3 2 q11EdgeS001G038082P05AtanH4 q11EdgeS001G038082P05AtanH3 q11EdgeS001G038082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ac93282023eb89c3 : q11EdgeS001G038082P05AtanH2 = N3.frac (1217328671984407165749018183236447413698976410412184703098298067563032740093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P05AtanH2_exact : hsum (-q11EdgeS001G038082P05AtanDown ^ 2) 2 4 = q11EdgeS001G038082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G038082P05AtanDown = N3.frac (99354897149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99354897149 : Int) * (99354897149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871395587488368328201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P05AtanDown ^ 2) = (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) := pow_two q11EdgeS001G038082P05AtanDown
  have hBridge8 : (q11EdgeS001G038082P05AtanDown ^ 2) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P05AtanDown ^ 2)) = N3.frac (-9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P05AtanH2 = N3.frac (1217328671984407165749018183236447413698976410412184703098298067563032740093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac93282023eb89c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P05AtanH3 = N3.frac (143775899651059069110449022757662709848140146685935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a275657ba95f7fc7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9871395587488368328201 : Int) * (143775899651059069110449022757662709848140146685935 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1419268781402634930441396955679023553893986024523846975995005986550552935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH3) = N3.frac (-1419268781402634930441396955679023553893986024523846975995005986550552935) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1419268781402634930441396955679023553893986024523846975995005986550552935 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217328671984407165749018183236447413698976410412184703098298067563032740093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH3)) = N3.frac (1217328671984407165749018183236447413698976410412184703098298067563032740093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217328671984407165749018183236447413698976410412184703098298067563032740093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217328671984407165749018183236447413698976410412184703098298067563032740093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH3)) = q11EdgeS001G038082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P05AtanDown ^ 2) 2 3 q11EdgeS001G038082P05AtanH3 q11EdgeS001G038082P05AtanH2 q11EdgeS001G038082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8d5c47830c9030dc : q11EdgeS001G038082P05AtanH1 = N3.frac (2455048293607501192969055866549572735270873750130855389024621677570539292669525129861461563856482587) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P05AtanH1_exact : hsum (-q11EdgeS001G038082P05AtanDown ^ 2) 1 5 = q11EdgeS001G038082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G038082P05AtanDown = N3.frac (99354897149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99354897149 : Int) * (99354897149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871395587488368328201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P05AtanDown ^ 2) = (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) := pow_two q11EdgeS001G038082P05AtanDown
  have hBridge8 : (q11EdgeS001G038082P05AtanDown ^ 2) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P05AtanDown ^ 2)) = N3.frac (-9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P05AtanH1 = N3.frac (2455048293607501192969055866549572735270873750130855389024621677570539292669525129861461563856482587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8d5c47830c9030dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P05AtanH2 = N3.frac (1217328671984407165749018183236447413698976410412184703098298067563032740093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac93282023eb89c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9871395587488368328201 : Int) * (1217328671984407165749018183236447413698976410412184703098298067563032740093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12016732881149952197194204076259957095249973191078560264211379464124490607114705415059646555262693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH2) = N3.frac (-12016732881149952197194204076259957095249973191078560264211379464124490607114705415059646555262693) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12016732881149952197194204076259957095249973191078560264211379464124490607114705415059646555262693 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455048293607501192969055866549572735270873750130855389024621677570539292669525129861461563856482587 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH2)) = N3.frac (2455048293607501192969055866549572735270873750130855389024621677570539292669525129861461563856482587) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455048293607501192969055866549572735270873750130855389024621677570539292669525129861461563856482587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455048293607501192969055866549572735270873750130855389024621677570539292669525129861461563856482587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH2)) = q11EdgeS001G038082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P05AtanDown ^ 2) 1 4 q11EdgeS001G038082P05AtanH2 q11EdgeS001G038082P05AtanH1 q11EdgeS001G038082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c68882c4fa7d5e37 : q11EdgeS001G038082P05AtanH0 = N3.frac (8923261074678550327740586144328938820427669963571568518038241910499705605860785059241810118470803585608071337909260607011853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P05AtanH0_exact : hsum (-q11EdgeS001G038082P05AtanDown ^ 2) 0 6 = q11EdgeS001G038082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G038082P05AtanDown = N3.frac (99354897149) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99354897149 : Int) * (99354897149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871395587488368328201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P05AtanDown ^ 2) = (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) := pow_two q11EdgeS001G038082P05AtanDown
  have hBridge8 : (q11EdgeS001G038082P05AtanDown ^ 2) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P05AtanDown ^ 2)) = N3.frac (-9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P05AtanH0 = N3.frac (8923261074678550327740586144328938820427669963571568518038241910499705605860785059241810118470803585608071337909260607011853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c68882c4fa7d5e37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P05AtanH1 = N3.frac (2455048293607501192969055866549572735270873750130855389024621677570539292669525129861461563856482587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8d5c47830c9030dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9871395587488368328201 : Int) * (2455048293607501192969055866549572735270873750130855389024621677570539292669525129861461563856482587 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-24234752892587935417173786661497324124760608581690953919992759913638404427569680149911030644874000317333152976309457535987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH1) = N3.frac (-24234752892587935417173786661497324124760608581690953919992759913638404427569680149911030644874000317333152976309457535987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-24234752892587935417173786661497324124760608581690953919992759913638404427569680149911030644874000317333152976309457535987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8923261074678550327740586144328938820427669963571568518038241910499705605860785059241810118470803585608071337909260607011853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH1)) = N3.frac (8923261074678550327740586144328938820427669963571568518038241910499705605860785059241810118470803585608071337909260607011853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8923261074678550327740586144328938820427669963571568518038241910499705605860785059241810118470803585608071337909260607011853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8923261074678550327740586144328938820427669963571568518038241910499705605860785059241810118470803585608071337909260607011853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P05AtanDown ^ 2)) * q11EdgeS001G038082P05AtanH1)) = q11EdgeS001G038082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P05AtanDown ^ 2) 0 5 q11EdgeS001G038082P05AtanH1 q11EdgeS001G038082P05AtanH0 q11EdgeS001G038082P05AtanH1_exact hBridge33
theorem q11EdgeS001G038082P05AtanP0_exact : (q11EdgeS001G038082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G038082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_83aa2c130aa3816c : q11EdgeS001G038082P05AtanP1 = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P05AtanP1_exact : (q11EdgeS001G038082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G038082P05AtanP1 = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_83aa2c130aa3816c
  have hBridge2 : q11EdgeS001G038082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P05AtanDown = N3.frac (99354897149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99354897149 : Int) * (99354897149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871395587488368328201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P05AtanDown ^ 2) = (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) := pow_two q11EdgeS001G038082P05AtanDown
  have hBridge10 : (q11EdgeS001G038082P05AtanDown ^ 2) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9871395587488368328201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871395587488368328201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P05AtanP0 * (q11EdgeS001G038082P05AtanDown ^ 2)) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9871395587488368328201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9871395587488368328201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P05AtanP0 * (q11EdgeS001G038082P05AtanDown ^ 2)) = q11EdgeS001G038082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P05AtanDown ^ 2) 0 q11EdgeS001G038082P05AtanP0 q11EdgeS001G038082P05AtanP1 q11EdgeS001G038082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_690dc9accf2b3e52 : q11EdgeS001G038082P05AtanP2 = N3.frac (97444450844684828488906341721963839651896401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P05AtanP2_exact : (q11EdgeS001G038082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G038082P05AtanP2 = N3.frac (97444450844684828488906341721963839651896401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_690dc9accf2b3e52
  have hBridge2 : q11EdgeS001G038082P05AtanP1 = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_83aa2c130aa3816c
  have hBridge3 : q11EdgeS001G038082P05AtanDown = N3.frac (99354897149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99354897149 : Int) * (99354897149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871395587488368328201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P05AtanDown ^ 2) = (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) := pow_two q11EdgeS001G038082P05AtanDown
  have hBridge10 : (q11EdgeS001G038082P05AtanDown ^ 2) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9871395587488368328201 : Int) * (9871395587488368328201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (97444450844684828488906341721963839651896401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P05AtanP1 * (q11EdgeS001G038082P05AtanDown ^ 2)) = N3.frac (97444450844684828488906341721963839651896401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97444450844684828488906341721963839651896401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (97444450844684828488906341721963839651896401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P05AtanP1 * (q11EdgeS001G038082P05AtanDown ^ 2)) = q11EdgeS001G038082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P05AtanDown ^ 2) 1 q11EdgeS001G038082P05AtanP1 q11EdgeS001G038082P05AtanP2 q11EdgeS001G038082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2bd69356b9a2fb50 : q11EdgeS001G038082P05AtanP3 = N3.frac (961912722093449021902725192126383434894928044945953866155618704601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P05AtanP3_exact : (q11EdgeS001G038082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G038082P05AtanP3 = N3.frac (961912722093449021902725192126383434894928044945953866155618704601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2bd69356b9a2fb50
  have hBridge2 : q11EdgeS001G038082P05AtanP2 = N3.frac (97444450844684828488906341721963839651896401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_690dc9accf2b3e52
  have hBridge3 : q11EdgeS001G038082P05AtanDown = N3.frac (99354897149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99354897149 : Int) * (99354897149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871395587488368328201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P05AtanDown ^ 2) = (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) := pow_two q11EdgeS001G038082P05AtanDown
  have hBridge10 : (q11EdgeS001G038082P05AtanDown ^ 2) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97444450844684828488906341721963839651896401 : Int) * (9871395587488368328201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (961912722093449021902725192126383434894928044945953866155618704601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P05AtanP2 * (q11EdgeS001G038082P05AtanDown ^ 2)) = N3.frac (961912722093449021902725192126383434894928044945953866155618704601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (961912722093449021902725192126383434894928044945953866155618704601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (961912722093449021902725192126383434894928044945953866155618704601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P05AtanP2 * (q11EdgeS001G038082P05AtanDown ^ 2)) = q11EdgeS001G038082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P05AtanDown ^ 2) 2 q11EdgeS001G038082P05AtanP2 q11EdgeS001G038082P05AtanP3 q11EdgeS001G038082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8810886eed2ad5d0 : q11EdgeS001G038082P05AtanP4 = N3.frac (9495421000422197784384078620550761119616382917965962583278608012866660017455795636752801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P05AtanP4_exact : (q11EdgeS001G038082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G038082P05AtanP4 = N3.frac (9495421000422197784384078620550761119616382917965962583278608012866660017455795636752801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8810886eed2ad5d0
  have hBridge2 : q11EdgeS001G038082P05AtanP3 = N3.frac (961912722093449021902725192126383434894928044945953866155618704601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2bd69356b9a2fb50
  have hBridge3 : q11EdgeS001G038082P05AtanDown = N3.frac (99354897149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99354897149 : Int) * (99354897149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871395587488368328201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P05AtanDown ^ 2) = (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) := pow_two q11EdgeS001G038082P05AtanDown
  have hBridge10 : (q11EdgeS001G038082P05AtanDown ^ 2) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (961912722093449021902725192126383434894928044945953866155618704601 : Int) * (9871395587488368328201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9495421000422197784384078620550761119616382917965962583278608012866660017455795636752801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P05AtanP3 * (q11EdgeS001G038082P05AtanDown ^ 2)) = N3.frac (9495421000422197784384078620550761119616382917965962583278608012866660017455795636752801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9495421000422197784384078620550761119616382917965962583278608012866660017455795636752801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9495421000422197784384078620550761119616382917965962583278608012866660017455795636752801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P05AtanP3 * (q11EdgeS001G038082P05AtanDown ^ 2)) = q11EdgeS001G038082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P05AtanDown ^ 2) 3 q11EdgeS001G038082P05AtanP3 q11EdgeS001G038082P05AtanP4 q11EdgeS001G038082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1881a3b80348e795 : q11EdgeS001G038082P05AtanP5 = N3.frac (93733056964912071225151026855095649566072462919156549972881262403932279948392577466470991193828462696674041001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P05AtanP5_exact : (q11EdgeS001G038082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G038082P05AtanP5 = N3.frac (93733056964912071225151026855095649566072462919156549972881262403932279948392577466470991193828462696674041001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1881a3b80348e795
  have hBridge2 : q11EdgeS001G038082P05AtanP4 = N3.frac (9495421000422197784384078620550761119616382917965962583278608012866660017455795636752801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8810886eed2ad5d0
  have hBridge3 : q11EdgeS001G038082P05AtanDown = N3.frac (99354897149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99354897149 : Int) * (99354897149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871395587488368328201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P05AtanDown ^ 2) = (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) := pow_two q11EdgeS001G038082P05AtanDown
  have hBridge10 : (q11EdgeS001G038082P05AtanDown ^ 2) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9495421000422197784384078620550761119616382917965962583278608012866660017455795636752801 : Int) * (9871395587488368328201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (93733056964912071225151026855095649566072462919156549972881262403932279948392577466470991193828462696674041001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P05AtanP4 * (q11EdgeS001G038082P05AtanDown ^ 2)) = N3.frac (93733056964912071225151026855095649566072462919156549972881262403932279948392577466470991193828462696674041001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93733056964912071225151026855095649566072462919156549972881262403932279948392577466470991193828462696674041001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (93733056964912071225151026855095649566072462919156549972881262403932279948392577466470991193828462696674041001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P05AtanP4 * (q11EdgeS001G038082P05AtanDown ^ 2)) = q11EdgeS001G038082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P05AtanDown ^ 2) 4 q11EdgeS001G038082P05AtanP4 q11EdgeS001G038082P05AtanP5 q11EdgeS001G038082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_35b79e4a41b7e528 : q11EdgeS001G038082P05AtanP6 = N3.frac (925276084925228890062108737247100928438387692438914064969896111896421053736697878872892180548811970399535647390673056153693298569201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P05AtanP6_exact : (q11EdgeS001G038082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G038082P05AtanP6 = N3.frac (925276084925228890062108737247100928438387692438914064969896111896421053736697878872892180548811970399535647390673056153693298569201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_35b79e4a41b7e528
  have hBridge2 : q11EdgeS001G038082P05AtanP5 = N3.frac (93733056964912071225151026855095649566072462919156549972881262403932279948392577466470991193828462696674041001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1881a3b80348e795
  have hBridge3 : q11EdgeS001G038082P05AtanDown = N3.frac (99354897149) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99354897149 : Int) * (99354897149 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871395587488368328201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P05AtanDown ^ 2) = (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanDown) := pow_two q11EdgeS001G038082P05AtanDown
  have hBridge10 : (q11EdgeS001G038082P05AtanDown ^ 2) = N3.frac (9871395587488368328201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93733056964912071225151026855095649566072462919156549972881262403932279948392577466470991193828462696674041001 : Int) * (9871395587488368328201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (925276084925228890062108737247100928438387692438914064969896111896421053736697878872892180548811970399535647390673056153693298569201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P05AtanP5 * (q11EdgeS001G038082P05AtanDown ^ 2)) = N3.frac (925276084925228890062108737247100928438387692438914064969896111896421053736697878872892180548811970399535647390673056153693298569201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (925276084925228890062108737247100928438387692438914064969896111896421053736697878872892180548811970399535647390673056153693298569201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (925276084925228890062108737247100928438387692438914064969896111896421053736697878872892180548811970399535647390673056153693298569201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P05AtanP5 * (q11EdgeS001G038082P05AtanDown ^ 2)) = q11EdgeS001G038082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P05AtanDown ^ 2) 5 q11EdgeS001G038082P05AtanP5 q11EdgeS001G038082P05AtanP6 q11EdgeS001G038082P05AtanP5_exact hBridge19
def q11EdgeS001G038082P05AtanSeries : QI := ⟨((13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651 : Rat) / (45045 * 2 ^ 520)), ((13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G038082P05AtanShifted : QI := ⟨((13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651 : Rat) / (45045 * 2 ^ 520)), ((13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G038082P05AtanPositive : QI := ⟨((4366516828953272204889054718445241633167031937492084656354207759556412264544175564671367383926729081755243337407361531051270423577086514844425010689612635459458302153216311807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4366516828955966453928592023758709293024594658230067079882027810799020119712296352592566711668170276061316715334915017559616288601563342839453404758115895110944384092168437249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G038082P05AtanValue : QI := ⟨((101751439805 : Rat) / 68719476736), ((814011518441 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8fe4ddc08b9b3a20 : q11EdgeS001G038082P05AtanSeries.lo = N3.frac (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6ded3912e306da0 : q11EdgeS001G038082P05AtanSeries.hi = N3.frac (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P05AtanSeries_exact : atser q11EdgeS001G038082P05AtanRatio = q11EdgeS001G038082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082P05AtanRatio q11EdgeS001G038082P05AtanDown q11EdgeS001G038082P05AtanUp q11EdgeS001G038082P05AtanH0 q11EdgeS001G038082P05AtanP6 q11EdgeS001G038082P05AtanSeries
    q11EdgeS001G038082P05AtanDown_exact q11EdgeS001G038082P05AtanUp_exact q11EdgeS001G038082P05AtanH0_exact q11EdgeS001G038082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P05AtanDown = N3.frac (99354897149) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082P05AtanUp = N3.frac (49677448575) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G038082P05AtanH0 = N3.frac (8923261074678550327740586144328938820427669963571568518038241910499705605860785059241810118470803585608071337909260607011853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c68882c4fa7d5e37
  have hBridge7 : q11EdgeS001G038082P05AtanP6 = N3.frac (925276084925228890062108737247100928438387692438914064969896111896421053736697878872892180548811970399535647390673056153693298569201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_35b79e4a41b7e528
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (99354897149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99354897149 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (99354897149 : Int) * (8923261074678550327740586144328938820427669963571568518038241910499705605860785059241810118470803585608071337909260607011853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (886569686308362576049086177922776186127904529424369766810295876266479513665077031173365916241254195407470344402229412304299963038907097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanH0) = N3.frac (886569686308362576049086177922776186127904529424369766810295876266479513665077031173365916241254195407470344402229412304299963038907097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (99354897149 : Int) * (925276084925228890062108737247100928438387692438914064969896111896421053736697878872892180548811970399535647390673056153693298569201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (91930710252175505727404241811239978143418418365655751890333531978683909135207819882302662642593551693185896683859451716035699215833514214107949 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanP6) = N3.frac (91930710252175505727404241811239978143418418365655751890333531978683909135207819882302662642593551693185896683859451716035699215833514214107949) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (91930710252175505727404241811239978143418418365655751890333531978683909135207819882302662642593551693185896683859451716035699215833514214107949 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (91930710252175505727404241811239978143418418365655751890333531978683909135207819882302662642593551693185896683859451716035699215833514214107949 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanP6) / (13 : Rat)) = N3.frac (91930710252175505727404241811239978143418418365655751890333531978683909135207819882302662642593551693185896683859451716035699215833514214107949) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((886569686308362576049086177922776186127904529424369766810295876266479513665077031173365916241254195407470344402229412304299963038907097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (91930710252175505727404241811239978143418418365655751890333531978683909135207819882302662642593551693185896683859451716035699215833514214107949 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanH0) - ((q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanP6) / (13 : Rat))) = N3.frac (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((886569686308362576049086177922776186127904529424369766810295876266479513665077031173365916241254195407470344402229412304299963038907097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (91930710252175505727404241811239978143418418365655751890333531978683909135207819882302662642593551693185896683859451716035699215833514214107949 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13933360800656003349297099626841411939528652202387384589237561000008983990083780485839893261377557924783139510871277419949794553332361493196128906807296653747221 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanH0) + ((q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanP6) / (13 : Rat))) = N3.frac (13933360800656003349297099626841411939528652202387384589237561000008983990083780485839893261377557924783139510871277419949794553332361493196128906807296653747221) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49677448575 : Int) * 1099511627776 - (99354897149 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G038082P05AtanUp - q11EdgeS001G038082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13933360800656003349297099626841411939528652202387384589237561000008983990083780485839893261377557924783139510871277419949794553332361493196128906807296653747221 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanH0) + ((q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P05AtanUp - q11EdgeS001G038082P05AtanDown)) = N3.frac (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082P05AtanSeries.lo = N3.frac (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fe4ddc08b9b3a20
  have hBridge52 : q11EdgeS001G038082P05AtanSeries.hi = N3.frac (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6ded3912e306da0
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanH0) - ((q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanP6) / (13 : Rat))) = q11EdgeS001G038082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanH0) + ((q11EdgeS001G038082P05AtanDown * q11EdgeS001G038082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P05AtanUp - q11EdgeS001G038082P05AtanDown)) = q11EdgeS001G038082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bf24e13c02497aa9 : q11EdgeS001G038082P05AtanShifted.lo = N3.frac (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02a095316666cd4e : q11EdgeS001G038082P05AtanShifted.hi = N3.frac (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P05AtanShifted_exact : atanS q11EdgeS001G038082P05AtanReduced = q11EdgeS001G038082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082P05AtanReduced q11EdgeS001G038082P05AtanRatio q11EdgeS001G038082P05AtanIndex q11EdgeS001G038082P05AtanSeries q11EdgeS001G038082P05AtanShifted
    q11EdgeS001G038082P05AtanIndex_exact q11EdgeS001G038082P05AtanRatio_exact q11EdgeS001G038082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P05AtanSeries.lo = N3.frac (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fe4ddc08b9b3a20
  have hBridge5 : q11EdgeS001G038082P05AtanSeries.hi = N3.frac (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6ded3912e306da0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G038082P05AtanSeries.lo) = N3.frac (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G038082P05AtanSeries.hi) = N3.frac (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G038082P05AtanShifted.lo = N3.frac (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf24e13c02497aa9
  have hBridge17 : q11EdgeS001G038082P05AtanShifted.hi = N3.frac (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02a095316666cd4e
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G038082P05AtanSeries.lo) = q11EdgeS001G038082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G038082P05AtanSeries.hi) = q11EdgeS001G038082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G038082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_921dcfffdee82386 : q11EdgeS001G038082P05AtanPositive.lo = N3.frac (4366516828953272204889054718445241633167031937492084656354207759556412264544175564671367383926729081755243337407361531051270423577086514844425010689612635459458302153216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29863aafc99d52e3 : q11EdgeS001G038082P05AtanPositive.hi = N3.frac (4366516828955966453928592023758709293024594658230067079882027810799020119712296352592566711668170276061316715334915017559616288601563342839453404758115895110944384092168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P05AtanPositive_exact : atanP q11EdgeS001G038082P05AtanMagnitude = q11EdgeS001G038082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082P05AtanMagnitude q11EdgeS001G038082P05AtanReduced q11EdgeS001G038082P05AtanShifted q11EdgeS001G038082P05AtanPositive
    q11EdgeS001G038082P05AtanReduced_exact q11EdgeS001G038082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P05AtanMagnitude = N3.frac (954796596501942434533) (86278048587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (86278048587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86278048587499999999 rfl
  have hInt7 : (1 : Int) * 86278048587500000000 < (954796596501942434533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868518547914442434532 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082P05AtanShifted.lo = N3.frac (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf24e13c02497aa9
  have hBridge24 : q11EdgeS001G038082P05AtanShifted.hi = N3.frac (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02a095316666cd4e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13933360800796622512746083496903995986744685378629830192573904625499434715330105355815029603735877113195634506712171824062158314660686947260602447618918494725141 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4366516828953272204889054718445241633167031937492084656354207759556412264544175564671367383926729081755243337407361531051270423577086514844425010689612635459458302153216311807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P05AtanShifted.hi) = N3.frac (4366516828953272204889054718445241633167031937492084656354207759556412264544175564671367383926729081755243337407361531051270423577086514844425010689612635459458302153216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13933360800655366269475052050586721028132900309338850699598287005648383978707168206349586271185773567331026337558043641685775407331969365800563180553792885660651 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4366516828955966453928592023758709293024594658230067079882027810799020119712296352592566711668170276061316715334915017559616288601563342839453404758115895110944384092168437249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P05AtanShifted.lo) = N3.frac (4366516828955966453928592023758709293024594658230067079882027810799020119712296352592566711668170276061316715334915017559616288601563342839453404758115895110944384092168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082P05AtanPositive.lo = N3.frac (4366516828953272204889054718445241633167031937492084656354207759556412264544175564671367383926729081755243337407361531051270423577086514844425010689612635459458302153216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_921dcfffdee82386
  have hBridge46 : q11EdgeS001G038082P05AtanPositive.hi = N3.frac (4366516828955966453928592023758709293024594658230067079882027810799020119712296352592566711668170276061316715334915017559616288601563342839453404758115895110944384092168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29863aafc99d52e3
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4366516828953272204889054718445241633167031937492084656354207759556412264544175564671367383926729081755243337407361531051270423577086514844425010689612635459458302153216311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4366516828953272204889054718445241633167031937492084656354207759556412264544175564671367383926729081755243337407361531051270423577086514844425010689612635459458302153216311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P05AtanShifted.hi) = q11EdgeS001G038082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4366516828955966453928592023758709293024594658230067079882027810799020119712296352592566711668170276061316715334915017559616288601563342839453404758115895110944384092168437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4366516828955966453928592023758709293024594658230067079882027810799020119712296352592566711668170276061316715334915017559616288601563342839453404758115895110944384092168437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P05AtanShifted.lo) = q11EdgeS001G038082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082P05AtanValue_exact : atanI q11EdgeS001G038082P05AtanArgument = q11EdgeS001G038082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082P05AtanArgument q11EdgeS001G038082P05AtanMagnitude q11EdgeS001G038082P05AtanPositive q11EdgeS001G038082P05AtanValue
    q11EdgeS001G038082P05AtanMagnitude_exact q11EdgeS001G038082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P05AtanArgument = N3.frac (954796596501942434533) (86278048587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (86278048587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86278048587499999999 rfl
  have hInt7 : (0 : Int) * 86278048587500000000 ≤ (954796596501942434533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954796596501942434533 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P05AtanPositive.lo = N3.frac (4366516828953272204889054718445241633167031937492084656354207759556412264544175564671367383926729081755243337407361531051270423577086514844425010689612635459458302153216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_921dcfffdee82386
  have hBridge10 : q11EdgeS001G038082P05AtanPositive.hi = N3.frac (4366516828955966453928592023758709293024594658230067079882027810799020119712296352592566711668170276061316715334915017559616288601563342839453404758115895110944384092168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29863aafc99d52e3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1628023036880 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4366516828953272204889054718445241633167031937492084656354207759556412264544175564671367383926729081755243337407361531051270423577086514844425010689612635459458302153216311807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1793121295036596901049658746950139092339235956887778832383768460600513224685650900013482819367465068363299237258871021800264594771001022796330776128335263680112748749737951232 rfl
  have hInt13 : (4366516828953272204889054718445241633167031937492084656354207759556412264544175564671367383926729081755243337407361531051270423577086514844425010689612635459458302153216311807 : Int) * 1099511627776 < ((1628023036880 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1155876303617037309645223850921844983892736862392418236461728732917293712495320406480855206808941986813934576471647846171939231651187127805412894376933574719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G038082P05AtanPositive.lo) = N3.frac (1628023036880) 1099511627776 := root129_rdn_cert (1628023036880 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1628023036882 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4366516828955966453928592023758709293024594658230067079882027810799020119712296352592566711668170276061316715334915017559616288601563342839453404758115895110944384092168437249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1806481843478549837442296774200434398741629620758446726109765590227247957726231656668065996843300541209228775623768816089363999955648869793789376990510835385878453218101428223 rfl
  have hInt17 : (4366516828955966453928592023758709293024594658230067079882027810799020119712296352592566711668170276061316715334915017559616288601563342839453404758115895110944384092168437249 : Int) * 1099511627776 ≤ (1628023036882 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1142515755175084373252585823671549677490343198521750342735731603290558979454739649826272029333106513968005038106750051882839826466539280807954293514758003014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G038082P05AtanPositive.hi) = N3.frac (1628023036882) 1099511627776 := root129_rup_cert (1628023036882 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082P05AtanValue.lo = N3.frac (101751439805) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G038082P05AtanValue.hi = N3.frac (814011518441) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1628023036880 : Int) * 68719476736 = (101751439805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082P05AtanPositive.lo) = q11EdgeS001G038082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1628023036882 : Int) * 549755813888 = (814011518441 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082P05AtanPositive.hi) = q11EdgeS001G038082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082P05 : EV := ⟨⟨((-739764773897 : Rat) / 1099511627776), ((-369882386947 : Rat) / 549755813888)⟩, ⟨((932793844703 : Rat) / 2199023255552), ((932793844705 : Rat) / 2199023255552)⟩, ⟨((101751439805 : Rat) / 68719476736), ((814011518441 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G038082P05AtU_exact : edge q11EdgeS001G038082P05U q11EdgeS001G038082Y = q11EdgeS001G038082P05 := by
  refine q11Edge082_exact q11EdgeS001G038082P05U q11EdgeS001G038082Y q11EdgeS001G038082P05LogArgument q11EdgeS001G038082P05AtanArgument q11EdgeS001G038082P05LogValue q11EdgeS001G038082P05AtanValue q11EdgeS001G038082P05
    q11EdgeS001G038082P05LogArgument_exact q11EdgeS001G038082P05AtanArgument_exact q11EdgeS001G038082P05LogValue_exact q11EdgeS001G038082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P05U = N3.frac (954796596501942434533) (627271170013712022500) := rfl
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
  have hInt17 : 0 < (627271170013712022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627271170013712022499 rfl
  have hInt18 : (0 : Int) * 627271170013712022500 ≤ (954796596501942434533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954796596501942434533 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082P05LogValue.lo = N3.frac (932793844703) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G038082P05LogValue.hi = N3.frac (932793844705) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (932793844703 : Int) * (2199023255552 : Int) = (932793844703 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P05LogValue.lo) = N3.frac (932793844703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (932793844705 : Int) * (2199023255552 : Int) = (932793844705 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P05LogValue.hi) = N3.frac (932793844705) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082P05AtanValue.lo = N3.frac (101751439805) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G038082P05AtanValue.hi = N3.frac (814011518441) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((932793844703 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1266229410849 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1266229410849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (106106453107497314784473251840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (954796596501942434533 : Int) * (-1266229410849 : Int) * (106106453107497314784473251840000 : Int) = (-92999348605329611012525641726809 : Int) * 627271170013712022500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P05LogValue.lo) - (1 : Rat))) = N3.frac (-92999348605329611012525641726809) (106106453107497314784473251840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269410916093254900819951616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (101751439805 : Int) * (269410916093254900819951616 : Int) = (54868222920899197033984375 : Int) * 250908468005484809 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082P05AtanValue.lo) = N3.frac (54868222920899197033984375) (269410916093254900819951616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (106106453107497314784473251840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269410916093254900819951616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-92999348605329611012525641726809 : Int) * 269410916093254900819951616 + (54868222920899197033984375 : Int) * 106106453107497314784473251840000) * (1379383890397465092198152273920000 : Int) = (-928066230514281054348833342448517 : Int) * 106106453107497314784473251840000 * 269410916093254900819951616 := rfl
  have hBridge57 : ((q11EdgeS001G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P05AtanValue.lo)) = N3.frac (-928066230514281054348833342448517) (1379383890397465092198152273920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((932793844705 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1266229410847 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1266229410847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (954796596501942434533 : Int) * (-1266229410847 : Int) * (1379383890397465092198152273920000 : Int) = (-1208991531867375349969829457579451 : Int) * 627271170013712022500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1208991531867375349969829457579451) (1379383890397465092198152273920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (814011518441 : Int) * (2155287328746039206559612928 : Int) = (438945783367732814075546875 : Int) * 250908468005484809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082P05AtanValue.hi) = N3.frac (438945783367732814075546875) (2155287328746039206559612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1208991531867375349969829457579451 : Int) * 2155287328746039206559612928 + (438945783367732814075546875 : Int) * 1379383890397465092198152273920000) * (1379383890397465092198152273920000 : Int) = (-928066230512026348961479457579451 : Int) * 1379383890397465092198152273920000 * 2155287328746039206559612928 := rfl
  have hBridge77 : ((q11EdgeS001G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P05AtanValue.hi)) = N3.frac (-928066230512026348961479457579451) (1379383890397465092198152273920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1379383890397465092198152273920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-739764773897 : Int) * 1379383890397465092198152273920000 ≤ (-928066230514281054348833342448517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351389710473103555493445719031808 rfl
  have hInt80 : (-928066230514281054348833342448517 : Int) * 1099511627776 < ((-739764773897 : Int)+1) * 1379383890397465092198152273920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1027994179924361536704706554888191 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P05AtanValue.lo))) = N3.frac (-739764773897) 1099511627776 := root129_rdn_cert (-739764773897 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1379383890397465092198152273920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-739764773894 : Int)-1) * 1379383890397465092198152273920000 < (-928066230512026348961479457579451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71696720282959928841195459969023 rfl
  have hInt84 : (-928066230512026348961479457579451 : Int) * 1099511627776 ≤ (-739764773894 : Int) * 1379383890397465092198152273920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1307687170114505163356956813950976 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P05AtanValue.hi))) = N3.frac (-739764773894) 1099511627776 := root129_rup_cert (-739764773894 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082P05.g.lo = N3.frac (-739764773897) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-739764773897 : Int) * 1099511627776 = (-739764773897 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P05AtanValue.lo))) = q11EdgeS001G038082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082P05.g.hi = N3.frac (-369882386947) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-739764773894 : Int) * 549755813888 = (-369882386947 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P05AtanValue.hi))) = q11EdgeS001G038082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082P05.l.lo = N3.frac (932793844703) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (932793844703 : Int) * 2199023255552 = (932793844703 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P05LogValue.lo) = q11EdgeS001G038082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082P05.l.hi = N3.frac (932793844705) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (932793844705 : Int) * 2199023255552 = (932793844705 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P05LogValue.hi) = q11EdgeS001G038082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082P05.a.lo = N3.frac (101751439805) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (101751439805 : Int) * 68719476736 = (101751439805 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G038082P05AtanValue.lo = q11EdgeS001G038082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082P05.a.hi = N3.frac (814011518441) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (814011518441 : Int) * 549755813888 = (814011518441 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G038082P05AtanValue.hi = q11EdgeS001G038082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082P05_exact : edge (q11EdgeS001G038082X - pinnedEdge 5) q11EdgeS001G038082Y = q11EdgeS001G038082P05 := by
  rw [q11EdgeS001G038082P05U_exact]
  exact q11EdgeS001G038082P05AtU_exact

end Li2Lean.P0.Q11Data
end
